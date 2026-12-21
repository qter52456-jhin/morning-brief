"""晨報產生器：抓取公開資料 → 套固定模板 → 輸出三張圖片與新聞勾選頁。

只使用 Python 內建模組；圖片以 Edge／Chrome 無頭模式截圖產生。
用法：
    python brief.py            # 產生今天的晨報（台股休市日自動跳過）
    python brief.py --force    # 休市日也強制產生
"""
from __future__ import annotations

import argparse
import datetime as dt
import email.utils
import functools
import html
import json
import re
import shutil
import ssl
import subprocess
import sys
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

HERE = Path(__file__).resolve().parent
UA = {"User-Agent": "Mozilla/5.0 (morning-brief tool)"}
TW = dt.timezone(dt.timedelta(hours=8))
WEEK = "一二三四五六日"


# ───────────── 共用工具 ─────────────

# 證交所憑證缺少 Subject Key Identifier，Python 3.13 的嚴格模式會拒絕。
# 這裡只關掉「嚴格格式檢查」，憑證鏈與網域驗證照常進行。
SSL_CTX = ssl.create_default_context()
SSL_CTX.verify_flags &= ~getattr(ssl, "VERIFY_X509_STRICT", 0)


def fetch(url: str, timeout: int = 25) -> bytes:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout, context=SSL_CTX) as r:
        return r.read()


def fetch_json(url: str) -> dict:
    return json.loads(fetch(url).decode("utf-8"))


def num(s: str) -> float:
    """把「1,234」「-5,678」這類字串轉成數字。"""
    return float(str(s).replace(",", "").strip())


def md(d: dt.date) -> str:
    """日期顯示成 12/18（五）。"""
    return f"{d.month}/{d.day}（{WEEK[d.weekday()]}）"


def color(v: float) -> str:
    """台股慣例：漲紅跌綠，持平灰。"""
    return "#d32f2f" if v > 0 else "#1b8a3a" if v < 0 else "#666"


def signed(v: float, digits: int = 2) -> str:
    s = f"{abs(v):,.{digits}f}"
    return f"+{s}" if v > 0 else f"−{s}" if v < 0 else s


# ───────────── 營業日曆 ─────────────

@functools.lru_cache(maxsize=None)
def tw_closed_days(year: int) -> frozenset[dt.date]:
    """從證交所開休市表取得該年度休市日（含「X月X日至X月X日放假」的區間）。"""
    data = fetch_json(
        f"https://www.twse.com.tw/rwd/zh/holidaySchedule/holidaySchedule?response=json&date={year}0101"
    )
    closed: set[dt.date] = set()
    for row in data.get("data", []):
        day = dt.date.fromisoformat(row[0])
        text = f"{row[1]} {row[2]}"
        if "開始交易" in row[1] or "最後交易" in row[1]:
            continue  # 這兩種是有交易的日子
        if "放假" in text or "無交易" in text or "休市" in text:
            closed.add(day)
        # 解析「2月4日至2月10日放假」這類區間
        for m1, d1, m2, d2 in re.findall(r"(\d+)月(\d+)日至(\d+)月(\d+)日", text):
            a = dt.date(year, int(m1), int(d1))
            b = dt.date(year, int(m2), int(d2))
            while a <= b:
                closed.add(a)
                a += dt.timedelta(days=1)
    return frozenset(closed)


def is_tw_trading_day(d: dt.date) -> tuple[bool, str]:
    if d.weekday() >= 5:
        return False, "週末"
    try:
        if d in tw_closed_days(d.year):
            return False, "證交所公告休市"
    except Exception as e:  # 抓不到開休市表時，只依週末判斷並提醒
        print(f"[提醒] 無法取得開休市表，只依週末判斷：{e}", file=sys.stderr)
    return True, ""


def prev_tw_trading_day(d: dt.date) -> dt.date:
    """d 之前（不含 d）最近的台股交易日。"""
    x = d - dt.timedelta(days=1)
    while not is_tw_trading_day(x)[0]:
        x -= dt.timedelta(days=1)
    return x


# ───────────── 資料：三大法人 ─────────────

def get_institutional(day: dt.date) -> dict:
    d = fetch_json(f"https://www.twse.com.tw/rwd/zh/fund/BFI82U?response=json&type=day&dayDate={day:%Y%m%d}")
    if d.get("stat") != "OK":
        raise RuntimeError(f"{md(day)} 的資料尚未公布或異常（{d.get('stat')}）")
    rows = {r[0]: num(r[3]) for r in d["data"]}
    foreign = rows.get("外資及陸資(不含外資自營商)", 0) + rows.get("外資自營商", 0)
    trust = rows.get("投信", 0)
    dealer = rows.get("自營商(自行買賣)", 0) + rows.get("自營商(避險)", 0)
    total = rows.get("合計", foreign + trust + dealer)
    return {
        "date": dt.datetime.strptime(d["date"], "%Y%m%d").date(),
        "rows": [("外資", foreign / 1e8), ("投信", trust / 1e8), ("自營商", dealer / 1e8)],
        "total": total / 1e8,
    }


# ───────────── 資料：融資融券 ─────────────

def get_margin(day: dt.date) -> dict:
    d = fetch_json(f"https://www.twse.com.tw/rwd/zh/marginTrading/MI_MARGN?response=json&selectType=MS&date={day:%Y%m%d}")
    if d.get("stat") != "OK":
        raise RuntimeError(f"{md(day)} 的資料尚未公布或異常（{d.get('stat')}）")
    t = d["tables"][0]
    idx = {f: i for i, f in enumerate(t["fields"])}
    rows = {r[0]: r for r in t["data"]}

    def pair(name):
        r = rows[name]
        today, prev = num(r[idx["今日餘額"]]), num(r[idx["前日餘額"]])
        return today, today - prev

    amt, amt_chg = pair("融資金額(仟元)")
    fin, fin_chg = pair("融資(交易單位)")
    short, short_chg = pair("融券(交易單位)")
    return {
        "date": dt.datetime.strptime(d["date"], "%Y%m%d").date(),
        "fin_amt": amt / 1e5, "fin_amt_chg": amt_chg / 1e5,  # 仟元 → 億元
        "fin_lots": fin, "fin_lots_chg": fin_chg,
        "short_lots": short, "short_lots_chg": short_chg,
    }


# ───────────── 資料：美股四大指數 ─────────────

def get_us(cfg: dict, cutoff: dt.datetime) -> dict:
    """cutoff：晨報時間；只採用這個時間以前的資料。"""
    out = []
    now = min(dt.datetime.now(dt.timezone.utc), cutoff).timestamp()
    for it in cfg["items"]:
        sym = urllib.request.quote(it["symbol"])
        d = fetch_json(
            f"https://query1.finance.yahoo.com/v8/finance/chart/{sym}?range={cfg['range']}&interval=1d"
        )["chart"]["result"][0]
        pts = [(t, c) for t, c in zip(d["timestamp"], d["indicators"]["quote"][0]["close"]) if c is not None and t < now]
        if len(pts) < 2:
            raise RuntimeError(f"{it['name']} 資料不足")
        off = d["meta"].get("gmtoffset", 0)
        last_t, last = pts[-1]
        prev = pts[-2][1]
        reg = d["meta"].get("currentTradingPeriod", {}).get("regular", {})
        intraday = reg.get("start", 0) <= now < reg.get("end", 0)
        out.append({
            "name": it["name"],
            "close": last,
            "chg": last - prev,
            "pct": (last - prev) / prev * 100,
            "series": [c for _, c in pts],
            "date": dt.datetime.fromtimestamp(last_t + off, dt.timezone.utc).date(),
            "intraday": intraday,
        })
    return {"items": out, "source": cfg["source_name"]}


# ───────────── 資料：新聞（只取標題與連結） ─────────────

def _norm(title: str) -> str:
    """比對用的標題：去掉「- 媒體名」、括號標籤、標點與空白。"""
    t = re.sub(r"\s+-\s+[^-]+$", "", title)
    t = re.sub(r"[〈〉《》【】（）()「」『』\[\]]", "", t)
    return re.sub(r"[\s\W_]+", "", t)


def _bigrams(s: str) -> set[str]:
    return {s[i:i + 2] for i in range(len(s) - 1)} or {s}


def _similar(a: set[str], b: set[str], threshold: float) -> bool:
    """重疊係數：兩個標題共同的字組，佔較短那個的比例。"""
    return len(a & b) / min(len(a), len(b)) >= threshold


def resolve_google(link: str) -> str:
    """Google 新聞的轉址 → 新聞原始網址（貼到 LINE 才會顯示正確的預覽）。失敗時傳回原網址。"""
    m = re.match(r"https://news\.google\.com/rss/articles/([^?]+)", link)
    if not m:
        return link
    gid = m.group(1)
    for attempt in range(3):
        time.sleep(0.6 + attempt * 3)  # 查詢間隔；被 Google 暫時限制（429）時等久一點再試
        try:
            return _resolve_google_once(gid, link)
        except urllib.error.HTTPError as e:
            if e.code != 429 or attempt == 2:
                print(f"[提醒] Google 新聞網址還原失敗，保留原網址：{e}", file=sys.stderr)
                return link
        except Exception as e:
            print(f"[提醒] Google 新聞網址還原失敗，保留原網址：{e}", file=sys.stderr)
            return link
    return link


def _resolve_google_once(gid: str, link: str) -> str:
    """向 Google 查詢一次轉址對應的原始網址；失敗時丟出例外，由呼叫端決定是否重試。"""
    page = fetch(f"https://news.google.com/rss/articles/{gid}").decode("utf-8", "replace")
    sg = re.search(r'data-n-a-sg="([^"]+)"', page).group(1)
    ts = int(re.search(r'data-n-a-ts="([^"]+)"', page).group(1))
    inner = ["garturlreq", [["X", "X", ["X", "X"], None, None, 1, 1, "US:en", None, 1, None, None, None,
                             None, None, 0, 1], "X", "X", 1, [1, 1, 1], 1, 1, None, 0, 0, None, 0], gid, ts, sg]
    body = urllib.parse.urlencode({"f.req": json.dumps([[["Fbv4je", json.dumps(inner), None, "generic"]]])})
    req = urllib.request.Request(
        "https://news.google.com/_/DotsSplashUi/data/batchexecute", data=body.encode(),
        headers={**UA, "Content-Type": "application/x-www-form-urlencoded;charset=UTF-8"})
    with urllib.request.urlopen(req, timeout=20, context=SSL_CTX) as r:
        text = r.read().decode("utf-8")
    url = json.loads(json.loads(text.split("\n\n")[1])[0][2])[1]
    return url if url.startswith("http") else link


def shorten_url(link: str) -> str:
    """把網址裡編碼過的中文字（例如 Yahoo 的 %E6%96%B0…）還原成中文，縮短長度，LINE 才認得出是連結。
    標點符號維持編碼，避免 LINE 在全形標點處把網址切斷。"""
    def dec(m):
        ch = urllib.parse.unquote(m.group(0))
        return "".join(c if unicodedata.category(c)[0] in "LN" else urllib.parse.quote(c) for c in ch)
    return re.sub(r"(?:%[0-9A-Fa-f]{2})+", dec, link)


def get_news(cfg: dict, start: dt.datetime, end: dt.datetime) -> list[dict]:
    """抓取 start～end 之間發布的新聞；同一事件的多則報導合併，保留內容最詳盡的一則。"""
    raw = []
    for src in cfg["sources"]:
        try:
            root = ET.fromstring(fetch(src["url"]))
        except Exception as e:
            print(f"[提醒] 新聞來源 {src['name']} 抓取失敗：{e}", file=sys.stderr)
            continue
        n = 0
        for item in root.iter("item"):
            title = (item.findtext("title") or "").strip()
            link = (item.findtext("link") or "").strip()
            if not title or not link:
                continue
            try:
                pub = item.findtext("pubDate")
                t = email.utils.parsedate_to_datetime(pub) if pub else None
            except Exception:
                t = None
            if t is None or not (start <= t < end):
                continue  # 沒有發布時間或超過時間範圍的不收
            desc = re.sub(r"<[^>]+>", "", html.unescape(item.findtext("description") or ""))
            raw.append({
                "source": src["name"], "title": title, "link": link, "t": t,
                "time": t.astimezone(TW).strftime("%m/%d %H:%M"),
                "detail": len(desc.strip()) + len(title),  # 「詳盡程度」：摘要＋標題的長度
                "key": _bigrams(_norm(title)),
            })
            n += 1
            if n >= cfg["max_per_source"]:
                break

    # 依詳盡程度由高到低，逐則放進群組；和已有群組相似就併入，否則自成一組
    groups: list[dict] = []
    for it in sorted(raw, key=lambda x: -x["detail"]):
        for g in groups:
            if _similar(it["key"], g["main"]["key"], cfg["similar_threshold"]):
                g["others"].append(it)
                break
        else:
            groups.append({"main": it, "others": []})

    out = []
    for g in sorted(groups, key=lambda g: -g["main"]["t"].timestamp()):  # 新的在前
        m = g["main"]
        out.append({
            "source": m["source"], "title": m["title"], "time": m["time"],
            "link": shorten_url(resolve_google(m["link"])),  # 只處理會被複製的主要報導
            "others": [{"source": o["source"], "title": o["title"], "link": o["link"]} for o in g["others"]],
        })
    return out


# ───────────── 圖片模板 ─────────────

CSS = """
*{box-sizing:border-box;margin:0;padding:0}
body{width:900px;background:#fff;font-family:"Microsoft JhengHei","Noto Sans TC","Noto Sans CJK TC",sans-serif;color:#222}
.card{padding:28px 34px 22px}
.hd{display:flex;align-items:baseline;justify-content:space-between;border-bottom:3px solid #222;padding-bottom:10px;margin-bottom:18px}
.hd h1{font-size:34px;font-weight:800}
.hd .dt{font-size:22px;color:#555}
.ft{margin-top:16px;font-size:15px;color:#888;display:flex;justify-content:space-between}
.unit{font-size:18px;color:#666;font-weight:400;margin-left:8px}
"""


def page(body: str) -> str:
    return f'<!DOCTYPE html><html lang="zh-Hant"><head><meta charset="utf-8"><style>{CSS}</style></head><body>{body}</body></html>'


def card_institutional(d: dict) -> str:
    rows = d["rows"]
    mx = max(abs(v) for _, v in rows + [("合計", d["total"])]) or 1
    trs = ""
    for name, v in rows:
        w = abs(v) / mx * 46  # 長條最多佔一半寬度
        bar = (f'<div style="position:absolute;top:8px;bottom:8px;{"left" if v >= 0 else "right"}:50%;'
               f'width:{w:.1f}%;background:{color(v)};opacity:.85;border-radius:3px"></div>')
        trs += (f'<tr><td style="font-size:28px;font-weight:700;width:130px">{name}</td>'
                f'<td style="position:relative;height:56px"><div style="position:absolute;top:4px;bottom:4px;left:50%;border-left:2px solid #ccc"></div>{bar}</td>'
                f'<td style="text-align:right;font-size:32px;font-weight:800;color:{color(v)};width:220px">{signed(v)}</td></tr>')
    t = d["total"]
    word = "買超" if t > 0 else "賣超" if t < 0 else "持平"
    body = f"""
<div class="card">
  <div class="hd"><h1>三大法人買賣超<span class="unit">上市｜億元</span></h1><div class="dt">{md(d['date'])}</div></div>
  <div style="display:flex;align-items:center;justify-content:space-between;background:{color(t)}14;border:2px solid {color(t)};border-radius:10px;padding:16px 24px;margin-bottom:16px">
    <div style="font-size:28px;font-weight:700">合計{word}</div>
    <div style="font-size:56px;font-weight:900;color:{color(t)}">{signed(t)}<span class="unit">億</span></div>
  </div>
  <table style="width:100%;border-collapse:collapse">{trs}</table>
  <div class="ft"><span>資料來源：臺灣證券交易所</span><span>僅供內部參考</span></div>
</div>"""
    return page(body)


def card_margin(d: dict) -> str:
    def tile(title, value, unit, chg, chg_unit, digits):
        return f"""
    <div style="flex:1;border:2px solid #ddd;border-radius:10px;padding:18px 22px">
      <div style="font-size:24px;font-weight:700;color:#444">{title}</div>
      <div style="font-size:44px;font-weight:900;margin:6px 0">{value:,.{digits}f}<span class="unit">{unit}</span></div>
      <div style="font-size:30px;font-weight:800;color:{color(chg)}">{'▲' if chg > 0 else '▼' if chg < 0 else '－'} {signed(chg, digits)}<span class="unit">{chg_unit}</span></div>
    </div>"""
    body = f"""
<div class="card">
  <div class="hd"><h1>融資融券餘額增減<span class="unit">上市</span></h1><div class="dt">{md(d['date'])}</div></div>
  <div style="display:flex;gap:18px">
    {tile('融資餘額', d['fin_amt'], '億', d['fin_amt_chg'], '億', 2)}
    {tile('融券餘額', d['short_lots'], '張', d['short_lots_chg'], '張', 0)}
  </div>
  <div style="margin-top:14px;font-size:22px;color:#444">融資張數 {d['fin_lots']:,.0f} 張（<b style="color:{color(d['fin_lots_chg'])}">{signed(d['fin_lots_chg'], 0)} 張</b>）</div>
  <div class="ft"><span>資料來源：臺灣證券交易所（今日餘額為輔助參考，以次日公布之前日餘額為準）</span><span>僅供內部參考</span></div>
</div>"""
    return page(body)


def spark(series: list[float], w: int = 230, h: int = 60) -> str:
    lo, hi = min(series), max(series)
    rng = (hi - lo) or 1
    pts = " ".join(
        f"{i / (len(series) - 1) * w:.1f},{h - (v - lo) / rng * (h - 6) - 3:.1f}" for i, v in enumerate(series)
    )
    c = color(series[-1] - series[0])
    return (f'<svg width="{w}" height="{h}" viewBox="0 0 {w} {h}"><polyline points="{pts}" fill="none" '
            f'stroke="{c}" stroke-width="3" stroke-linejoin="round"/></svg>')


def card_us(d: dict) -> str:
    items = d["items"]
    dates = sorted({i["date"] for i in items})
    note = "（盤中資料）" if any(i["intraday"] for i in items) else ""
    trs = ""
    for i in items:
        c = color(i["chg"])
        trs += (f'<tr style="border-bottom:1px solid #eee">'
                f'<td style="font-size:28px;font-weight:700;padding:12px 0;width:190px">{i["name"]}</td>'
                f'<td style="font-size:30px;font-weight:800;text-align:right;width:190px">{i["close"]:,.2f}</td>'
                f'<td style="text-align:right;color:{c};width:200px"><div style="font-size:30px;font-weight:900">{signed(i["pct"])}%</div>'
                f'<div style="font-size:19px">{signed(i["chg"])}</div></td>'
                f'<td style="text-align:right;padding-left:20px">{spark(i["series"])}</td></tr>')
    body = f"""
<div class="card">
  <div class="hd"><h1>美股四大指數<span class="unit">收盤{note}</span></h1><div class="dt">美東 {'、'.join(md(x) for x in dates)}</div></div>
  <table style="width:100%;border-collapse:collapse">
    <tr style="font-size:17px;color:#888"><td></td><td style="text-align:right">收盤</td><td style="text-align:right">漲跌</td><td style="text-align:right">近一個月走勢</td></tr>
    {trs}
  </table>
  <div class="ft"><span>資料來源：{html.escape(d['source'])}</span><span>僅供內部參考</span></div>
</div>"""
    return page(body)


# ───────────── 截圖 ─────────────

def find_browser(cfg: dict) -> str:
    for p in cfg["browser_paths"]:
        if Path(p).exists():
            return p
    for name in ("msedge", "google-chrome", "chromium", "chrome"):
        if shutil.which(name):
            return shutil.which(name)
    raise RuntimeError("找不到 Edge 或 Chrome，無法產生圖片")


def shoot(browser: str, html_path: Path, png_path: Path, height: int) -> None:
    args = [browser, "--headless=new", "--disable-gpu", "--hide-scrollbars", "--force-device-scale-factor=2",
            f"--window-size=900,{height}", f"--screenshot={png_path}", html_path.as_uri()]
    if sys.platform.startswith("linux"):
        # 雲端（GitHub）的 Linux 主機限制沙箱功能；這裡只開啟自己產生的本機檔案，關掉沙箱沒有風險
        args.insert(1, "--no-sandbox")
    subprocess.run(args, check=True, capture_output=True, timeout=90)


# ───────────── 值日生頁面 ─────────────

def _others(n: dict) -> str:
    """同事件被合併的其他報導，摺疊顯示，需要時可以展開改選。"""
    if not n.get("others"):
        return ""
    lis = "".join(
        f'<li><a href="{html.escape(o["link"])}" target="_blank" rel="noopener">{html.escape(o["title"])}</a>（{html.escape(o["source"])}）</li>'
        for o in n["others"]
    )
    return f'<details><summary>同事件另有 {len(n["others"])} 則報導</summary><ul>{lis}</ul></details>'


def duty_page(day: dt.date, images: list[tuple[str, str]], errors: list[str], news: list[dict],
              window: tuple[dt.datetime, dt.datetime]) -> str:
    span = f"{md(window[0].date())} {window[0]:%H:%M} ～ {md(window[1].date())} {window[1]:%H:%M}"
    imgs = "".join(
        f'<figure><figcaption>{html.escape(t)}　<a href="{f}" download>下載</a></figcaption><img src="{f}" alt="{html.escape(t)}"></figure>'
        for t, f in images
    )
    errs = "".join(f"<li>{html.escape(e)}</li>" for e in errors)
    items = "".join(
        f'<label class="n"><input type="checkbox" data-t="{html.escape(n["title"])}" data-l="{html.escape(n["link"])}">'
        f'<span><b>{html.escape(n["title"])}</b><small>{html.escape(n["source"])}　{n["time"]}</small>{_others(n)}</span>'
        f'<button class="sh" type="button" onclick="shareOne(event,this)">分享</button></label>'
        for n in news
    )
    return f"""<!DOCTYPE html><html lang="zh-Hant"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>晨報 {day.isoformat()}</title>
<meta name="robots" content="noindex,nofollow">
<meta name="apple-mobile-web-app-title" content="晨報"><meta name="mobile-web-app-capable" content="yes">
<style>
*{{box-sizing:border-box}}
html,body{{overflow-x:hidden}}
body{{margin:0;font-family:"Microsoft JhengHei","Noto Sans TC","Noto Sans CJK TC",sans-serif;background:#f4f4f4;color:#222}}
header{{background:#222;color:#fff;padding:12px 16px;font-size:18px;font-weight:700;position:sticky;top:0}}
main{{max-width:900px;margin:auto;padding:12px}}
h2{{font-size:17px;margin:18px 0 8px}}
figure{{margin:0 0 14px;background:#fff;border-radius:8px;padding:8px}}
figcaption{{font-size:14px;color:#555;margin-bottom:6px}}
img{{width:100%;display:block}}
.err{{background:#fff3cd;border:1px solid #e0c060;border-radius:8px;padding:8px 12px;font-size:14px}}
.n{{display:flex;gap:10px;background:#fff;border-radius:8px;padding:10px;margin-bottom:6px;align-items:flex-start}}
.n input{{width:20px;height:20px;margin-top:2px;flex:none}}
.n span{{flex:1}}
.sh{{flex:none;padding:6px 10px;font-size:13px;background:#06c755;border-radius:6px}}
.imgbtn{{width:100%;margin:0 0 14px;background:#06c755}}
.n span{{min-width:0;overflow-wrap:anywhere}}
.n details{{font-size:12px;color:#666;margin-top:4px}} .n details ul{{margin:4px 0 0;padding-left:18px}}
.n b{{display:block;font-size:15px;font-weight:600}} .n small{{color:#888;font-size:12px}}
.bar{{position:sticky;bottom:0;background:#fff;padding:10px;border-top:1px solid #ddd;display:flex;gap:8px}}
button{{flex:1;padding:12px;font-size:16px;border:0;border-radius:8px;background:#1565c0;color:#fff}}
#msg{{font-size:13px;color:#1b8a3a;text-align:center;min-height:18px}}
textarea{{position:absolute;left:-9999px}}
footer{{font-size:12px;color:#888;padding:12px;text-align:center}}
</style></head><body>
<header>晨報素材｜{md(day)}</header>
<main>
{f'<div class="err"><b>請注意（產生失敗的項目，請改用原本方式截圖）：</b><ul>{errs}</ul></div>' if errors else ''}
<h2>① 圖片（長按存圖，或點「下載」）</h2>
<button class="imgbtn" type="button" onclick="shareImages()">一次分享三張圖</button>
{imgs}
<h2>② 新聞（勾選要貼的幾則）</h2>
<p style="font-size:13px;color:#666;margin:-4px 0 8px">發布時間：{span}　共 {len(news)} 則（同事件已合併）</p>
{items or '<p>這段時間沒有抓到新聞。</p>'}
<div id="msg"></div>
</main>
<div class="bar"><button style="flex:2;background:#06c755" onclick="shareLinks()">分享勾選的新聞</button><button style="background:#666" onclick="copyLinks()">複製</button></div>
<textarea id="buf"></textarea>
<footer>只使用公開資料，僅供內部參考。圖片與數字請核對後再貼出。</footer>
<script>
// 版本檢查：從主畫面打開時手機可能顯示快取的舊版；發現網路上有新版就自動重新載入
const BUILD='{dt.datetime.now(TW):%Y%m%d%H%M%S}';
function checkNew(){{
  fetch(location.pathname+'?t='+Date.now(),{{cache:'no-store'}}).then(r=>r.text()).then(t=>{{
    const m=t.match(/const BUILD='(\\d+)'/);
    if(m&&m[1]!==BUILD)location.replace(location.pathname+'?v='+m[1]);
  }}).catch(()=>{{}});
}}
checkNew();
document.addEventListener('visibilitychange',()=>{{if(document.visibilityState==='visible')checkNew();}});
// 勾選的新聞組成「標題＋連結」文字
function pickedText(){{
  const picked=[...document.querySelectorAll('.n input:checked')].map(i=>'・'+i.dataset.t+'\\n'+i.dataset.l);
  return [picked.length,picked.join('\\n\\n')];
}}
// 分享文字：先叫出手機分享選單；叫不出來時改開 LINE 的分享頁（直接選群組）
function shareText(text){{
  const line=()=>location.href='https://line.me/R/share?text='+encodeURIComponent(text);
  if(navigator.share){{navigator.share({{text}}).catch(e=>{{if(e.name!=='AbortError')line();}});}}
  else line();
}}
// 分享勾選的新聞（合成一則訊息）
function shareLinks(){{
  const [n,text]=pickedText();const msg=document.getElementById('msg');
  if(!n){{msg.textContent='請先勾選新聞';return;}}
  shareText(text);
}}
// 把勾選的新聞組成「標題＋連結」的文字並複製
function copyLinks(){{
  const picked=[...document.querySelectorAll('.n input:checked')].map(i=>'・'+i.dataset.t+'\\n'+i.dataset.l);
  const msg=document.getElementById('msg');
  if(!picked.length){{msg.textContent='請先勾選新聞';return;}}
  const text=picked.join('\\n\\n');
  const done=()=>msg.textContent='已複製 '+picked.length+' 則';
  if(navigator.clipboard&&window.isSecureContext){{navigator.clipboard.writeText(text).then(done,()=>fallback(text,done));}}
  else fallback(text,done);
}}
// 剪貼簿介面不能用時（例如本機檔案），改用選取文字的舊方法
function fallback(text,done){{const b=document.getElementById('buf');b.value=text;b.select();document.execCommand('copy');done();}}
// 分享單則新聞：一則一則各自成為一則訊息
function shareOne(ev,btn){{
  ev.preventDefault();ev.stopPropagation();  // 不要順便勾選
  const i=btn.parentElement.querySelector('input');
  shareText(i.dataset.t+'\\n'+i.dataset.l);
}}
// 三張圖：打開頁面時先下載好，按下去才能立刻叫出分享選單（iPhone 要求必須是「剛按下」才可分享）
let FILES=null;
Promise.all([...document.querySelectorAll('figure img')].map(img=>fetch(img.src).then(r=>r.blob())
  .then(b=>new File([b],img.src.split('/').pop(),{{type:'image/png'}})))).then(f=>FILES=f).catch(()=>{{}});
function shareImages(){{
  if(!FILES){{alert('圖片還在下載，請等一兩秒再按。');return;}}
  if(!(navigator.canShare&&navigator.canShare({{files:FILES}}))){{alert('這台裝置不支援一次分享圖片，請長按圖片存檔。');return;}}
  navigator.share({{files:FILES}}).catch(e=>{{if(e.name!=='AbortError')alert('分享失敗：'+e.message);}});
}}
</script></body></html>"""


# ───────────── 主流程 ─────────────

def main() -> int:
    ap = argparse.ArgumentParser(description="晨報產生器")
    ap.add_argument("--force", action="store_true", help="休市日也強制產生")
    args = ap.parse_args()

    cfg = json.loads((HERE / "config.json").read_text(encoding="utf-8"))
    today = dt.datetime.now(TW).date()

    if cfg["calendar"]["skip_non_trading_day"] and not args.force:
        ok, why = is_tw_trading_day(today)
        if not ok:
            print(f"今天 {today} 台股休市（{why}），不產生晨報。需要時加 --force。")
            return 0

    # 晨報時間（預設 06:30）；台股資料取前一個交易日，新聞取前一交易日收盤後一小時起到晨報時間
    hh, mm = map(int, cfg["brief_time"].split(":"))
    brief_at = dt.datetime(today.year, today.month, today.day, hh, mm, tzinfo=TW)
    prev_day = prev_tw_trading_day(today)
    ch, cm = map(int, cfg["calendar"]["tw_close_time"].split(":"))
    news_start = dt.datetime(prev_day.year, prev_day.month, prev_day.day, ch, cm, tzinfo=TW) \
        + dt.timedelta(hours=cfg["news"]["after_close_hours"])
    news_end = min(brief_at, dt.datetime.now(TW))

    out = HERE / cfg["output_dir"] / today.isoformat()
    out.mkdir(parents=True, exist_ok=True)
    browser = find_browser(cfg)

    # 三張圖各自獨立：某一項失敗時，其他照常產生
    jobs = [
        ("三大法人買賣超", "1_institutional", lambda: get_institutional(prev_day), card_institutional, 480),
        ("融資融券餘額增減", "2_margin", lambda: get_margin(prev_day), card_margin, 425),
        ("美股四大指數", "3_us_indices", lambda: get_us(cfg["us_indices"], brief_at), card_us, 485),
    ]
    images, errors, dates = [], [], {}
    for title, name, getter, render, height in jobs:
        try:
            data = getter()
            if "date" in data:
                dates[title] = data["date"]
            h = out / f"{name}.html"
            h.write_text(render(data), encoding="utf-8")
            shoot(browser, h, out / f"{name}.png", height)
            h.unlink()  # 只保留圖片
            images.append((title, f"{name}.png"))
        except Exception as e:
            errors.append(f"{title}：{e}")

    # 兩項台股資料的日期不一致時提醒（例如融資融券尚未更新）
    tw_dates = {dates.get("三大法人買賣超"), dates.get("融資融券餘額增減")} - {None}
    if len(tw_dates) > 1:
        errors.append("三大法人與融資融券的資料日期不一致：" + "、".join(md(x) for x in sorted(tw_dates)))

    try:
        news = get_news(cfg["news"], news_start, news_end)
    except Exception as e:
        news, _ = [], errors.append(f"新聞：{e}")

    (out / "index.html").write_text(duty_page(today, images, errors, news, (news_start, news_end)), encoding="utf-8")
    print(f"新聞範圍：{news_start:%m/%d %H:%M} ～ {news_end:%m/%d %H:%M}")
    print(f"完成：{out / 'index.html'}（圖片 {len(images)} 張、新聞 {len(news)} 則、問題 {len(errors)} 項）")
    for e in errors:
        print(f"[問題] {e}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
