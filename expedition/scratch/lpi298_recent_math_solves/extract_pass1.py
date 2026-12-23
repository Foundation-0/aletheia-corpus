import json, re, pathlib

log_path = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi298_recent_math_solves/sweep.log")
out_path = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi298_recent_math_solves/PASS1_HARVEST_SUMMARY.txt")

texts = []
urls = set()
url_re = re.compile(r"https?://[^\s\"'<>)\]]+")

for raw in log_path.read_text(errors="replace").splitlines():
    if not raw.strip().startswith("{"):
        continue
    try:
        obj = json.loads(raw)
    except Exception:
        continue
    ev = obj.get("event", {})
    if ev.get("type") == "turn_end":
        continue
    s = json.dumps(ev)
    for u in url_re.findall(s):
        if any(k in u for k in ("github.com", "arxiv.org", "alphaxiv", "erdosproblems", "deixiv", "terrytao", "palomar", "openai", "harmonic")):
            urls.add(u.rstrip(".,;:"))
    if ev.get("type") == "text_delta":
        texts.append(ev.get("delta", ""))
    elif ev.get("type") == "message_end":
        texts.append("\n---\n")

joined = "".join(texts)
lines = [
    f"PASS 1 EXTRACTED TEXT LEN: {len(joined)}",
    f"PASS 1 UNIQUE MATH URLS: {len(urls)}",
    "=== SAMPLE URLS (up to 120) ===",
    *sorted(urls)[:120],
    "=== ASSISTANT NOTES (truncated to 12KB) ===",
    joined[-12000:],
]
out_path.write_text("\n".join(lines))
print(f"Wrote {out_path} ({out_path.stat().st_size} B, {len(urls)} unique URLs)")
