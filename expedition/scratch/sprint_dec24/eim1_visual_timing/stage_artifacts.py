#!/usr/bin/env python3
"""Stage raw, unbiased EIM-1 visual artifacts (Bronze Dial JSON/frames + all 17 CDN images + Braille register)."""
import hashlib
import json
import re
import urllib.request
from pathlib import Path

OUT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/artifacts")
IMG_DIR = OUT / "images"
FLIGHT_DIR = OUT / "flight_payloads"
OUT.mkdir(parents=True, exist_ok=True)
IMG_DIR.mkdir(parents=True, exist_ok=True)
FLIGHT_DIR.mkdir(parents=True, exist_ok=True)

HEADERS = {"User-Agent": "Mozilla/5.0 (X11; Linux x86_64) AletheiaResearch/1.0"}

def fetch(url: str) -> bytes:
    req = urllib.request.Request(url, headers=HEADERS)
    with urllib.request.urlopen(req, timeout=30) as r:
        return r.read()

# 1. Fetch primary page and extract Next.js flight chunks
primary_url = "https://openai.com/index/surprising-agent-behavior-in-eim1/"
html_path = OUT / "_raw_primary.html"
if not html_path.exists():
    raw_html = fetch(primary_url)
    html_path.write_bytes(raw_html)
else:
    raw_html = html_path.read_bytes()

html_text = raw_html.decode("utf-8", errors="replace")
# Extract self.__next_f.push([1,"..."]) string payloads
pushes = re.findall(r'self\.__next_f\.push\(\[\s*1\s*,\s*"((?:\\.|[^"\\])*)"\s*\]\)', html_text)
decoded_chunks = []
for p in pushes:
    try:
        decoded_chunks.append(json.loads('"' + p + '"'))
    except Exception:
        pass
full_flight = "".join(decoded_chunks)

# Parse flight records of form <hex_id>:T<hex_len>,<payload>
idx = 0
saved_payloads = []
pat = re.compile(r'([0-9a-fA-F]+):T([0-9a-fA-F]+),')
while True:
    m = pat.search(full_flight, idx)
    if not m:
        break
    cid, hexlen = m.group(1), m.group(2)
    length = int(hexlen, 16)
    start = m.end()
    # Next.js T-chunk length is in UTF-8 bytes
    # Slice safely by encoding remainder or fast byte offset
    idx = start + 1
    saved_payloads.append((cid, hexlen, length, start))

# Exact UTF-8 byte extraction for T-chunks
bflight = full_flight.encode("utf-8")
bpat = re.compile(rb'([0-9a-fA-F]+):T([0-9a-fA-F]+),')
pos = 0
extracted = []
while True:
    m = bpat.search(bflight, pos)
    if not m:
        break
    cid = m.group(1).decode()
    hexlen = m.group(2).decode()
    blen = int(hexlen, 16)
    start = m.end()
    payload = bflight[start:start + blen]
    pos = start + blen
    if cid.lower() == "3ca":
        # Check if compressed or raw JSON
        outp = OUT / f"bronze_dial_{cid}_T{hexlen}.json"
        outp.write_bytes(payload)
        extracted.append((outp.name, len(payload), hashlib.sha256(payload).hexdigest()[:16]))
    elif cid.lower() == "168":
        outp = OUT / f"braille_register_{cid}_T{hexlen}.txt"
        outp.write_bytes(payload)
        extracted.append((outp.name, len(payload), hashlib.sha256(payload).hexdigest()[:16]))
    elif blen >= 4000:
        ext = ".json" if payload.lstrip().startswith((b"{", b"[")) else ".txt"
        outp = FLIGHT_DIR / f"chunk_{cid}_T{hexlen}{ext}"
        outp.write_bytes(payload)
        extracted.append((f"flight_payloads/{outp.name}", len(payload), hashlib.sha256(payload).hexdigest()[:16]))

# Also check if bronze dial is compressed/base64 inside another chunk or already JSON
# Search for "To wait they carved a dot" or "bronze" in flight chunks
dial_hits = []
for p in [OUT / x[0] for x in extracted]:
    data = p.read_bytes()
    if b"bronze" in data.lower() or b"dial" in data.lower() or b"svg" in data.lower():
        dial_hits.append((p.name, len(data)))

# 2. Download all images from eim1_link_dag.json
dag = json.loads(Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_link_dag.json").read_text())
def walk(obj):
    if isinstance(obj, str) and obj.startswith("http"):
        yield obj
    elif isinstance(obj, dict):
        for v in obj.values():
            yield from walk(v)
    elif isinstance(obj, list):
        for v in obj:
            yield from walk(v)

img_urls = sorted(u for u in set(walk(dag)) if "images.ctfassets.net" in u)
downloaded = []
for i, u in enumerate(img_urls, 1):
    name = u.rsplit("/", 1)[-1].split("?")[0]
    safe = f"{i:02d}_{name}"
    dest = IMG_DIR / safe
    if not dest.exists():
        try:
            blob = fetch(u)
            dest.write_bytes(blob)
            downloaded.append((safe, len(blob), hashlib.sha256(blob).hexdigest()[:16]))
        except Exception as exc:
            downloaded.append((safe, -1, str(exc)[:60]))
    else:
        blob = dest.read_bytes()
        downloaded.append((safe, len(blob), hashlib.sha256(blob).hexdigest()[:16]))

# Remove raw HTML so Round 1 workers don't read editorial article framing about chip optimization!
if html_path.exists():
    html_path.unlink()

manifest = {
    "extracted_flight_chunks": extracted,
    "dial_or_svg_hits": dial_hits,
    "images": downloaded,
}
(OUT / "MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(f"FLIGHT_CHUNKS={len(extracted)} DIAL_HITS={dial_hits}")
print(f"IMAGES={len(downloaded)} OK={sum(1 for _, sz, _ in downloaded if sz > 0)}")
for name, sz, h in extracted[:15]:
    print(f"  CHUNK {name}: {sz} B ({h})")
for name, sz, h in downloaded[:20]:
    print(f"  IMG   {name}: {sz} B ({h})")
