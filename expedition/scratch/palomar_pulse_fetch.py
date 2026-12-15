import json
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

STATE_PATH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/palomar_portal_state.json")
OUT_PATH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_live_diff.json")

with open(STATE_PATH, "r", encoding="utf-8") as f:
    state = json.load(f)

seen = state.get("seen_cert_ids", {})
last_rev = state["registry_snapshot"]["revision"]

def fetch_text(url: str) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": "Aletheia-Palomar-Scout/1.0"})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return resp.read().decode("utf-8")

feed_raw = fetch_text("https://data.palomar-registry.org/feed.xml")
root = ET.fromstring(feed_raw)

feed_entries = []
for item in root.findall(".//item"):
    feed_entries.append({
        "title": item.findtext("title"),
        "link": item.findtext("link"),
        "pubDate": item.findtext("pubDate"),
        "guid": item.findtext("guid"),
    })
if not feed_entries:
    ns = {"atom": "http://www.w3.org/2005/Atom"}
    for entry in root.findall("atom:entry", ns):
        feed_entries.append({
            "title": entry.findtext("atom:title", default="", namespaces=ns),
            "id": entry.findtext("atom:id", default="", namespaces=ns),
            "updated": entry.findtext("atom:updated", default="", namespaces=ns),
        })

# Paginate /api/v1/results up to 10 pages or until an entire page is already seen with same version
url = "https://data.palomar-registry.org/api/v1/results"
all_fetched_entries = []
new_certs = []
updated_versions = []
first_meta = {}

for page_idx in range(15):
    page_data = json.loads(fetch_text(url))
    if page_idx == 0:
        first_meta = {
            "schema_version": page_data.get("schema_version"),
            "revision": page_data.get("revision"),
            "release": page_data.get("release"),
            "totals": page_data.get("totals"),
            "dropped": page_data.get("dropped"),
            "message": page_data.get("message"),
        }
    entries = page_data.get("entries", [])
    page_new = 0
    for e in entries:
        all_fetched_entries.append(e)
        cid = e.get("id")
        ver = e.get("version", 1)
        if cid not in seen:
            new_certs.append(e)
            page_new += 1
        else:
            prev_v = seen[cid].get("v", 1)
            if ver > prev_v:
                updated_versions.append({"prev_v": prev_v, "entry": e})
                page_new += 1
    next_cursor = page_data.get("next")
    print(f"Page {page_idx}: {len(entries)} entries, {page_new} new/updated, next={bool(next_cursor)}")
    if not next_cursor or (page_idx >= 2 and page_new == 0):
        break
    url = f"https://data.palomar-registry.org/api/v1/results?cursor={next_cursor}"

# Also fetch browse/index.json to get exact global summary if needed
browse_raw = fetch_text("https://data.palomar-registry.org/browse/index.json")
browse_data = json.loads(browse_raw)

summary = {
    "last_rev": last_rev,
    "live_meta": first_meta,
    "browse_meta": {k: v for k, v in browse_data.items() if k != "entries" and k != "results"} if isinstance(browse_data, dict) else {},
    "new_certs_count": len(new_certs),
    "updated_versions_count": len(updated_versions),
    "new_certs": new_certs,
    "updated_versions": updated_versions,
    "feed_count": len(feed_entries),
    "feed_head": feed_entries[:15],
}

with open(OUT_PATH, "w", encoding="utf-8") as f:
    json.dump(summary, f, indent=2)

print("Saved diff to", OUT_PATH)
print("New certs:", len(new_certs), "Updated versions:", len(updated_versions))
for c in new_certs:
    print(f"  NEW {c.get('id')} v{c.get('version')} | {c.get('trust_level')} | {c.get('published')} | {c.get('repository')} | {c.get('title')[:80]}")
for u in updated_versions:
    c = u["entry"]
    print(f"  UPD {c.get('id')} v{u['prev_v']}->v{c.get('version')} | {c.get('trust_level')} | {c.get('published')} | {c.get('repository')} | {c.get('title')[:80]}")
