import hashlib
import json
import urllib.request
from pathlib import Path

OUT_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_pulse2_texts")
OUT_DIR.mkdir(parents=True, exist_ok=True)

TARGETS = [
    ("PALOMAR-2026-12-15-000030", "RoaminS/qec-grassl-bounds-lean4", "011aa0778bb444503a7cadd9dd1deb3c8070630f"),
    ("PALOMAR-2026-12-15-000037", "lixiviant-ai/palomar-sharp-concentration-tails", "4d4b78e3220b26dd69dc0943aed19352ddbfd68f"),
    ("PALOMAR-2026-12-15-000019", "ianchan16384-ship-it/PalomarLeanKrzyz", "cd345941d63d4312d616b00408f2f27e4dca1641"),
    ("PALOMAR-2026-12-15-000017", "Wangzhonghan311/reinhardt16", "b266c214d0c84503b48bfdc7e21aa1806871123c"),
    ("PALOMAR-2026-12-15-000034", "alexodas/TruncatedSieveFlux", "6ec5faeb74beff154b37697b89f002b81fa2eb19"),
]

def fetch(url: str) -> bytes | None:
    try:
        req = urllib.request.Request(url, headers={"User-Agent": "Aletheia-Palomar-Scout/1.0"})
        with urllib.request.urlopen(req, timeout=20) as resp:
            return resp.read()
    except Exception:
        return None

summary = []
for cid, repo, commit in TARGETS:
    slug = repo.replace("/", "__")
    rdir = OUT_DIR / slug
    rdir.mkdir(parents=True, exist_ok=True)
    # 1. Entry JSON
    entry_url = f"https://data.palomar-registry.org/entries/{cid}-v1.json"
    eb = fetch(entry_url)
    entry_meta = {}
    if eb:
        (rdir / "entry.json").write_bytes(eb)
        ed = json.loads(eb.decode("utf-8"))
        entry_meta = {
            "id": cid,
            "license": (ed.get("source") or {}).get("license"),
            "lean_toolchain": (ed.get("formalization") or {}).get("lean_toolchain"),
            "kernels": (ed.get("formalization") or {}).get("kernels") or (ed.get("verification") or {}).get("kernels"),
            "challenge_file": (ed.get("formalization") or {}).get("challenge_file"),
            "solution_file": (ed.get("formalization") or {}).get("solution_file"),
        }
    # 2. Fetch GitHub tree via API to locate README and Challenge.lean / Lean files
    tree_url = f"https://api.github.com/repos/{repo}/git/trees/{commit}?recursive=1"
    tb = fetch(tree_url)
    tree_paths = []
    if tb:
        td = json.loads(tb.decode("utf-8"))
        tree_paths = [x["path"] for x in td.get("tree", []) if x.get("type") == "blob"]
        (rdir / "tree.json").write_bytes(tb)
    # Pick files to fetch
    want = []
    for p in tree_paths:
        pl = p.lower()
        if pl in ("readme.md", "readme", "lean-toolchain", "palomar.json", "license", "license.md") or "challenge" in pl:
            want.append(p)
    if entry_meta.get("challenge_file") and entry_meta["challenge_file"] not in want:
        want.append(entry_meta["challenge_file"])
    fetched = {}
    for p in want:
        raw_url = f"https://raw.githubusercontent.com/{repo}/{commit}/{p}"
        b = fetch(raw_url)
        if b is not None:
            dest = rdir / p.replace("/", "__")
            dest.write_bytes(b)
            fetched[p] = {
                "local": str(dest),
                "bytes": len(b),
                "sha256": hashlib.sha256(b).hexdigest()[:12],
            }
    summary.append({
        "id": cid,
        "repo": repo,
        "commit": commit,
        "entry_meta": entry_meta,
        "tree_count": len(tree_paths),
        "lean_files": [p for p in tree_paths if p.endswith(".lean")][:20],
        "fetched": fetched,
    })

print(json.dumps(summary, indent=2))
