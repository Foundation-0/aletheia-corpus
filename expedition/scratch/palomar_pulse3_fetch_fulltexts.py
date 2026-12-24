import hashlib
import json
import subprocess
import urllib.request
from pathlib import Path

OUT_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_pulse3_texts")
OUT_DIR.mkdir(parents=True, exist_ok=True)

TARGETS = [
    ("PALOMAR-2026-12-15-000065", 1, "jjtripodo-lgtm/symmetric-platypus-capacity", "5e178f30fb02"),
    ("PALOMAR-2026-12-15-000046", 1, "cenozoic-works/rhone-theory", "d99f66a73056"),
    ("PALOMAR-2026-12-15-000049", 1, "lflowers01/oeis-a278847", "6951658a7203"),
    ("PALOMAR-2026-12-15-000054", 1, "kpcpark/big-descents-real-rooted", "4a02a18a8e58"),
    ("PALOMAR-2026-12-15-000068", 1, "Civitasmass/ring-loading-19999-16000", "0e56915bec39"),
]

def fetch(url: str):
    req = urllib.request.Request(url, headers={"User-Agent": "Aletheia-Palomar-Scout/1.0"})
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            return resp.read()
    except Exception:
        return None

summary = []
for cid, ver, repo, short_sha in TARGETS:
    slug = repo.replace("/", "__")
    rdir = OUT_DIR / slug
    rdir.mkdir(parents=True, exist_ok=True)
    ed = json.loads((rdir / "entry.json").read_text(encoding="utf-8"))
    commit = (ed.get("source") or {}).get("commit") or short_sha
    # Tree
    tb = fetch(f"https://api.github.com/repos/{repo}/git/trees/{commit}?recursive=1")
    tree_paths = []
    if tb:
        (rdir / "tree.json").write_bytes(tb)
        td = json.loads(tb.decode("utf-8"))
        tree_paths = [x["path"] for x in td.get("tree", []) if x.get("type") == "blob"]
    want = []
    for p in tree_paths:
        pl = p.lower()
        if (
            pl in ("readme.md", "readme", "lean-toolchain", "palomar.json", "formalization.yaml", "comparator.json", "lakefile.toml", "lakefile.lean")
            or "challenge" in pl
            or pl.endswith("formalization.yaml")
        ):
            want.append(p)
    # Also grab top-level Solution or main Challenge files if few
    fetched = {}
    for p in want[:15]:
        b = fetch(f"https://raw.githubusercontent.com/{repo}/{commit}/{p}")
        if b is not None:
            dest = rdir / p.replace("/", "__")
            dest.write_bytes(b)
            fetched[p] = {
                "local": str(dest),
                "bytes": len(b),
                "lines": b.decode("utf-8", errors="replace").count("\n") + 1,
                "sha256": hashlib.sha256(b).hexdigest()[:12],
            }
    summary.append({
        "id": cid,
        "repo": repo,
        "commit": commit,
        "tree_count": len(tree_paths),
        "lean_files": [p for p in tree_paths if p.endswith(".lean")][:25],
        "fetched": fetched,
    })

print(json.dumps(summary, indent=2))
