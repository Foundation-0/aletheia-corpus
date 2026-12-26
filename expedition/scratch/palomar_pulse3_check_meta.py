import json
import urllib.request
from pathlib import Path

OUT_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_pulse3_texts")
OUT_DIR.mkdir(parents=True, exist_ok=True)

CANDS = [
    ("PALOMAR-2026-12-16-000002", 1, "math-optimization-problems/c3a-ghr-constant", "968e7b3dc010"),
    ("PALOMAR-2026-12-15-000065", 1, "jjtripodo-lgtm/symmetric-platypus-capacity", "5e178f30fb02"),
    ("PALOMAR-2026-12-15-000049", 1, "lflowers01/oeis-a278847", "6951658a7203"),
    ("PALOMAR-2026-12-15-000046", 1, "cenozoic-works/rhone-theory", "d99f66a73056"),
    ("PALOMAR-2026-12-15-000068", 1, "Civitasmass/ring-loading-19999-16000", "0e56915bec39"),
    ("PALOMAR-2026-12-15-000054", 1, "kpcpark/big-descents-real-rooted", "4a02a18a8e58"),
    ("PALOMAR-2026-12-16-000004", 1, "QuanyuTang/planar-neumann-dirichlet-comparison-palomar", "097db4d249e4"),
    ("PALOMAR-2026-12-15-000069", 1, "cheolminkimresearch86/half-lattice-rigidity", "bbd1afd98e5d"),
]

def fetch(url: str):
    req = urllib.request.Request(url, headers={"User-Agent": "Aletheia-Palomar-Scout/1.0"})
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            return resp.read()
    except Exception as e:
        return None

for cid, ver, repo, short_sha in CANDS:
    eb = fetch(f"https://data.palomar-registry.org/entries/{cid}-v{ver}.json")
    if not eb:
        print(f"{cid}: ENTRY FETCH FAILED")
        continue
    ed = json.loads(eb.decode("utf-8"))
    src = ed.get("source") or {}
    form = ed.get("formalization") or {}
    verif = ed.get("verification") or {}
    trust = ed.get("trust") or {}
    lic = src.get("license")
    commit = src.get("commit")
    tc = form.get("lean_toolchain") or form.get("toolchain")
    kernels = verif.get("kernels") or form.get("kernels")
    cf = form.get("challenge_file")
    sf = form.get("solution_file")
    print(f"{cid} | {repo} @ {str(commit)[:12]} | lic={lic} | tc={tc} | kernels={kernels} | cf={cf} | sf={sf}")
    rdir = OUT_DIR / repo.replace("/", "__")
    rdir.mkdir(parents=True, exist_ok=True)
    (rdir / "entry.json").write_bytes(eb)
