"""Run the official structural/identity/novelty verdict on main, without repeating its CLI refuter."""

import sys, json, subprocess, os
from pathlib import Path

os.environ["QLDPC_BOARD_CACHE"] = ""
base = Path(sys.argv[1] if len(sys.argv) > 1 else ".work/stage").resolve()
sys.path.insert(0, str(base / "verify"))
from validate_candidate import validate_candidate

out = Path("results/validator")
out.mkdir(exist_ok=True)
sha = subprocess.check_output(["git", "-C", base, "rev-parse", "HEAD"], text=True).strip()
(out / "base.txt").write_text(sha + "\n")
for p in sorted(Path("candidates").glob("*/codes/*.json")):
    v = validate_candidate(json.loads(p.read_bytes()), seed=57, refute=False)
    (out / p.name).write_text(json.dumps(v, indent=2) + "\n")
    print(p.name, v["passed"], v["gates"]["novelty"]["board_advancing"], flush=True)
    if not v["passed"] or not v["gates"]["novelty"]["board_advancing"]:
        raise ValueError(p)
