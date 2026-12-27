"""CPU orchestration. Run from an empty output directory with the R2 sources and runs.json."""

import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay import ROOT, ALL, read, decision, require


def worker(script, tag, *args):
    post = ROOT / (tag + ".post.json")
    if post.exists():
        require(read(post.name)["guard_rc"] == 0 and read(tag + ".json")["tag"] == tag, "incomplete")
        return
    subprocess.run(["bash", "run.sh", script, tag, *map(str, args)], cwd=ROOT, check=True)


def train(tag, arm, seed, peak, decay, muon=False):
    worker("train.py", tag, arm, seed, peak, 8192, work, decay, *(["muon"] if muon else []))


def assess(tag):
    worker("evaluate.py", tag + ".eval", tag, work)


if __name__ == "__main__":
    work = Path(sys.argv[1]).resolve()
    require(work.parent == Path("/tmp") and work.is_dir(), "temp required")
    plan = read("runs.json")
    # Existing finished workers are checked before resuming the suite.
    worker("pilot_train.py", "pilot", "llama_rope", 370, 0.0025, 6144, "-")
    for arm in ALL:
        for tag, peak, decay in plan[arm]:
            train(tag, arm, 370, peak, decay, tag.endswith("370c"))
    for arm in ALL[::-1]:
        r = max([read(a + ".json") for a, _, _ in plan[arm]], key=decision)
        train(arm + "_371", arm, 371, r["peak"], r.get("decay", 0.1), r.get("muon", False))
    for arm in ("qwen4_hd", "cdqi", "no_csot", "no_delay", "llama_rope", "alibi"):
        r = max([read(a + ".json") for a, _, _ in plan[arm]], key=decision)
        assess(r["tag"])
        assess(arm + "_371")
    subprocess.run(["bash", "repeat.sh"], cwd=ROOT, check=True)
