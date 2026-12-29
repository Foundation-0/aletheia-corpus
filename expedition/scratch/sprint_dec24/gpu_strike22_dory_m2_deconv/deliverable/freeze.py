"""Write a one-time selection receipt before any test access."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from study import *

selection = result("select")
check(all(selection[k] == v for k, v in rank(selection["scores"]).items()), "rank")
files = [HERE / "pins.json", HERE / "PROTOCOL.md", HERE / "guard.sh"]
files.extend(
    HERE / name
    for name in (
        "core.py",
        "driver.py",
        "fit.py",
        "ridge.py",
        "study.py",
        "prepare.py",
        "readout.py",
        "data.py",
        "lens.py",
        "freeze.py",
    )
)
for stage in ["inputs", "teacher", "controls", "jacobi", "gs90", "gs100", "select"]:
    files.append(RES / (stage + ".json"))
    if stage != "inputs":
        f = RES / (stage + ".post_exit_mib")
        check(
            int(f.read_text()) < 50
            and read(RES / (stage + ".json"))["cleanup_bytes"] == 0,
            stage,
        )
        files.append(f)
for tag in selection["scores"]:
    slots(tag)
with (RES / "freeze.sha256").open("x") as f:
    for path in sorted(files):
        print(sha(path), path.relative_to(HERE), sep="  ", file=f)
print(selection["BEST"], verify_freeze())
save(RES / "candidate.json", candidate())
