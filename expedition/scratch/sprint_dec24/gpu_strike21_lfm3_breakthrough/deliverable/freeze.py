"""Seal every file used for fitting, evaluation or release decisions before tests."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from preflight import sha

HERE = Path(__file__).resolve().parent
RES = HERE / "results"
STAGES = (
    "start",
    "second",
    "gs",
    "third",
    "lut_global",
    "lut_per_proj",
    "ablation",
    "selection",
)
FILES = (
    "PROTOCOL.md",
    "ABLATION.md",
    "run.sh",
    "pins.json",
    "m2_grid.json",
    "results/registration.sha256",
    "results/overlap.json",
    "results/drift.json",
    *("results/" + s + ".json" for s in STAGES),
    *(p.name for p in sorted(HERE.glob("*.py")) if not p.name.startswith("test_")),
)
LOCK = RES / "freeze.sha256"


def manifest():
    for line in (RES / "registration.sha256").read_text().splitlines():
        expected, name = line.split()
        if sha(HERE / name) != expected:
            raise ValueError(name)
    return "".join(f"{sha(HERE / name)}  {name}\n" for name in FILES)


def verify():
    if LOCK.read_text() != manifest():
        raise ValueError("freeze mismatch")
    return sha(LOCK)


if __name__ == "__main__":
    contents = manifest()
    with LOCK.open("x") as f:
        f.write(contents)
    print("frozen", verify())
