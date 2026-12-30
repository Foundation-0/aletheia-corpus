"""One validation lock. Test access is a separate sealed transition."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from calibration55 import *
from register55 import plan

SOURCES = "calibration55.py metrics48.py core55.py test55.py live55.py serve55.py lock55.py evaluate55.sh".split()


def seals():
    for name in ["PREREGISTRATION", "LOCK", "TEST_OPEN"]:
        check(
            digest(name + ".json") + "  " + name + ".json\n" == Path(name + ".sha256").read_text(),
            "seal " + name,
        )


def pin(stage):
    check(not Path("TEST_OPEN.json").exists(), "test already open")
    pr = obj("PREREGISTRATION.json")
    check(pr == dict(plan(), registered_ns=pr["registered_ns"]), "preregistration")
    artifacts = {}
    for m in MODELS:
        tag = "raw/fit_" + m
        check(
            obj(tag + ".run.json")["cleanup_ok"]
            and Path(tag + ".post_mib").read_text().split()[1] == "0",
            "cleanup",
        )
        for row, seed in zip(obj(tag + ".freeze.json")["fits"], SEEDS, strict=True):
            stem = "raw/" + m + str(seed)
            check(row["sha"] == digest(stem + ".pt"), "head")
            for ext in [".pt", ".val.json"]:
                artifacts[stem + ext] = digest(stem + ext)
    result, grid = selection()
    result.update(
        cuda_build=digest("build/ledger48.so"),
        preregistration=digest("PREREGISTRATION.json"),
        artifacts=artifacts,
        sources={f: digest(f) for f in SOURCES},
    )
    if stage == "lock":
        table("POINTER_GRID.csv", grid)
        dump("LOCK.json", dict(result, locked_ns=time.time_ns()), True)
        print(result["arm"], result["scores"])
        print([r for r in grid if r["threshold"] == result["threshold"]])
    elif stage == "open":
        check(
            obj("LOCK.json") == dict(result, locked_ns=obj("LOCK.json")["locked_ns"]), "recompute lock"
        )
        check(
            all(
                digest(n + ".json") == Path(n + ".sha256").read_text().split()[0]
                for n in ["LOCK", "PREREGISTRATION"]
            ),
            "seal",
        )
        dump("TEST_OPEN.json", dict(lock=digest("LOCK.json"), opened_ns=time.time_ns()), True)
        seals()
    else:
        raise ValueError("lock/open")


if __name__ == "__main__":
    pin(sys.argv[1])
