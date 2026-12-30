#!/usr/bin/env python3
"""Remove task-local ship_work_sync4 clones after verified pushes."""
import shutil
import sys
from pathlib import Path

TARGET = Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium"
    "/scratch/sprint_dec24/continuum_pr101_equilibrium/ship_work_sync4"
)


def main():
    if len(sys.argv) > 1:
        sub = TARGET / sys.argv[1]
        if sub.exists():
            shutil.rmtree(sub)
        print("DELETED", sys.argv[1], not sub.exists())
    else:
        if TARGET.exists():
            shutil.rmtree(TARGET)
        print("DELETED ship_work_sync4", not TARGET.exists())


if __name__ == "__main__":
    main()
