#!/usr/bin/env python3
"""Tier 3 entry for the certificate stream toolkit.

Tier 1 indexes archive members by byte range. Tier 2 writes a lossless
.nsz frame per member. This script runs the sibling Mechanism A planner:
several tail zones, and the post-order peak P(T) for port files.

The planner prints one key=value line per result and exits 0 when its
checks pass.
"""

from __future__ import annotations

import sys
from pathlib import Path

PACK = Path(__file__).resolve().parent.parent / "mech_a_pack"


def main():
    script = PACK / "tree_stack_planner.py"
    if not script.is_file():
        raise SystemExit("CHECK_FAIL: mech_a_pack/tree_stack_planner.py is missing")
    sys.path.insert(0, str(PACK))
    import tree_stack_planner

    tree_stack_planner.main()


if __name__ == "__main__":
    main()
