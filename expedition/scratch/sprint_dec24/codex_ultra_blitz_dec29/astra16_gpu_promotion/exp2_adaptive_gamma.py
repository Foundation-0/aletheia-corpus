"""E2. The analytic g* maximizes (a-gb)/(1+q+qg^2)."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import fraction_law
from nvml_meter import run
from study import study

if __name__ == "__main__":
    print(fraction_law())
    run("E2", lambda board, pre: study(board, pre, False))
