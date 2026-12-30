"""E1. The three dilated arms solve the same triangular system."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from nvml_meter import run
from study import study

if __name__ == "__main__":
    run("E1", lambda board, pre: study(board, pre, True))
