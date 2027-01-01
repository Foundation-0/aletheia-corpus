"""Entry point. Bounded derivation is equant_series.py."""

import runpy
from pathlib import Path

runpy.run_path(str(Path(__file__).with_name("equant_series.py")), run_name="__main__")
