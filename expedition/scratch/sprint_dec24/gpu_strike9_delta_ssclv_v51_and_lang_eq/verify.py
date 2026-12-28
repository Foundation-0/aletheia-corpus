"""Run the release check from the experiment directory."""

from pathlib import Path
import runpy

runpy.run_path(
    str(Path(__file__).resolve().parent / "deliverable/src/verify.py"),
    run_name="__main__",
)
