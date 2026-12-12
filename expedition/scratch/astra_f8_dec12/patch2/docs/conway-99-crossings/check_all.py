"""Run all Conway-99 finite checks (Python degree-list checks and C++20 labeled check)."""
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def main():
    py_flags = ["-I", "-B"] + ["-O"] * sys.flags.optimize
    for warn in sys.warnoptions:
        py_flags.extend(["-W", warn])
    for script in ("verify_base.py", "refinement.py", "crossings.py"):
        subprocess.run([sys.executable, *py_flags, str(HERE / script)], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "check_labeled"
        subprocess.run(
            [
                "c++",
                "-std=c++20",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                str(HERE / "check_labeled.cpp"),
                "-o",
                str(exe),
            ],
            check=True,
        )
        subprocess.run([str(exe)], check=True)


if __name__ == "__main__":
    main()
