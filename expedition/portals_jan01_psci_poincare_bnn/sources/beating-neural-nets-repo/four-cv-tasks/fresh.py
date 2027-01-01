import sys
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parent / "holdback"
for n, args in [
    ("encode", ["test", "testFlip"]),
    ("maps", []),
    ("matched_net", []),
    ("metrics", []),
]:
    subprocess.run(
        [sys.executable, "-B", "-u", n + ".py", "camvid", *args], cwd=root, check=True
    )
