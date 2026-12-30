import pathlib
import shutil
import sys

p = pathlib.Path(sys.argv[1])
if p.exists():
    shutil.rmtree(p)
print('removed:', not p.exists())
sys.exit(0 if not p.exists() else 1)
