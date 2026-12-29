import pathlib
import shutil

d = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/deliverable")
for name in [".lake", "__pycache__"]:
    p = d / name
    if p.exists():
        shutil.rmtree(p)
        print("removed", name)
for p in list(d.rglob("__pycache__")):
    shutil.rmtree(p)
    print("removed", p)
for p in list(d.rglob("*.tmp")) + list(d.rglob("*~")):
    p.unlink()
    print("removed", p)
files = sorted(p.relative_to(d).as_posix() for p in d.rglob("*") if p.is_file())
print("FILE COUNT", len(files))
