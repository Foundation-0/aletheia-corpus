#!/usr/bin/env python3
import shutil, subprocess, sys, os, time
from pathlib import Path
BUNDLE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/butson_nonabelian_group_cores_bh15_bh17")
WORK = Path("/dev/shm/capture_work4")
if WORK.exists():
    shutil.rmtree(WORK)
shutil.copytree(BUNDLE, WORK, ignore=shutil.ignore_patterns("__pycache__"))
env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
tests = [
    ("rowA lag1", "verify_butson_nonabelian.py", ("for shift in shifts)", "for shift in shifts[:1])")),
    ("rowA lag1", "independent_oracle.py", ("for lag in translated:", "for lag in translated[:1]:")),
    ("rowB iso", "verify_butson_nonabelian.py",
     ("mapping[left[x][y]] == right[mapping[x]][mapping[y]]",
      "mapping[left[x][y]] != right[mapping[x]][mapping[y]]")),
    ("rowB iso", "independent_oracle.py", ("colors_a[x] != colors_b[y]", "colors_a[x] == colors_b[y]")),
    ("rowC lag3", "verify_butson_nonabelian.py", ("for shift in shifts)", "for shift in shifts[:3])")),
    ("rowC lag3", "independent_oracle.py", ("for lag in translated:", "for lag in translated[:3]:")),
]
for label, engine, (old, new) in tests:
    path = WORK / engine
    source = (BUNDLE / engine).read_text()
    assert source.count(old) == 1, (label, engine)
    path.write_text(source.replace(old, new, 1))
    s = time.perf_counter()
    run = subprocess.run([sys.executable, "-I", "-B", str(path), "--root", str(WORK), "--math", "search"],
                         capture_output=True, env=env, timeout=120)
    print(f"{label} {engine}: {time.perf_counter()-s:.1f}s rc={run.returncode} "
          f"out={run.stdout.decode().strip()!r} err={run.stderr.decode().strip()!r}")
    path.write_text(source)
shutil.rmtree(WORK)
