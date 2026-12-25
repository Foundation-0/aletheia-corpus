"""shards.py ROOT JOBS [mode...]: run every unittest in every mode; slow modules are split per test, slowest first."""
import collections, concurrent.futures as cf, os, re, subprocess, sys, time
from pathlib import Path
ROOT, JOBS = Path(sys.argv[1]).resolve(), int(sys.argv[2])
MODES = sys.argv[3:] or ["-I -B", "-I -O -B", "-I -B -W error"]
SPLIT = {"test_aletheia_cli", "test_lean_and_gates_hardening"}
RUN = """import sys,unittest
r=sys.argv[1]; sys.path[:0]=[r,r+'/tests']
l=unittest.TestLoader(); m=sys.argv[2]
s=l.loadTestsFromNames(sys.argv[3:]) if len(sys.argv)>3 else l.discover(r+'/tests',pattern=m+'.py')
x=unittest.TextTestRunner().run(s); raise SystemExit(0 if x.wasSuccessful() else 1)"""
LIST = """import sys,unittest
r=sys.argv[1]; sys.path[:0]=[r,r+'/tests']
def f(s):
    for t in s:
        yield from f(t) if isinstance(t,unittest.TestSuite) else [t.id()]
print(*f(unittest.TestLoader().discover(r+'/tests',pattern=sys.argv[2]+'.py')),sep='\\n')"""
jobs = []
for f in sorted((ROOT / "tests").glob("test_*.py")):
    names = [[]]
    if f.stem in SPLIT:
        ids = subprocess.run([sys.executable, "-I", "-B", "-c", LIST, str(ROOT), f.stem], capture_output=True, text=True, check=True).stdout.split()
        names = [ids[i::6] for i in range(6)]
    jobs += [(f.stem, n, m) for n in names for m in MODES]
jobs.sort(key=lambda j: (j[0] not in SPLIT, -(ROOT / "tests" / (j[0] + ".py")).stat().st_size))
def go(j):
    a = time.time(); p = subprocess.run([sys.executable, *j[2].split(), "-c", RUN, str(ROOT), j[0], *j[1]], cwd=ROOT, capture_output=True, text=True, timeout=900)
    n = re.search(r"^Ran (\d+)", p.stderr, re.M); s = re.search(r"skipped=(\d+)", p.stderr)
    return j, p.returncode, int(n[1]) if n else 0, int(s[1]) if s else 0, time.time() - a, p.stderr[-2500:]
tot, bad = collections.Counter(), 0
with cf.ThreadPoolExecutor(JOBS) as ex:
    res = list(ex.map(go, jobs))
for j, rc, n, s, t, err in res:
    tot[j[2]] += n; tot[j[2] + " skipped"] += s
    if rc: bad += 1; print("FAIL", j[0], j[2], "\n", err)
print(dict(tot), "failed_shards", bad, "slowest", [(j[0], round(t)) for j, *_, t, _ in sorted(res, key=lambda r: -r[4])[:3]])
raise SystemExit(1 if bad else 0)
