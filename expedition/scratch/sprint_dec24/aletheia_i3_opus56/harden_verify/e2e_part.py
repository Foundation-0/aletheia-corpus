"""e2e_part.py REPO N K: runs part K of N of test_hypothesis_witness_i3.py; the parts together are all of its tests."""
import sys, unittest
from pathlib import Path
repo, n, k = Path(sys.argv[1]).resolve(), int(sys.argv[2]), int(sys.argv[3])
sys.path[:0] = [str(repo), str(repo / "tests")]
import test_hypothesis_witness_i3 as T
flat = []
def walk(s):
    for t in s: walk(t) if isinstance(t, unittest.TestSuite) else flat.append(t)
walk(unittest.TestLoader().loadTestsFromModule(T))
heavy = ["test_cases", "test_definitions_of_other_modules"]  # of TestRealLean: a part each
part = lambda t: heavy.index(t._testMethodName) if isinstance(t, T.TestRealLean) and t._testMethodName in heavy else n - 1
mine = [t for t in flat if part(t) == k]
r = unittest.TextTestRunner(verbosity=2).run(unittest.TestSuite(mine))
print(f"PART {k + 1}/{n}: ran {r.testsRun} of {len(flat)}, failed {len(r.failures) + len(r.errors)}, skipped {len(r.skipped)}", file=sys.stderr)
sys.exit(not r.wasSuccessful())
