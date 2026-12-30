import sys, tempfile; from pathlib import Path
repo = Path(sys.argv[1]).resolve(); sys.path[:0] = [str(repo), str(repo / "tests")]
import test_hypothesis_witness_i3 as T
hw, cl = T.hw, T.cl
c = T.TestRealLean("test_the_proposed_statement_is_accepted"); c.setUp()
names = [n for n, (*_, l) in T.CASES.items() if l in (T.MISSING, T.INNER) and n != "PrivateCompanion"]
print(c.build({n: T.file_of(n) for n in names}).returncode)
files = {n: [] for n in names}
for f in hw.check_lean(c.tree, cl.scan_tree(c.tree), 300)[0]:
    files[f["claim"].split(".")[0]].append(f["detail"].split("expected `")[1][:-1] + " := sorry\n")
b = c.build({n: T.file_of(n).replace(f"end {n}\n", "".join(m) + f"end {n}\n") for n, m in files.items()}); print(b.returncode)
for f in hw.check_lean(c.tree, cl.scan_tree(c.tree), 300)[0]:
    if f["code"] != hw.UNTRUSTED: print(f, files[f["claim"].split(".")[0]])
c.doCleanups()
