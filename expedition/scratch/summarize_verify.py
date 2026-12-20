import os, re, sys

def summarize(path, label):
    print(f"=== {label} ===")
    if not os.path.exists(path):
        print("  MISSING")
        return
    txt = open(path, errors="replace").read().splitlines()
    pass_n = sum(1 for l in txt if "PASS leanchecker" in l)
    fail_n = sum(1 for l in txt if "FAIL/TIMEOUT" in l)
    ax = [l.strip() for l in txt if "depends on axioms:" in l]
    nonstd = [l for l in ax if not all(w in ("propext", "Classical.choice", "Quot.sound") for w in re.findall(r"[A-Za-z0-9_.]+", l.split("depends on axioms:")[1]))]
    errs = [l.strip()[:140] for l in txt if re.search(r"\berror:|unknown |FAIL|PROBE_FAIL|MISSING_OLEAN", l)]
    special = [l.strip()[:140] for l in txt if re.search(r"ZERO_|Extracted |-I -B PASS|-I -O -B PASS|-I -B -W error PASS|Using python", l)]
    print(f"  leanchecker PASS={pass_n} FAIL={fail_n} | axioms_checked={len(ax)} nonstd={len(nonstd)}")
    for s in special[:10]:
        print("  " + s)
    for e in errs[:8]:
        print("  ERR: " + e)
    for n in nonstd[:5]:
        print("  NONSTD_AX: " + n[:140])

home = os.environ["HOME"]
summarize(f"{home}/Projects/expedition/scratch/math0_maintained_abc/VERIFY_OUTPUT.txt", "ABC_IMPROVED")
summarize(f"{home}/Projects/expedition/scratch/lpi163_daze_full_paper/DAZE_VERIFY_DUMP.txt", "DAZE")
d = f"{home}/Projects/expedition/scratch/atlas_lean_pr_reviews"
print("=== ATLAS 59233 FILES ===")
for fn in ("SHARED_CONTRACT.md", "SHARED_ABC_BRIDGE.lean", "FIX_59233_SUMMARY.md", "PR_59233_BODY.md"):
    p = os.path.join(d, fn)
    print(f"  {fn}: {'EXISTS ' + str(os.path.getsize(p)) + 'B' if os.path.exists(p) else 'pending'}")
