import re, pathlib

src = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W20_OPEN_PR_REVIEWS.md").read_text(encoding="utf-8", errors="replace")
blocks = re.split(r"(?m)^(?=### )", src)
recent = []
for b in blocks:
    h = b.splitlines()[0] if b.splitlines() else ""
    if not h.startswith("### "):
        continue
    # Find all review/comment timestamps on 2026-12-20 or 2026-12-21
    dates = re.findall(r"2026-12-(20|21)T\d\d:\d\d:\d\dZ", b)
    if dates:
        cr = "CHANGES_REQUESTED" in b
        app = "APPROVED" in b
        fail = "FAILURE" in b
        # extract latest timestamp
        ts_all = sorted(re.findall(r"2026-12-(?:20|21)T\d\d:\d\d:\d\dZ", b))
        latest = ts_all[-1]
        # find reviewers on those dates
        revs = re.findall(r"\*\*Review\s+(\S+)\s+—\s+([^\s—]+)\s+—\s+(2026-12-(?:20|21)T[^\s*]+)", b)
        recent.append((latest, h[4:78], cr, app, fail, revs))

recent.sort(reverse=True)
print(f"RECENT_48H_PRS={len(recent)}")
for latest, title, cr, app, fail, revs in recent[:38]:
    flags = ",".join(x for x, v in [("CR", cr), ("APP", app), ("FAIL", fail)] if v) or "CMT"
    rev_str = ";".join(f"{r[1]}:{r[0]}" for r in revs[:2])
    print(f"{latest} [{flags}] {title[:62]} | {rev_str}")
