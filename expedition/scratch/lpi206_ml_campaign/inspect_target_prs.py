import re, pathlib

src = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W20_OPEN_PR_REVIEWS.md").read_text(encoding="utf-8", errors="replace")
blocks = re.split(r"(?m)^(?=### )", src)

# Check specific repos/PRs of highest priority
keys = [
    "Moissanite-Labs/diffusion#",
    "Moissanite-Labs/interp#",
    "Moissanite-Labs/quant#20",
    "Moissanite-Labs/glimmer#",
    "Moissanite-Labs/train#",
    "1337isnot1337/",
    "lxe/",
    "facebookresearch/atlas-lean#",
    "google-deepmind/formal-conjectures#",
]
found = []
for b in blocks:
    h = b.splitlines()[0] if b.splitlines() else ""
    if any(k in h for k in keys):
        # Extract review decision, reviewer, checks, and first review snippet
        dec = re.search(r"Review decision:\s*(.+)", b)
        rev = re.findall(r"Reviewer:\s*`?([^`\n|]+)`?", b)
        chk = re.search(r"(?:Checks|Failing checks|Status):\s*(.+)", b)
        m_cr = "CHANGES_REQUESTED" in b
        m_ap = "APPROVED" in b
        m_cf = "CONFLICT" in b
        m_rv = re.findall(r"(?:orda-aska|abu-aska|zero-aska|1337isnot1337|lxe|codex|claude|coderabbit|copilot|github-actions|[^\s]+-bot)", b, re.I)
        reviewers = sorted(set(m_rv))[:4]
        found.append((h, m_cr, m_ap, m_cf, reviewers, len(b)))

print(f"FOUND_TARGET_PRS={len(found)}")
for h, cr, ap, cf, revs, sz in found:
    flags = ",".join(x for x, v in [("CR", cr), ("APP", ap), ("CONF", cf)] if v) or "INFO"
    print(f"[{flags}] {h[4:78]} | revs={revs} sz={sz}")
