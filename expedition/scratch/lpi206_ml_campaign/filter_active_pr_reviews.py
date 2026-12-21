import re, pathlib

src = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W20_OPEN_PR_REVIEWS.md").read_text(encoding="utf-8", errors="replace")
targets = [
    "Moissanite-Labs/diffusion",
    "Moissanite-Labs/interp",
    "Moissanite-Labs/quant",
    "Moissanite-Labs/train",
    "Moissanite-Labs/kernels",
    "Moissanite-Labs/hone",
    "Moissanite-Labs/stack",
    "Moissanite-Labs/glimmer",
    "Moissanite-Labs/gemma",
    "Moissanite-Labs/qwen",
    "Moissanite-Labs/inkling",
    "Moissanite-Labs/weft",
    "1337isnot1337/",
    "lxe/inference-optimization",
    "facebookresearch/atlas-lean",
    "google-deepmind/formal-conjectures",
]

out_lines = []
# Parse headings/entries in REPORT_W20_OPEN_PR_REVIEWS.md
blocks = re.split(r"(?m)^(?=###? )", src)
matched = []
for b in blocks:
    first = b.splitlines()[0] if b.splitlines() else ""
    if any(t in first for t in targets):
        # Extract key status lines
        lines = b.splitlines()
        meta = [l for l in lines[:18] if any(k in l for k in ["URL", "Decision", "Review", "Merge", "Checks", "Branch", "CHANGES_REQUESTED", "APPROVED", "Unresolved", "Comment", "Updated", "review", "comment"])]
        matched.append((first, len(b), meta[:4], b))

# Also write full filtered report for fixers
out_path = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W20_ACTIVE_REPO_PR_REVIEWS.md")
with out_path.open("w", encoding="utf-8") as f:
    f.write(f"# Filtered Active-Campaign Open PR Reviews ({len(matched)} PRs)\n\n")
    for first, sz, meta, b in matched:
        f.write(b.rstrip() + "\n\n---\n\n")

print(f"TOTAL_BLOCKS={len(blocks)} MATCHED_ACTIVE={len(matched)}")
# Print summary of PRs with CHANGES_REQUESTED, unresolved threads, or review comments
for first, sz, meta, b in matched:
    has_action = any(k in b for k in ["CHANGES_REQUESTED", "unresolved", "Unresolved", "Review comments", "review comment", "CONFLICTING", "FAIL"])
    tag = "ACTION" if has_action else "CLEAN"
    # find decision/comment summary
    m_dec = re.search(r"(CHANGES_REQUESTED|APPROVED|REVIEW_REQUIRED|COMMENTED)", b)
    dec = m_dec.group(1) if m_dec else "-"
    m_thr = re.search(r"(\d+)\s+unresolved", b, re.I)
    thr = m_thr.group(1) if m_thr else "0"
    if tag == "ACTION" or "diffusion" in first or "interp" in first or "1337" in first or "lxe" in first or "atlas-lean" in first or "formal-conjectures" in first:
        print(f"[{tag}] {first[:85]} | dec={dec} thr={thr} sz={sz}")
