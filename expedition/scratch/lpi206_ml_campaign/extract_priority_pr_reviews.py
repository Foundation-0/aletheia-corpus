import pathlib
import re

src = pathlib.Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W20_OPEN_PR_REVIEWS.md"
).read_text(encoding="utf-8", errors="replace")

out_dir = pathlib.Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews"
)
out_dir.mkdir(parents=True, exist_ok=True)

targets = [
    ("fc_10793", "google-deepmind/formal-conjectures#10793"),
    ("fc_10794", "google-deepmind/formal-conjectures#10794"),
    ("fc_10795", "google-deepmind/formal-conjectures#10795"),
    ("atlas_59229", "facebookresearch/atlas-lean#59229"),
    ("atlas_59231", "facebookresearch/atlas-lean#59231"),
    ("atlas_59233", "facebookresearch/atlas-lean#59233"),
    ("glimmer_1", "Moissanite-Labs/glimmer#1"),
    ("quant_207", "Moissanite-Labs/quant#207"),
    ("quant_206", "Moissanite-Labs/quant#206"),
    ("quant_205", "Moissanite-Labs/quant#205"),
    ("qing_7", "Moissanite-Labs/qing#7"),
    ("gemma_8", "Moissanite-Labs/gemma#8"),
    ("holosphere_30", "Moissanite-Labs/holosphere#30"),
]

blocks = re.split(r"(?m)^(?=### )", src)
found = {}
for b in blocks:
    first = b.splitlines()[0] if b.splitlines() else ""
    for slug, key in targets:
        if key in first:
            found[slug] = b
            (out_dir / f"{slug}.md").write_text(b.strip() + "\n", encoding="utf-8")

for slug, key in targets:
    b = found.get(slug)
    if not b:
        print(f"MISSING: {slug} ({key})")
        continue
    lines = b.splitlines()
    branch = ""
    decision = ""
    checks = []
    reviewers = []
    for ln in lines[1:]:
        if "branch:" in ln:
            m = re.search(r"branch:\s*`([^`]+)`", ln)
            if m:
                branch = m.group(1)
        if "reviewDecision:" in ln:
            decision = ln.strip()[:95]
        if "Failing or cancelled check:" in ln:
            checks.append(ln.strip().replace("- Failing or cancelled check: ", "")[:90])
        if ln.startswith("**Review ") or ln.startswith("**Inline "):
            reviewers.append(ln.strip()[:90])
    print(f"{slug:14s} | br={branch[:42]:42s} | rev={len(reviewers)} | fail={len(checks)}")
    if decision:
        print(f"   {decision}")
    for r in reviewers[:2]:
        print(f"   R: {r}")
    for c in checks[:2]:
        print(f"   C: {c}")
