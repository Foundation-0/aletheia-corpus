import pathlib
import re

src = pathlib.Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W20_OPEN_PR_REVIEWS.md"
).read_text(encoding="utf-8", errors="replace")

out_dir = pathlib.Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews"
)
out_dir.mkdir(parents=True, exist_ok=True)

blocks = re.split(r"(?m)^(?=### )", src)
for slug, key in [
    ("fc_10780", "google-deepmind/formal-conjectures#10780"),
    ("fc_10924", "google-deepmind/formal-conjectures#10924"),
]:
    hit = next((b for b in blocks if key in (b.splitlines()[0] if b.splitlines() else "")), "")
    if hit:
        (out_dir / f"{slug}.md").write_text(hit.strip() + "\n", encoding="utf-8")
        print(f"=== {slug} ({len(hit.splitlines())}L) ===")
        for ln in hit.splitlines()[:25]:
            print(ln[:155])
    else:
        print(f"MISSING: {slug}")
