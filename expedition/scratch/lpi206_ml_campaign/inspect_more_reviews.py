import re, pathlib

src = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W20_OPEN_PR_REVIEWS.md").read_text(encoding="utf-8", errors="replace")
for line in src.splitlines():
    if "1337isnot1337" in line:
        print("1337:", line[:155])

blocks = re.split(r"(?m)^(?=### )", src)
want = [
    "facebookresearch/atlas-lean#59233",
    "google-deepmind/formal-conjectures#10793",
    "google-deepmind/formal-conjectures#10794",
    "google-deepmind/formal-conjectures#10795",
    "Moissanite-Labs/glimmer#1",
    "Moissanite-Labs/train#4",
    "Moissanite-Labs/quant#207",
]
for b in blocks:
    h = b.splitlines()[0] if b.splitlines() else ""
    if any(w in h for w in want):
        print(f"\n=== {h[:90]}")
        cnt = 0
        for line in b.splitlines()[1:]:
            s = line.strip()
            if not s or s.startswith("```"):
                continue
            if any(k in s for k in ["URL:", "reviewDecision:", "Failing", "Review ", "Verdict", "1.", "2.", "3.", "4.", "Blocking", "Request", "error", "Error", "comment"]):
                print("  " + s[:145])
                cnt += 1
                if cnt >= 6:
                    break
