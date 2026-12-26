import re, pathlib

src = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W20_OPEN_PR_REVIEWS.md").read_text(encoding="utf-8", errors="replace")
# First check if 1337, lxe, diffusion, interp#37, quant#208 appear ANYWHERE in the 7MB file
for probe in ["Moissanite-Labs/diffusion", "interp#37", "quant#208", "1337isnot1337", "lxe/inference-optimization"]:
    hits = [line[:120] for line in src.splitlines() if probe in line]
    print(f"PROBE {probe}: {len(hits)} hits" + (f" -> {hits[0]}" if hits else ""))

print("--- DETAILED SUMMARIES ---")
blocks = re.split(r"(?m)^(?=### )", src)
want = [
    "facebookresearch/atlas-lean#59229",
    "facebookresearch/atlas-lean#59231",
    "facebookresearch/atlas-lean#59233",
    "google-deepmind/formal-conjectures#10793",
    "google-deepmind/formal-conjectures#10794",
    "google-deepmind/formal-conjectures#10795",
    "google-deepmind/formal-conjectures#10780",
    "google-deepmind/formal-conjectures#10924",
    "Moissanite-Labs/glimmer#1",
    "Moissanite-Labs/train#4",
    "Moissanite-Labs/quant#207",
]
for b in blocks:
    h = b.splitlines()[0] if b.splitlines() else ""
    if any(w in h for w in want):
        print(f"\n{h[:100]}")
        for line in b.splitlines()[1:25]:
            s = line.strip()
            if s and not s.startswith("```"):
                print("  " + s[:130])
                if len(s) > 40 and ("REQUEST" in s or "review" in s.lower() or "fail" in s.lower() or "error" in s.lower() or "block" in s.lower()):
                    pass
