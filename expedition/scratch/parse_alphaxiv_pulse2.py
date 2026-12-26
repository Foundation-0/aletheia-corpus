import json
import os
import re
import subprocess

STEPS = {
    "2610.27699": "[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/f26b9b8b-4acd-4ce0-a172-980464b12362/.system_generated/steps/28/output.txt",
    "2611.08363": "[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/f26b9b8b-4acd-4ce0-a172-980464b12362/.system_generated/steps/29/output.txt",
    "2612.lean-hardware-verification-adversarial-audit": "[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/f26b9b8b-4acd-4ce0-a172-980464b12362/.system_generated/steps/30/output.txt",
    "2609.30362": "[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/f26b9b8b-4acd-4ce0-a172-980464b12362/.system_generated/steps/31/output.txt",
    "2612.15239": "[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/f26b9b8b-4acd-4ce0-a172-980464b12362/.system_generated/steps/32/output.txt",
}

OUT_DIR = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pulse2_texts"
os.makedirs(OUT_DIR, exist_ok=True)

for pid, path in STEPS.items():
    with open(path, "r", encoding="utf-8", errors="replace") as f:
        raw = f.read()
    # Strip any Created At / Completed At header if present
    lines = raw.splitlines()
    clean_lines = [l for l in lines if not l.startswith("Created At:") and not l.startswith("Completed At:")]
    text = "\n".join(clean_lines)
    # Try JSON unwrapping if MCP wrapped it
    stripped = text.strip()
    if stripped.startswith("{") and stripped.endswith("}"):
        try:
            obj = json.loads(stripped)
            if isinstance(obj, dict):
                for k in ("content", "text", "fullText", "body"):
                    if k in obj and isinstance(obj[k], str):
                        text = obj[k]
                        break
        except Exception:
            pass

    out_path = os.path.join(OUT_DIR, f"{pid}.txt")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(text)

    urls = sorted(set(re.findall(r"https?://(?:github\.com|huggingface\.co|gitlab\.com)/[^\s\)\]>\",]+", text)))
    headings = [l.strip() for l in text.splitlines() if re.match(r"^(?:#{1,4}\s+|\d+(?:\.\d+)?\s+[A-Z]|(?:Theorem|Proposition|Lemma|Definition|Corollary|Algorithm|Limitation)\s*\d*)", l.strip())]
    print("=" * 80)
    print(f"ID: {pid} | chars={len(text)} | lines={len(text.splitlines())}")
    print("HEAD (first 25 non-empty lines):")
    ne = [l.strip() for l in text.splitlines() if l.strip()][:25]
    for l in ne:
        print("  ", l[:140])
    print("REPOS/URLS:", urls[:10])
    print("HEADINGS/THEOREMS (first 30):")
    for h in headings[:30]:
        print("  ", h[:140])
