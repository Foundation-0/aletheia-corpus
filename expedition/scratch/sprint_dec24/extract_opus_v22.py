import json
import os
import shutil

BASE = os.path.expanduser("~/Projects/expedition/scratch/sprint_dec24")
LOG = os.path.join(BASE, "OPUS55_V22_PURE_MATH_UNIFICATION.log")
OUT = os.path.join(BASE, "OPUS55_V22_EXTRACTED_COMPUTATIONS.md")
TMP_SRC = "/tmp/opus_v22_checks"
PERSIST_DST = os.path.join(BASE, "opus_v22_checks")

if os.path.isdir(TMP_SRC):
    os.makedirs(PERSIST_DST, exist_ok=True)
    for name in os.listdir(TMP_SRC):
        s = os.path.join(TMP_SRC, name)
        d = os.path.join(PERSIST_DST, name)
        if os.path.isfile(s):
            shutil.copy2(s, d)

entries = []
with open(LOG, "r", encoding="utf-8", errors="replace") as f:
    for line in f:
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            obj = json.loads(line)
        except Exception:
            continue
        t = obj.get("type")
        if t == "assistant":
            for c in obj.get("message", {}).get("content", []):
                if c.get("type") == "text" and c.get("text", "").strip():
                    entries.append(("ASSISTANT", c["text"].strip()))
        elif t == "user":
            for c in obj.get("message", {}).get("content", []):
                if c.get("type") == "tool_result":
                    content = c.get("content", "")
                    if isinstance(content, list):
                        content = "\n".join(
                            x.get("text", "") for x in content if isinstance(x, dict)
                        )
                    content = str(content).strip()
                    if any(
                        k in content
                        for k in (
                            "cofactor",
                            "syndrome",
                            "PASS",
                            "g_n",
                            "gcd",
                            "sha256",
                            "800-204-20",
                            "792-88-19",
                            "396-36-11",
                            "612-68-18",
                            "weight",
                            "rank",
                            "bound",
                        )
                    ):
                        entries.append(("TOOL_RESULT", content[:3500]))

with open(OUT, "w", encoding="utf-8") as out:
    out.write("# Extracted 62-Turn Opus 5.5 V22 Evidence & Verified Computations\n\n")
    out.write(f"Persisted check scripts directory: `{PERSIST_DST}`\n\n")
    for idx, (kind, text) in enumerate(entries, 1):
        out.write(f"## [{idx}] {kind}\n\n{text}\n\n")

print(f"Wrote {len(entries)} blocks ({os.path.getsize(OUT)} B) to {OUT}")
if os.path.isdir(PERSIST_DST):
    print("Persisted files:", sorted(os.listdir(PERSIST_DST)))
