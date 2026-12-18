#!/usr/bin/env python3
"""Extract tool outputs for the four audit scripts from the session log."""
import json

LOG = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/w2_hexagon_trust_chain_nano.log"
SCRIPTS = ["audit_opaque.py", "audit_keys.py", "audit_links.py", "audit_opaque_kind.py"]

with open(LOG) as f:
    text = f.read()

# Skip non-JSON preamble: find first '[' that starts the array
start = text.find("[\n")
if start == -1:
    start = text.find("[")
dec = json.JSONDecoder()
data, end = dec.raw_decode(text, start)

print(f"parsed {len(data)} entries")
entries = data if isinstance(data, list) else [data]

results = {s: [] for s in SCRIPTS}
for e in entries:
    if not isinstance(e, dict) or e.get("type") != "effect":
        continue
    detail = e.get("detail", {}) or {}
    inp = detail.get("input", {}) or {}
    cmd = inp.get("command", "") or ""
    for s in SCRIPTS:
        if s in cmd and "python" in cmd:
            st = e.get("state", {}) or {}
            out = st.get("output", {}) or {}
            results[s].append({
                "id": e.get("id"),
                "stdout": out.get("stdout", ""),
                "stderr": out.get("stderr", ""),
                "outputText": st.get("outputText", ""),
            })

for s in SCRIPTS:
    print(f"===== {s}: {len(results[s])} entries =====")
    for i, r in enumerate(results[s]):
        print(f"  [{i}] id={r['id']} stdout_len={len(r['stdout'])} stderr_len={len(r['stderr'])} outputText_len={len(r['outputText'])}")
        if r["stderr"]:
            print(f"       stderr head: {r['stderr'][:300]!r}")

# Save full outputs to files for inspection
import os
os.makedirs("extracted", exist_ok=True)
for s in SCRIPTS:
    for i, r in enumerate(results[s]):
        fn = f"extracted/{s.replace('.py','')}_{i}.stdout.txt"
        with open(fn, "w") as f:
            f.write(r["stdout"])
        if r["outputText"] and r["outputText"] != r["stdout"]:
            with open(f"extracted/{s.replace('.py','')}_{i}.outputText.txt", "w") as f:
                f.write(r["outputText"])
print("saved to extracted/")
