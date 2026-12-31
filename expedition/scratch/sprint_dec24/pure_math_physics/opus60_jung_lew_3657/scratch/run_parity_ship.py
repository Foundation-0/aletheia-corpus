#!/usr/bin/env python3
"""Parity runner (not shipped): 3x R4 on all shipped scripts, emits R4_PARITY.json."""
import hashlib
import json
import os
import subprocess
import sys
import time

HERE = sys.argv[1]
OUT = sys.argv[2]
SCRIPTS = ["verify_jung_lew_3657.py", "independent_recheck.py",
           "verify_extensions.py", "mutate_jung_lew_3657.py"]
MODES = [["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]]
LAST = {"verify_jung_lew_3657.py": "RESULT: PASS",
        "independent_recheck.py": "RECHECK: PASS",
        "verify_extensions.py": "RESULT: PASS",
        "mutate_jung_lew_3657.py": "MUTATION: PASS (100% kill)"}

result = {
    "implementation": "CPython",
    "overall": "PASS",
    "python": sys.version.split()[0],
    "receipt": "3x R4 parity (python3 -I -B | -I -O -B | -I -B -W error)",
    "scripts": {},
}
ok_all = True
for s in SCRIPTS:
    path = os.path.join(HERE, s)
    src_hash = hashlib.sha256(open(path, "rb").read()).hexdigest()
    entry = {"script_sha256": src_hash, "modes": {}, "last_line": LAST[s]}
    stdouts = []
    for mode in MODES:
        label = " ".join(mode)
        t0 = time.time()
        proc = subprocess.run([sys.executable] + mode + [path],
                             capture_output=True, cwd=HERE, timeout=1200)
        wall = int((time.time() - t0) * 1000)
        out = proc.stdout
        stdouts.append(out)
        entry["modes"][label] = {
            "exit": proc.returncode,
            "stderr_bytes": len(proc.stderr),
            "stdout_bytes": len(out),
            "stdout_sha256": hashlib.sha256(out).hexdigest(),
            "wall_ms": wall,
        }
        if proc.returncode != 0 or proc.stderr or not out.decode().rstrip().endswith(LAST[s]):
            ok_all = False
            entry["modes"][label]["problem"] = proc.stderr.decode()[:200]
    entry["stdout_byte_identical"] = len(set(stdouts)) == 1
    entry["parity"] = "PASS" if entry["stdout_byte_identical"] else "FAIL"
    if not entry["stdout_byte_identical"]:
        ok_all = False
    result["scripts"][s] = entry
    print(s, entry["parity"], flush=True)
result["overall"] = "PASS 12/12" if ok_all else "FAIL"
with open(OUT, "w") as fh:
    json.dump(result, fh, indent=2, sort_keys=True)
    fh.write("\n")
print("overall:", result["overall"])
