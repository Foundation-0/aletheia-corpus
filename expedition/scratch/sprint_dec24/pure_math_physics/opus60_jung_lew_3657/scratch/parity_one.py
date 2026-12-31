#!/usr/bin/env python3
"""Run one script in the given modes, write a parity entry JSON. Usage:
parity_one.py <script> <out.json> <mode> [<mode>...]   mode like "-I -B"
"""
import hashlib
import json
import subprocess
import sys
import time

script, outpath = sys.argv[1], sys.argv[2]
modes = sys.argv[3:]
LAST = {"verify_jung_lew_3657.py": "RESULT: PASS",
        "independent_recheck.py": "RECHECK: PASS",
        "verify_extensions.py": "RESULT: PASS",
        "mutate_jung_lew_3657.py": "MUTATION: PASS (100% kill)"}
entry = {"script_sha256": hashlib.sha256(open(script, "rb").read()).hexdigest(),
         "modes": {}, "last_line": LAST[script]}
stdouts = []
ok = True
for label in modes:
    mode = label.split()
    t0 = time.time()
    proc = subprocess.run([sys.executable] + mode + [script], capture_output=True, timeout=1500)
    wall = int((time.time() - t0) * 1000)
    stdouts.append(proc.stdout)
    good = (proc.returncode == 0 and not proc.stderr
            and proc.stdout.decode().rstrip().endswith(LAST[script]))
    ok = ok and good
    entry["modes"][label] = {"exit": proc.returncode, "stderr_bytes": len(proc.stderr),
                             "stdout_bytes": len(proc.stdout),
                             "stdout_sha256": hashlib.sha256(proc.stdout).hexdigest(),
                             "wall_ms": wall, "ok": good}
    print(label, "rc=%d err=%d %s" % (proc.returncode, len(proc.stderr),
                                      "OK" if good else "PROBLEM"), flush=True)
entry["stdout_byte_identical"] = len(set(stdouts)) == 1
entry["parity"] = "PASS" if (entry["stdout_byte_identical"] and ok) else "FAIL"
with open(outpath, "w") as fh:
    json.dump(entry, fh, indent=2, sort_keys=True)
print("parity:", entry["parity"], "identical:", entry["stdout_byte_identical"])
