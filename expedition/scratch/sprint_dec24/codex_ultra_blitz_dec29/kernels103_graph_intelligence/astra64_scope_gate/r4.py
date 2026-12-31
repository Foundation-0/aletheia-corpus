"""Re-run deterministic CPU scripts identically with and without optimization and with fatal warnings."""

import subprocess, sys, os, json, hashlib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from design64 import ROOT, write, need

os.chdir(ROOT)
bins = Path.home() / ".venvs/aletheia-gpu/bin/python3"
results = []
for file in ("mutate_short_gate.py", "verify_short_gate.py"):
    ref = None
    for flags in ("-I -B", "-I -O -B", "-I -B -W error"):
        p = subprocess.run([str(bins), *flags.split(), file], capture_output=True)
        if p.returncode or p.stderr:
            raise RuntimeError(file + " " + flags + " " + p.stderr.decode())
        if ref is None:
            ref = p.stdout
        need(p.stdout == ref, "mode parity")
        results.append(
            dict(
                file=file,
                mode=flags,
                exit=p.returncode,
                stderr_bytes=len(p.stderr),
                stdout_sha256=hashlib.sha256(p.stdout).hexdigest(),
            )
        )
        print(file, flags, "PASS", flush=True)
    if file.startswith("mutate"):
        stats = json.loads(ref)
        need(
            stats["killed"] == stats["total"]
            and stats["survivors"] == stats["crashes"] == 0,
            "mutation failure",
        )
        write("MUTATIONS.json", stats)
write("R4_PARITY.json", results)
