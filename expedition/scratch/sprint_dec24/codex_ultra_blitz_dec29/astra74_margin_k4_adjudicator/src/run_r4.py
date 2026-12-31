"""Isolated, sequential CPU parity runs. Recheck existing receipts without changing them."""
import argparse
import subprocess
import tempfile
import os
import sys
import hashlib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import symcancel74 as M

MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))


def run():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    check = parser.parse_args().check
    M.cpu_only()
    results = {}
    payloads = {}
    with tempfile.TemporaryDirectory() as tmp:
        for stem, name in [("verify", "VERIFICATION.json"), ("mutate", "MUTATIONS.json")]:
            src = M.ROOT / "src" / (stem + "_symcancel74.py")
            records = []
            for i, flags in enumerate(MODES):
                target = Path(tmp) / f"{stem}{i}.json"
                proc = subprocess.run([sys.executable, *flags, str(src), "--output", str(target)],
                                      cwd=M.ROOT, capture_output=True, check=False, env=dict(os.environ))
                M.need(proc.returncode == 0 and not proc.stderr, proc.stderr.decode())
                values = (proc.stdout, target.read_bytes())
                if not i:
                    reference = values
                M.need(values == reference, "byte drift " + stem)
                records.append(dict(flags=list(flags), rc=proc.returncode, stderr_bytes=len(proc.stderr),
                                    stdout=proc.stdout.decode(), stdout_sha256=hashlib.sha256(proc.stdout).hexdigest(),
                                    json_sha256=M.sha(target), json_bytes=len(values[1])))
                print(stem, *flags, "PASS", M.sha(target), flush=True)
            results[src.name] = records
            payloads[name] = reference[1]
    payloads["R4_PARITY.json"] = M.encode(dict(status="PASS", byte_identical=True, runs=results))
    for name, data in payloads.items():
        file = M.ROOT / name
        if check or (M.ROOT / "PREREGISTRATION_GPU74.json").exists():
            M.need(file.read_bytes() == data, "sealed receipt drift " + name)
        else:
            file.write_bytes(data)


if __name__ == "__main__":
    run()
