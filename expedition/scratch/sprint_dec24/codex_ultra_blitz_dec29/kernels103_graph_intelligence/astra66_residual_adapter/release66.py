"""Regenerate summaries and receipts from the sealed observations, with no model or GPU access."""

import sys, subprocess, hashlib, json
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cpu66 import offline

offline()
from verify_astra66 import (
    MODES,
    REPORT,
    manifest_text,
    need,
    ROOT,
    write,
    study,
    compare,
    hardware,
)
from tables66 import emit


def run_one(file, mode, args=()):
    cmd = [
        str(Path.home() / ".venvs/aletheia-gpu/bin/python3"),
        *mode.split(),
        file,
        *args,
    ]
    p = subprocess.run(cmd, cwd=ROOT, capture_output=True)
    need(p.returncode == 0 and not p.stderr, " ".join(cmd) + "\n" + p.stderr.decode())
    print(file, mode, "RC=0 stderr=0", flush=True)
    return p.stdout


def record(file, mode, stdout):
    return dict(
        file=file,
        mode=mode,
        exit=0,
        stderr_bytes=0,
        stdout_sha256=hashlib.sha256(stdout).hexdigest(),
    )


def release():
    from report66 import render

    emit(study())
    emit(compare())
    emit(hardware())
    mutation = "mutate_astra66.py"
    verify = "verify_astra66.py"
    receipts = []
    runs = [run_one(mutation, flags) for flags in MODES]
    need(len(set(runs)) == 1, "mutation drift")
    write("MUTATIONS.json", json.loads(runs[0]))
    (ROOT / REPORT).write_text(render())
    for i, mode in enumerate(MODES):
        receipts.append(record(mutation, mode, runs[i]))
    checks = [run_one(verify, mode, ["--before-manifest"]) for mode in MODES]
    need(len(set(checks)) == 1, "pre-manifest verification drift")
    reference = checks[0]
    for mode, output in zip(MODES, checks, strict=True):
        receipts.append(record(verify, mode, output))
    write("R4_PARITY.json", receipts)
    (ROOT / "SHA256SUMS.txt").write_text(manifest_text())
    for mode in MODES:
        need(run_one(verify, mode) == reference, "verification drift")
    p = subprocess.run(
        ["sha256sum", "-c", "SHA256SUMS.txt"], cwd=ROOT, capture_output=True
    )
    need(p.returncode == 0 and not p.stderr, "sha256sum failed")
    print(reference.decode().strip())
    print("SHA256SUMS.txt RC=0", len(p.stdout.splitlines()), "checks", flush=True)


if __name__ == "__main__":
    release()
