"""Regenerate summaries and receipts from the sealed observations, with no model or GPU access."""

import sys, subprocess, hashlib, json
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cpu67 import offline

offline()
from verify_astra67 import (
    MODES,
    REPORT,
    DRAFT,
    manifest_text,
    need,
    ROOT,
    write,
    study,
    compare,
    hardware,
)
from tables67 import emit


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


def all_modes(script, args=()):
    with ThreadPoolExecutor(max_workers=3) as pool:
        return list(pool.map(lambda mode: run_one(script, mode, args), MODES))


def record(file, mode, stdout):
    return dict(
        file=file,
        mode=mode,
        exit=0,
        stderr_bytes=0,
        stdout_sha256=hashlib.sha256(stdout).hexdigest(),
    )


def release():
    from report67 import render, external

    emit(study())
    emit(compare())
    emit(hardware())
    mutation = "mutate_astra67.py"
    verify = "verify_astra67.py"
    receipts = []
    runs = all_modes(mutation)
    need(len(set(runs)) == 1, "mutation drift")
    write("MUTATIONS.json", json.loads(runs[0]))
    (ROOT / REPORT).write_text(render())
    (ROOT / DRAFT).write_text(external())
    for i, mode in enumerate(MODES):
        receipts.append(record(mutation, mode, runs[i]))
    checks = all_modes(verify, ["--before-manifest"])
    need(len(set(checks)) == 1, "pre-manifest verification drift")
    reference = checks[0]
    for mode, output in zip(MODES, checks, strict=True):
        receipts.append(record(verify, mode, output))
    write("R4_PARITY.json", receipts)
    (ROOT / "SHA256SUMS.txt").write_text(manifest_text())
    need(all(output == reference for output in all_modes(verify)), "verification drift")
    p = subprocess.run(
        ["sha256sum", "-c", "SHA256SUMS.txt"], cwd=ROOT, capture_output=True
    )
    need(p.returncode == 0 and not p.stderr, "sha256sum failed")
    print(reference.decode().strip())
    print("SHA256SUMS.txt RC=0", len(p.stdout.splitlines()), "checks", flush=True)


if __name__ == "__main__":
    release()
