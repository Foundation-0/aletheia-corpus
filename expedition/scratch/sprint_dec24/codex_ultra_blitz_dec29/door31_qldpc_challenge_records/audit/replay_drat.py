"""Replay the actual retained proofs at every rung and compare CNF digests."""

from pathlib import Path
import hashlib
import json
import subprocess

base = Path(__file__).resolve().parent.parent
for cert in sorted((base / "pr_staging/certs").glob("*.json")):
    slug = cert.stem
    a = json.loads(cert.read_text())
    for side in "XZ":
        steps = a["sides"][side]["ladder"]
        if [p["W"] for p in steps] != list(range(1, a["d"])):
            raise ValueError("rungs")
        for step in steps:
            file = (
                base
                / "receipts"
                / slug
                / "proof"
                / f"{slug.removesuffix('-b')}-{side}-W{step['W']}"
            )
            cnf = file.with_suffix(".cnf")
            proof = file.with_suffix(".trim.drat")
            digest = hashlib.sha256(cnf.read_bytes()).hexdigest()
            if (
                digest != step["cnf_sha256"]
                or step["status"] != "UNSAT"
                or step["proof"] != "verified"
            ):
                raise ValueError("CNF provenance")
            print(file.name, digest, flush=True)
            replay = subprocess.run(
                [base / ".bin/drat-trim", cnf, proof],
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                check=True,
            )
            print(replay.stdout.decode())
            if b"s VERIFIED" not in replay.stdout:
                raise ValueError("proof not verified")
