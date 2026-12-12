"""Run the full verifier with SHA-256 pinned prime enumerator transcripts.

Usage: python3 -I -B replay_fields.py /path/to/review-worktree /path/to/cache
An empty cache generates every transcript from the C++ producer. Only the
producer's stdout is cached. All consumers and other searches run afresh.
"""
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys
from unittest.mock import patch


def main(repo, cache):
    ref = "062b7b1651b99c23750cc604243d19ff3424c28a"
    if subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip() != ref:
        raise ValueError("unexpected checkout")
    subprocess.run(["git", "-C", repo, "diff", "--exit-code", ref, "--", "results/six-speed-spectrum",
                    "results/five-speed-spectrum/sieve.cpp", "results/tight-six-speeds/modular.cpp"], check=True)
    driver = repo / "results/six-speed-spectrum/verify.py"
    required = [str(p) for p, count in json.loads(driver.with_name("primes.json").read_text())]
    hashes = {path: digest for digest, path in
              (row.split() for row in Path(__file__).with_name("supports.sha256").read_text().splitlines())}
    if list(hashes) != required:
        raise ValueError("incorrect transcript manifest")
    cache.mkdir(parents=True, exist_ok=True)
    run = subprocess.check_output
    visited = []

    def output(cmd, **kwargs):
        if cmd[0].name != "list":
            return run(cmd, **kwargs)
        p = kwargs["input"]
        if cmd[1:] != ["--list-sixths"] or p not in hashes:
            raise ValueError("unexpected command")
        visited.append(p)
        path = cache / p
        if not path.exists():
            path.write_text(run(cmd, **kwargs))
        data = path.read_bytes()
        if sha256(data).hexdigest() != hashes[p]:
            raise ValueError(f"transcript mismatch at {p}")
        return data.decode("ascii")

    with patch.object(subprocess, "check_output", output):
        runpy.run_path(str(driver), run_name="__main__")
    if visited != required:
        raise ValueError("incomplete prime replay")


if __name__ == "__main__":
    argv = sys.argv[1:] or ["/tmp/frontier4-speeds", "/tmp/sixspeeds-data"]
    main(*(Path(arg).resolve() for arg in argv))
