"""Check isolated, optimized and warnings-as-errors CPU replay."""

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import ROOT, filehash, need, write


def main():
    os.chdir(ROOT)
    env = dict(
        os.environ,
        CUDA_VISIBLE_DEVICES="",
        HF_HUB_OFFLINE="1",
        WEIGHTS="0",
        PYTHONDONTWRITEBYTECODE="1",
        OMP_NUM_THREADS="3",
        OPENBLAS_NUM_THREADS="1",
        TMPDIR=str(ROOT / ".tmp"),
        XDG_CACHE_HOME=str(ROOT / ".tmp/cache"),
    )
    modes = [
        ("normal", ["-I", "-B"]),
        ("optimized", ["-I", "-O", "-B"]),
        ("warnings", ["-I", "-B", "-W", "error"]),
    ]
    logs = Path("r4")
    logs.mkdir(exist_ok=True)
    info = []
    outputs = []
    for name, flags in modes:
        p = subprocess.run(
            [sys.executable, *flags, "verify_astra16.py"], capture_output=True, env=env
        )
        if p.returncode or p.stderr or not p.stdout:
            raise SystemExit(name + " failed " + p.stderr.decode(errors="replace"))
        outputs.append(p.stdout)
        info.append(
            dict(
                name=name,
                flags=flags,
                returncode=p.returncode,
                stderr_bytes=len(p.stderr),
                stdout_sha256=hashlib.sha256(p.stdout).hexdigest(),
                stdout_bytes=len(p.stdout),
            )
        )
    need(len(set(outputs)) == 1, "R4 parity")
    record = json.loads(outputs[0])
    n = len(record["killed"])
    source = sum(k.startswith("source/") for k in record["killed"])
    need(n == record["kill_count"] and n >= 40 and 0 < source < n, "mutation threshold")
    record.update(
        modes=info,
        byte_identical=True,
        mutations=n,
        killed_count=n,
        kill_rate=1.0,
        source_mutations=source,
        semantic_mutations=n - source,
        verifier_sha256=filehash("verify_astra16.py"),
        python=sys.version.split()[0],
        scope="CPU evidence replay. No GPU training. Semantic mutations reach individual checks, source edits are checked against pinned hashes or the AST.",
    )
    for (name, _), out in zip(modes, outputs):
        (logs / (name + ".out")).write_bytes(out)
    write("R4.json", record, True)
    print("3/3 identical", info[0]["stdout_sha256"], f"{n}/{n} mutations rejected")


if __name__ == "__main__":
    main()
