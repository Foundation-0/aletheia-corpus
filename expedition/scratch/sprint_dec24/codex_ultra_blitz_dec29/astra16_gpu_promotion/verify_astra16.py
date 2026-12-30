"""Read-only CPU verifier for the sealed laws, raw receipts and derived files."""

import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import ROOT, digest, encode, filehash, need, read
from mutations import boundaries, tests
from operator_checks import checks
from replay import SEAL, check_sources, reduce_all


def main():
    os.chdir(ROOT)
    os.environ.update(
        CUDA_VISIBLE_DEVICES="",
        HF_HUB_OFFLINE="1",
        WEIGHTS="0",
        TMPDIR=str(ROOT / ".tmp"),
        XDG_CACHE_HOME=str(ROOT / ".tmp/cache"),
        OMP_NUM_THREADS="3",
        OPENBLAS_NUM_THREADS="1",
    )
    pre = check_sources()
    stage = read("STAGE1_VERDICT.json")
    decision, outputs = reduce_all(stage, pre)
    for name, data in outputs.items():
        need(Path(name).read_bytes() == data, "changed artifact " + name)
    need(
        stage["decisions"] == decision
        and stage["products"] == {p: filehash(p) for p in outputs},
        "stage decisions",
    )
    boundaries()
    need(checks() == 24, "operator replay")
    killed = tests(pre, stage)
    report = dict(
        study="ASTRA-16-GPU",
        prereg=SEAL,
        exact=pre["E2"]["exact"],
        stage=filehash("STAGE1_VERDICT.json"),
        decisions=digest(decision),
        products=stage["products"],
        kill_count=len(killed),
        killed=killed,
    )
    # When a release manifest is present, verify it as well. Manifest contents
    # are excluded from stdout so first build and later checks are identical.
    if Path("SHA256SUMS").exists():
        pins = {
            name: h
            for h, name in (
                line.split() for line in Path("SHA256SUMS").read_text().splitlines()
            )
        }
        for name, h in pins.items():
            need(filehash(name) == h, name)
        need(
            {
                "R4.json",
                "ASTRA16_GPU_PROMOTION_REPORT.md",
                "STAGE1_VERDICT.json",
                *outputs,
                *pre["files"],
            }
            <= set(pins),
            "manifest coverage",
        )
    print(encode(report).decode())


if __name__ == "__main__":
    main()
