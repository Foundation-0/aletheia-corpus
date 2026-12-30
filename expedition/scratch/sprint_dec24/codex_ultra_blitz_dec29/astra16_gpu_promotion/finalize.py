"""Materialize the tables only after raw receipts independently validate."""

import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import ROOT, digest, filehash, read, write
from replay import check_sources, reduce_all


def finalize():
    os.chdir(ROOT)
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    stage = read("STAGE1_VERDICT.json")
    verdict, outputs = reduce_all(stage, check_sources())
    for name, raw in outputs.items():
        Path(name).write_bytes(raw)
    stage.update(decisions=verdict, products={k: filehash(k) for k in outputs})
    write("STAGE1_VERDICT.json", stage, True)
    print("Verified reductions", digest(verdict))


if __name__ == "__main__":
    finalize()
