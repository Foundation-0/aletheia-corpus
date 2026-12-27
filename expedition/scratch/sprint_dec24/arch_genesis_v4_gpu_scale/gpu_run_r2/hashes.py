"""Recompute shared data-stream digests once per seed and possible stopping step."""

import hashlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cdqi_1m_protocol import rows, canonical, SEEDS, require
from validate_cdqi_1m import TRAIN_HASH


def streams(seed):
    h = hashlib.sha256()
    result = {}
    for i in range(1, 8193):
        h.update(canonical(rows(seed, 128, "train", i - 1)).encode())
        if i % 64 == 0:
            result[str(i)] = h.hexdigest()
    require(result["1536"] == TRAIN_HASH[seed], "R1 stream mismatch")
    return result


if __name__ == "__main__":
    print(canonical({str(s): streams(s) for s in SEEDS}))
