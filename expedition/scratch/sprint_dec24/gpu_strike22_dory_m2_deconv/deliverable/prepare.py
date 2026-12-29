"""Reconstruct only training and validation rows from pinned offsets."""

import sys, os, json, hashlib
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from data import hub, check, save, wiki, digest
from tokenizers import Tokenizer
import pyarrow.parquet as pq
import numpy as np

p = json.loads((here / "pins.json").read_text())
work = Path(os.environ["WORK"])
root = (
    hub
    / "models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots"
    / p["revision"]
)


def verify(f, h):
    with f.open("rb") as fp:
        check(hashlib.file_digest(fp, "sha256").hexdigest() == h, f.name)


for k, v in p["teacher"].items():
    verify(root / k, v)
for k in ["A", "v1"]:
    verify(Path(os.environ["BASE" if k == "A" else "V1"]) / "model.safetensors", p[k])
tok = Tokenizer.from_file(str(root / "tokenizer.json"))
encode = lambda s: tok.encode(s, add_special_tokens=False).ids
raw, h = wiki("train")
check(h == p["wiki_sha256"], "training file")
train = encode(raw)
rows = []
for r in p["windows"]:
    if r["kind"] == "wiki":
        ids = train
    else:
        path = Path(os.environ["CODE_DATA"]) / r["file"]
        verify(path, r["file_sha256"])
        ids = encode(
            pq.read_table(path, columns=["messages"])["messages"][r["row"]].as_py()[
                r["message"]
            ]["content"]
        )
    x = np.array(ids[r["offset"] : r["offset"] + 256], dtype=np.int64)
    check(digest(x.tobytes()) == r["sha256"], "row")
    rows.append(x)
x = np.stack(rows)
check(digest(x.tobytes()) == p["sha256"], "corpus")
idx = p["mixed"] + p["hyper"] + p["selection"]
check(len(set(idx)) == len(idx) == 104, "disjoint")
np.save(work / "train.npy", x)
save(
    here / "results/inputs.json",
    dict(
        corpus_sha256=p["sha256"],
        verified_teacher=True,
        controls_verified=True,
        distinct=len(idx),
    ),
)
print("verified", x.shape)
