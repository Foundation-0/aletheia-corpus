"""Rebuild three scored slices only after validating the selection binding."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from study import *
from textdata import source, Tokenizer


def grams(x, n):
    return {x[i : i + n] for i in range(len(x) - n + 1)}


def audit():
    seal = verify_freeze()
    tok = Tokenizer.from_file(str(root / "tokenizer.json"))

    def keys(x):
        return grams(tuple(x), 8), grams(tok.decode(x, skip_special_tokens=False), 64)

    pool = [keys(x) for x in train().tolist()]
    groups = {k: pins[k] for k in ("fit", "mixed", "hyper", "selection")}
    groups["all"] = list(range(128))
    output = {}
    test = {}
    for name, row in zip(("eval_in", "eval_ood", "arc"), pins["samples"], strict=True):
        text, h = source(row["part"])
        check(h == row["file_sha256"], "data hash")
        x = tok.encode(text, add_special_tokens=False).ids
        ids = x[row["offset"] : row["offset"] + 2048]
        check(
            digest(np.asarray(ids, dtype=np.int64).tobytes()) == row["ids_sha256"],
            "sample",
        )
        test[name] = torch.tensor(ids).view(8, 256)

        def count(g):
            return {
                k: [sum(len(pool[i][j] & g[j]) for i in ix) for j in [0, 1]]
                for k, ix in groups.items()
            }

        full = count((grams(tuple(x), 8), grams(text, 64)))
        sample = count(keys(ids))
        check(full["all"] == sample["all"] == [0, 0], "overlap")
        output[name] = dict(sample=sample, full=full, ids_sha256=row["ids_sha256"])
    file = WORK / "heldout.safetensors"
    save_file(test, file)
    save(RES / "overlap.json", dict(freeze=seal, sha256=sha(file), splits=output))


if __name__ == "__main__":
    audit()
