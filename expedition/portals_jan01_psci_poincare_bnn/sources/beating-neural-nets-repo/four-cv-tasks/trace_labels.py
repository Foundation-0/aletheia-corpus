"""Trace episode images to the original Omniglot evaluation alphabet/character.
Provide small outcome receipts for offline recomputation with NumPy alone.
"""

import hashlib
from collections import defaultdict
from pathlib import Path
from zipfile import ZipFile
import cv2
import numpy as np

import datasets as ds


def omniglot():
    rev = defaultdict(list)
    with ZipFile(ds.file("omni_eval.zip")) as z:
        for p in z.namelist():
            if p.startswith("images_evaluation/") and p.endswith(".png"):
                x = cv2.imdecode(np.frombuffer(z.read(p), "u1"), 1)
                rev[hashlib.sha256(x).digest()].append(p)
    relation = {}
    with ZipFile(ds.file("episodes.zip")) as z:
        for i in range(1, 21):
            rows = z.read(f"run{i:02d}/class_labels.txt").decode().splitlines()
            relation.update(r.split() for r in rows)
    names = {}
    for k in ["train", "test"]:
        r = np.load(ds.HERE / f"predictions/omni/{k}-source.npz")

        def original(h):
            (n,) = rev[h.tobytes()]
            return n

        names.update(zip(r["ids"], map(original, r["sha256"])))
    p = np.load("predictions/omni/pred.npz")
    rows = []
    groups = []
    for s, q in zip(p["support"].reshape(20, 20), p["ids"].reshape(20, 20)):
        (abc,) = {names[t].split("/")[1] for t in [*s, *q]}
        cats = [Path(names[t]).parent for t in s]
        assert len(set(cats)) == 20
        for t in q:
            j = cats.index(Path(names[t]).parent)
            assert s[j] == relation[t]
            rows.append(j)
            groups.append(abc)
    back = np.load("predictions/omni/background-source.npz")["ids"]
    assert not {p.split("/")[1] for p in back} & set(groups)
    return dict(
        omni_trial_class=rows,
        omni_alphabet=groups,
        omni_file=list(names),
        omni_origin=list(names.values()),
        omni_id=p["ids"],
    )


def rooms():
    ids = np.load("predictions/nyu/test-source.npz")["ids"]
    p = ds.DATA / "probe-bts_test"
    assert ds.sha(p) == ds.PINS["nyu_check"]["sha256"]
    sep = {}
    for row in p.read_text().splitlines():
        f = Path(row.split()[0])
        i = int(f.stem.split("_")[-1])
        assert i not in sep
        sep[i] = str(f.parent)
    groups = [sep[int(key.split("_")[-1])] for key in ids]
    return dict(nyu_id=ids, nyu_types=groups)


if __name__ == "__main__":
    y, ids = ds.load("fashion", "test", True)
    with open("predictions/labels.npz", "xb") as f:
        np.savez_compressed(f, **omniglot(), **rooms(), fashion_y=y, fashion_id=ids)
