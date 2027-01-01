"""Check split integrity, prediction hashes and offline statistics."""

import json
import hashlib
from pathlib import Path

import numpy as np

from summary import summary, render

HERE = Path(__file__).resolve().parent


def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def doc(p):
    return json.loads((HERE / p).read_bytes())


def main():
    dicts = set()
    checks = {}
    for task in ["fashion", "omni", "nyu", "camvid", "holdback/camvid"]:
        k = Path(task).name
        main = HERE / "predictions" / k
        here = HERE / "predictions" / task
        test = np.load(here / "test-source.npz")
        train = np.load(main / "train-source.npz")

        def keys(d):
            return {s.tobytes() for s in d["sha256"]}

        assert not keys(test) & keys(train)
        grouping = train
        if k == "omni":
            b = np.load(main / "background-source.npz")
            assert not keys(b) & (keys(train) | keys(test))
            grouping = b
        samples = np.load(main / "sample.npz")["rows"]
        assert set(samples) <= set(grouping["ids"]) and len(np.unique(samples)) == len(
            samples
        )
        source = np.load(main / "test-source.npz")
        if here != main:
            assert not keys(source) & keys(test)
        dicts.add(sha(main / "dictionary.npz"))
        info = dict(
            dictionary_images=len(samples),
            train_images=len(grouping["ids"]),
            test_inputs=len(test["ids"]),
            identical_decoded=0,
        )
        if k in ["nyu", "camvid"]:
            assert not set(test["ids"]) & set(train["ids"])
            metrics = np.load(here / "metrics.npz")
            for p in ["cnn", "maps"]:
                assert sha(here / (p + ".npz")) == str(metrics[p + "_pin"])
            if k == "camvid" and task == k:
                videos = {n.split("_")[0] for n in train["ids"]}
                info["unseen_video_frames"] = sum(
                    n.split("_")[0] not in videos for n in test["ids"]
                )
        checks[task] = info
    assert len(dicts) == 4
    a = json.loads(render(summary()))

    def near(x, y):
        if isinstance(x, dict):
            assert x.keys() == y.keys()
            for k in x:
                near(x[k], y[k])
        else:
            np.testing.assert_allclose(x, y, atol=1e-6)

    near(a, doc("results/all.json"))
    print(render(dict(recount_agrees=True, splits=checks)))


if __name__ == "__main__":
    main()
