"""Call the author's original dictionary learner on target training RGB only."""

import numpy as np
from concurrent.futures import ThreadPoolExecutor

import datasets as ds
from shared import K, log, save, record
import model
import vocab
import reader


def learn():
    pics, ids = ds.load(K, "background" if K == "omni" else "train")
    log("training inputs", pics.shape)
    n = min(32768, len(pics) // 64 * 64)
    indices = np.random.default_rng(0).choice(len(pics), n, replace=False)

    class Sample:
        def __getitem__(self, i):
            # Undo the original loader's stride through its 196608-row disk cache.
            batch = indices[i // (196608 // n)]
            return np.stack(
                list(helpers.map(lambda j: reader.resize(pics[j], 384), batch))
            )

    k = model.Kernels()
    out = {}
    with ThreadPoolExecutor(6) as helpers:
        for i, (shape, color, weight, sp) in enumerate(
            ((60, 16, 0.65, 0.25), (68, 8, 0.95, 0.28))
        ):
            raw = vocab.gather(Sample(), k, count=n, mode=model.PARAMS[i][0])
            params = vocab.fit(
                raw, shape, color, color=weight, spatial=sp, k=512, it=48
            )
            for key, x in params.items():
                a = x.contiguous().cpu().numpy()
                assert np.isfinite(a).all()
                out[f"{i}_{key}"] = a
            del raw
    save("dictionary.npz", **out)
    save("sample.npz", rows=ids[indices])
    record("learn", ["dictionary.npz", "sample.npz"], train_count=len(ids), sampled=n)


if __name__ == "__main__":
    learn()
