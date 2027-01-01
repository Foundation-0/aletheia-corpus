"""Extract target-trained features. No label access."""

import hashlib
from concurrent.futures import ThreadPoolExecutor
import sys

import numpy as np
import torch
from torch.nn import functional as F
import hog
import datasets as ds
from shared import K, OUT, log, save, record
import model
import reader

D = 163840
SCALE = 5.5 * D**0.5


def encode(stage):
    dense = K in ("camvid", "nyu")
    test = stage.startswith("test")
    pics, ids = ds.load(K, "test" if test else stage)
    log(stage, pics.shape)
    if stage == "testFlip":
        pics = pics[:, :, ::-1]
    keys = [hashlib.sha256(x.tobytes()).digest() for x in pics]
    draws = np.random.default_rng(0).random((len(pics), 4))
    if not test and K == "omni" and stage != "background":
        draws = np.tile(draws[:20], (20, 1))
    count = len(pics)
    handles = {}
    sizes = {}
    k = model.Kernels()
    books = model.vocabulary(np.load(OUT / "dictionary.npz"))

    def write(what, v, byte=False):
        if what not in handles:
            path = OUT / f"{stage}-{what}.dat"
            handles[what] = path.open("xb")
            sizes[what] = dict(rows=0, width=v.shape[1], byte=byte)
        v = (v * SCALE).round().clamp(-31, 31).char() if byte else v.half()
        v.cpu().numpy().tofile(handles[what])
        sizes[what]["rows"] += len(v)

    with ThreadPoolExecutor(6) as pool:

        def pair(i):
            return reader.resize(pics[i], 384), reader.variant(pics[i], 384, draws[i])

        bs = 4 if test else 32
        for i in range(0, count, bs):
            hi = min(i + bs, count)
            if test:
                views = torch.stack([model.device_views(k, x) for x in pics[i:hi]])
            else:
                p = list(pool.map(pair, range(i, hi)))
                views = torch.as_tensor(np.asarray(p), device="cuda")
            x = views.flatten(0, 1)
            z = model.features(k, x, books).view(hi - i, views.shape[1], -1)
            b = hog.mirrored(x).view(hi - i, views.shape[1], -1)

            def total(v, is_fv):
                if test:
                    return model.summarize(v)
                a = v[:, 0]
                if is_fv:
                    a = (a * SCALE).round().clamp(-31, 31) / SCALE
                return F.normalize(a + 0.85 * v[:, 1])

            write("whole", total(z, True), not test)
            write("hog", total(b, False))
            if dense:
                x = views[:, 0].contiguous()
                orient = (
                    torch.cat(
                        [
                            model.combine(
                                k, x, [(p, args, pow, intra)], mode=m, flip=False
                            )
                            for p, (m, args, pow, intra) in zip(books, model.PARAMS)
                        ],
                        1,
                    )
                    * 2**-0.5
                )
                write("one", z[:, 0], True)
                write("oriented", orient, True)
            if i % 2048 == 0:
                log("whole", i, count)
        if dense:
            for i, rgb in enumerate(pics):
                patches = np.stack(
                    list(pool.map(lambda a: reader.resize(a, 384), ds.windows(rgb)))
                )
                x = torch.as_tensor(patches, device="cuda")
                f = torch.cat(
                    [model.features(k, v.contiguous(), books) for v in x.split(32)]
                )
                write("local", f, True)
                f = (f * SCALE).round().clamp(-31, 31) / SCALE
                write("pooled", F.normalize(f.mean(0, keepdim=True)))
                b = torch.cat([hog.mirrored(v) for v in x.split(32)])
                write("local_hog", b)
                if i % 25 == 0:
                    log("local", i, count)
    for name, h in handles.items():
        n = count * (np.prod(ds.GRID) if name.startswith("local") else 1)
        entry = sizes[name]
        assert n == entry["rows"] and h.tell() == n * entry["width"] * (
            1 if entry["byte"] else 2
        )
        h.close()
    data = stage + "-source.npz"
    save(data, ids=ids, sha256=np.array(keys, "V32"))
    record(stage, [data, "dictionary.npz"], layout=sizes)
    log("complete", stage)


if __name__ == "__main__":
    for part in sys.argv[2:]:
        encode(part)
