import io
from functools import lru_cache

import numpy as np
from PIL import Image, ImageFile

ImageFile.LOAD_TRUNCATED_IMAGES = True
Image.MAX_IMAGE_PIXELS = None


@lru_cache(1)
def index():
    with np.load("data/index.npz") as z:
        return {k: z[k] for k in z}


@lru_cache(12)
def shard(number):
    return open("data/%04d.bin" % number, "rb")


def rgb(row):
    row = int(row)
    end = index()["end"]
    start = int(end[row - 1]) if row % 1000 else 0
    f = shard(row // 1000)
    f.seek(start)
    with Image.open(io.BytesIO(f.read(int(end[row]) - start))) as im:
        return np.asarray(im.convert("RGB"))


def balanced(part, perclass, seed=0):
    ix = index()
    ids = ix[part]
    order = np.random.default_rng(seed).permutation(ids)
    labels = ix["y"][order]
    return np.sort(np.concatenate([order[labels == c][:perclass] for c in range(1000)]))
