"""Collect a reproducible, fit-only patch-learning sample."""
import os
import time
from pathlib import Path

import numpy as np
from dataio import index
from image_batches import batches

def main():
    import importlib.metadata as md
    for package in ['torch','triton','numpy','pillow','scipy','scikit-learn','numba','opencv-python','faiss-gpu']:
        try:
            print(package, md.version(package))
        except md.PackageNotFoundError:
            pass
    ix = index()
    rows = np.sort(np.random.default_rng(0).choice(ix['fit'], 16384, replace=False))
    dest = Path('patch_sample')
    dest.mkdir(exist_ok=True)
    t = time.monotonic()
    n = 0
    for j, (b, ids, pics) in enumerate(batches(rows, 64, 28)):
        np.save(dest / f'{j:04d}.npy', pics)
        n += len(ids)
        if j % 64 == 0:
            print(n, round(time.monotonic() - t, 2))
    assert n == len(rows)
    print('sample complete', n, time.monotonic() - t)

if __name__ == '__main__':
    main()
