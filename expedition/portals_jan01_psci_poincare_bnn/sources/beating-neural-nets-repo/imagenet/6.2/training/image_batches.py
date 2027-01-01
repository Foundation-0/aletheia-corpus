"""Parallel Pillow decoding with bounded queues. Rows are just data addresses."""
import multiprocessing as mp
from concurrent.futures import ProcessPoolExecutor
from collections import deque

import numpy as np
from dataio import index, rgb
from choice.pixels import resize


def decode(row):
    bucket, pic = resize(rgb(row))
    return bucket, int(row), pic


def _decode_group(rows):
    return [decode(r) for r in rows]


def batches(rows, batch, workers, decoder=_decode_group, stack=np.stack):
    rows = np.asarray(rows)
    bins = [[] for _ in range(5)]
    with ProcessPoolExecutor(workers, mp_context=mp.get_context('fork')) as pool:
        chunks = iter(rows[i:i + 8] for i in range(0, len(rows), 8))
        todo = deque(pool.submit(decoder, x) for _, x in zip(range(3 * workers), chunks))
        while todo:
            group = todo.popleft().result()
            x = next(chunks, None)
            if x is not None:
                todo.append(pool.submit(decoder, x))
            for b, row, pic in group:
                buf = bins[b]
                buf.append((row, pic))
                if len(buf) == batch:
                    yield b, np.array([v[0] for v in buf]), stack([v[1] for v in buf])
                    buf.clear()
        for b, buf in enumerate(bins):
            if buf:
                yield b, np.array([v[0] for v in buf]), stack([v[1] for v in buf])
