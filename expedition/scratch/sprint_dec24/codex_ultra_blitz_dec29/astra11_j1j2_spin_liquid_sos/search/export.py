"""Numerical Cholesky, rounded once. No numerical data in the proof files."""

import sys, json, hashlib
from pathlib import Path
from multiprocessing import get_context

sys.path.insert(0, ".")
import angular as z
import exact_core as core


def process(arg):
    key, n = arg
    raw = Path("certificate/" + key + ".bin").read_bytes()
    import subprocess

    vals = memoryview(raw).cast("q")
    tr = sum(x * x for x in vals)
    p = min(vals[(i + 1) * (i + 2) // 2 - 1] for i in range(n))
    h = hashlib.sha256(
        subprocess.check_output(["work/factor", str(n), "0"], input=raw)
    ).hexdigest()
    return key, dict(
        n=n, sha256=hashlib.sha256(raw).hexdigest(), trace=tr, min=p, gram=h
    )


def write(name):
    import numpy as np

    bs = z.prepare()[-2]
    a = np.fromfile("work/" + name, "<f8")
    todo = []
    for i, rows in bs.items():
        n = len(rows)
        key = core.label(name, i)
        u = n * (n + 1) // 2
        mat = np.empty((n, n))
        r, c = np.tril_indices(n)
        mat[r, c] = mat[c, r] = a[:u]
        a = a[u:]
        v = np.linalg.cholesky(mat[::-1, ::-1])[::-1, ::-1]
        raw = np.rint(v[c, r] * (1 << core.LP)).astype("<i8")
        raw.tofile("certificate/" + key + ".bin")
        todo.append((key, n))
    if len(a):
        raise ValueError("trailing elements")
    with get_context("fork").Pool(2) as pool:
        obj = dict(pool.map(process, todo, chunksize=1))
    Path("work/" + name + ".json").write_text(
        json.dumps(obj, sort_keys=True, indent=2) + "\n"
    )
    print(
        name,
        len(obj),
        "max trace",
        max(row["trace"] for row in obj.values()) / (1 << (2 * core.LP)),
    )


if __name__ == "__main__":
    write(sys.argv[1])
