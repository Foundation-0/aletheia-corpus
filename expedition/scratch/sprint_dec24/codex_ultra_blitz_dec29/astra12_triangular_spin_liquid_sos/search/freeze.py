"""Convert proposals to exactly balanced integer permutation orbits."""

import sys

sys.path.insert(0, ".")
from pathlib import Path
from fractions import Fraction as F
import json
import geometry as C
import triangular as T
from assembly import assemble


def freeze(g, deg, src):
    it = iter(F(s) for s in Path(src).read_text().split())
    rows = []
    for k, groups in C.terms(16, deg):
        target = {C.NN: 3 * T.DEN // 2, C.NNN: 3 * T.DEN * g // 32}.get(k, 0)
        y = [
            round(next(it) * T.DEN * (F(3, 2) if len(k) == 1 else 1) / len(orb))
            for orb in groups
        ]
        j = min(range(len(y)), key=lambda i: len(groups[i]))
        delta = target - sum(x * len(orb) for x, orb in zip(y, groups))
        T.need(delta % len(groups[j]) == 0, "integer correction")
        y[j] += delta // len(groups[j])
        rows.extend([[x, list(sum(orb[0], ()))] for x, orb in zip(y, groups) if x])
    T.need(next(it, None) is None, "coefficient count")
    E = T.unpack_terms(rows)
    print("balance", len(rows), len(E), T.conservation(E, g), flush=True)
    return rows


def estimate(g, rows):
    import numpy as np
    import scipy.linalg as sl

    E = T.unpack_terms(rows)
    lo = 0
    for i, vs in enumerate(T.spaces()):
        n = len(vs)
        M = np.zeros((n, n), order="F")
        raw = np.frombuffer(assemble(vs, E, g, 0), dtype="<i8")
        for j in range(n):
            M[j, : j + 1] = raw[j * (j + 1) // 2 : (j + 1) * (j + 2) // 2]
        w = 1 / np.sqrt(np.array(list(map(len, vs))))
        M *= w[:, None]
        M *= w[None, :]
        bottom = (
            sl.eigvalsh(M, subset_by_index=(0, 2), overwrite_a=True, check_finite=False)
            / T.DEN
        )
        print(i, bottom, flush=True)
        lo = min(lo, bottom[0])
    return int(np.floor(lo * 10**9)) - 110


if __name__ == "__main__":
    for s in sys.argv[1:]:
        g, d = map(int, s.split(","))
        src = f"work/bestritz{d}_{g / 16}" if d >= 40 else f"work/fast16_{d}_{g / 16}"
        weights = freeze(g, d, src)
        b = estimate(g, weights)
        print("candidate", g, b, flush=True)
        Path(f"work/frozen{g}_{d}.json").write_text(
            json.dumps(dict(g16=g, b=b, terms=weights), separators=(",", ":")) + "\n"
        )
