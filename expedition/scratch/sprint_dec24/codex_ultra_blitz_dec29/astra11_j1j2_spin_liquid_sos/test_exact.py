"""Small direct-integer cross-checks of the optimized verifier arithmetic."""

import sys
from pathlib import Path
import ast
from array import array
from hashlib import sha256

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root))
import exact_core as x
from angular import need

state = 78


def value(d):
    global state
    state = (state * 6364136223846793005 + 1442695040888963407) % 2**128
    return (state >> 13) % (2 * d + 1) - d


def gram(n):
    u = [
        [0 if j < i else i + 1 if j == i else value(1 << 33) for j in range(n)]
        for i in range(n)
    ]
    raw = array("q", (u[i][j] for j in range(n) for i in range(j + 1))).tobytes()
    a = [[sum(y * z for y, z in zip(v, w)) for v in u] for w in u]
    t, p, h, d2, b = x.gram(raw, n)
    need(
        t == sum(r[i] for i, r in enumerate(a))
        and p == 1
        and d2 == sum(r[i] ** 2 for i, r in enumerate(a)),
        "direct trace",
    )
    z = b"".join(
        (x.SIGN + v).to_bytes(14, "little") for i, r in enumerate(a) for v in r[: i + 1]
    )
    need(
        h == sha256(z).hexdigest()
        and b == [x.pack([v >> (2 * x.LP - x.SCALE) for v in r]) for r in a],
        "direct Gram",
    )


def action(n, m):
    T = [[value(1 << 45) if value(2) else 0 for _ in range(m)] for _ in range(n)]
    W = [[value(1 << 43) for _ in range(m)] for _ in range(m)]
    rows = [{j: v for j, v in enumerate(r) if v} for r in T]
    # Use general nonsymmetric matrices, computing precisely the implemented order.
    B = [[sum(u * v for u, v in zip(t, w)) >> x.PREC for w in zip(*W)] for t in T]
    D = [[sum(u * v for u, v in zip(t, b)) for b in B] for t in T]
    need(x.tensor(rows, list(map(x.pack, W))) == list(map(x.pack, D)), "direct tensor")
    R = [[value(x.SIGN - 1) for _ in range(m)] for _ in range(n)]
    R[0][0] = -x.SIGN
    need(
        x.transpose(list(map(x.pack, R)), m) == list(map(x.pack, zip(*R))),
        "rectangular transpose",
    )
    for k in (1, 30, 46, 111):
        need(
            [x.down(m, k)(x.pack(r)) for r in R]
            == [x.pack([u >> k for u in r]) for r in R],
            "packed floor",
        )


for fn in ("angular.py", "exact_core.py", "verify_j1j2_exact.py", "verify_handoff.py"):
    for a in ast.walk(ast.parse((root / fn).read_bytes())):
        need(not isinstance(a, ast.Assert), "bare assert")
        if isinstance(a, ast.Constant):
            need(
                type(a.value).__name__ not in ("float", "complex"), "noninteger literal"
            )
for n in range(1, 40):
    gram(n)
for n in (1, 2, 3, 5, 9, 15, 16, 17, 31, 33, 65):
    for m in (1, 3, 4, 7, 8, 17, 19, 32, 63):
        action(n, m)
print(
    "PASS 39 direct Gram comparisons, 99 tensor and transpose comparisons, 396 signed floor tests"
)
