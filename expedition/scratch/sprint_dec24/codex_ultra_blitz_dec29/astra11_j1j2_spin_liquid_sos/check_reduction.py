"""Independent sum rules for the reconstructed operators before any witness is used."""

from pathlib import Path
import sys
from collections import defaultdict

sys.path.insert(0, str(Path(__file__).resolve().parent))
import angular as a


def test():
    data = a.prepare()
    a.check_basis(data)
    R, H, T, P, D, V, basis, index = data
    q = a.Q
    n = 1 << 18
    moments = [0] * 5
    strength = defaultdict(int)
    worst = 0
    previous = None

    def finish(i):
        nonlocal worst
        for j, ((outer, central), h0, h1, (u, v)) in enumerate(zip(basis[i], A, B, Y)):
            d = a.dim(i)
            moments[0] += d * h0.get(j, 0)
            moments[1] += d * h1.get(j, 0)
            moments[2] += d * sum(x * x for x in h0.values())
            moments[3] += d * sum(x * h1.get(k, 0) for k, x in h0.items())
            moments[4] += d * sum(x * x for x in h1.values())
            # Phi_g(I) = 9 I + 2g (sum of the two outer-ring Hamiltonians).
            worst = max(
                worst, abs(u - 18 * q * q), abs(v - 4 * q * D.get((outer, outer), 0))
            )

    for i, l, k, rows in a.matrices(data):
        if i != previous:
            if previous is not None:
                finish(previous)
            previous = i
            A = [defaultdict(int) for _ in rows]
            B = [defaultdict(int) for _ in rows]
            Y = [[0, 0] for _ in rows]
        slope = (0, 2, -2, -1, 1)[(k - 1) % 4 + 1] if k else 0
        if k <= 4:
            for x, y, r in zip(A, B, rows):
                for j, w in r.items():
                    x[j] += w
                    y[j] += slope * w
        else:
            for y, r in zip(Y, rows):
                z = sum(w * w for w in r.values())
                y[0] += z
                y[1] += slope * z
                strength[k, i[3] * l[3]] += a.dim(i) * z
    finish(previous)
    expected = [0, 0, 30 * 3 * n * q * q // 16, 0, 24 * 3 * n * q * q // 16]
    for j, (x, y) in enumerate(zip(moments, expected)):
        a.need(
            abs(x - y) * (1 << 55) < n * (q if j < 2 else q * q), "Pauli trace moment"
        )
    for k in range(5, 9):
        for parity in (-1, 1):
            target = (1 if k < 7 else 2) * 3 * n * q * q // 2
            a.need(
                abs(strength[k, parity] - target) * (1 << 55) < n * q * q,
                "channel norm",
            )
    a.need((worst << 55) < q * q, "crossing sum rule")
    print(
        "PASS 5 normalized trace moments, 8 channel norm sums, 32420 crossing diagonals at constant and linear order"
    )
    print("All discrepancies below 2^-55 at the indicated normalization")


if __name__ == "__main__":
    test()
