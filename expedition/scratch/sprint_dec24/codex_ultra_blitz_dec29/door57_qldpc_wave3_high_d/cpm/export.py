"""Expand a shift table emitted by lift.c and check CSS commutation."""

import json
import sys
from pathlib import Path


def expand(line):
    header, *rows = line.strip().split(" / ")
    slug, *values = header.split()
    p, n, k, d, w, r = map(int, values)
    if "_" in slug:
        slug, factors = slug.split("_", 1)
        A, B, C = map(int, factors.split("x"))
        if A * B * C != p:
            raise ValueError("inconsistent group")
        group = " x ".join(f"Z_{m}" for m in [A, B, C] if m > 1)
        description = (
            f"Encode group elements by least-significant coordinate first with radices "
            f"{A},{B},{C}. Use + for coordinatewise addition in {group}. "
        )
        shift = "(j+a)"

        def plus(i, j):
            return (i + j) % A + A * (
                ((i // A + j // A) % B) + B * ((i // A // B + j // A // B) % C)
            )
    else:
        group = f"Z_{p}"
        description = ""
        shift = f"((j+a) mod {p})"

        def plus(i, j):
            return (i + j) % p

    result = {"n": n, "k": k, "d": d, "w": w}
    if len(rows) != 2 * r:
        raise ValueError("incomplete base")
    checks = {"X": [], "Z": []}
    for i, row in enumerate(rows):
        terms = [tuple(map(int, token.split(":"))) for token in row.split()]
        for j in range(p):
            qubits = [c * p + plus(j, a) for c, a in terms]
            if len(set(qubits)) != len(qubits) or not all(0 <= q < n for q in qubits):
                raise ValueError("invalid support")
            checks["XZ"[i >= r]].append(sorted(qubits))
    result["checks"] = checks
    if any(len(set(x).intersection(z)) % 2 for x in checks["X"] for z in checks["Z"]):
        raise ValueError("orthogonality failure")
    result["construction"] = (
        f"Pair-partition CPM over {group}. {description}Pairing pattern inferred from codes/{slug}.json, "
        f"new shift solution. First {r} block rows are X and the rest Z. A term c:a in a block "
        f"row contributes qubit {p}c+{shift} to check j for 0 <= j < {p}. Rows "
        + " / ".join(rows)
        + "."
    )
    return result


if __name__ == "__main__":
    for line in sys.stdin:
        out = expand(line)
        key = "{n}-{k}-{d}".format(**out)
        path = Path("cpm", key + ".json")
        encoded = json.dumps(out, indent=1) + "\n"
        if path.exists():
            if path.read_text() != encoded:
                raise ValueError(f"replay disagrees with {path}")
        else:
            path.write_text(encoded)
        print(path)
