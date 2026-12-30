"""Literal tiny finite-set oracle for independent verifier regression tests."""

import random

import verify_door57_qldpc_exact as candidate


def spaces(n):
    """All binary subspaces, by explicit closure under adding one vector."""
    current = {frozenset([0])}
    while current:
        yield from current
        current = {
            space.union(v ^ t for v in space)
            for space in current
            for t in range(1, 1 << n)
            if t not in space
        }


def dual(n, space):
    return frozenset(
        x for x in range(1 << n) if all((x & y).bit_count() % 2 == 0 for y in space)
    )


def check_pair(n, x, z, orth_x, orth_z):
    def indices(word):
        return [q for q in range(n) if (word >> q) % 2]

    doc = {
        "code_type": "CSS",
        "n": n,
        "k": n - (len(x) * len(z)).bit_length() + 1,
        "checks": {
            "X": [indices(a) for a in x if a],
            "Z": [indices(a) for a in z if a],
        },
        "distance": {},
    }
    for side, logicals in (("X", orth_z - x), ("Z", orth_x - z)):
        minimum = min(logicals, key=int.bit_count)
        doc["distance"][side] = {
            "value": minimum.bit_count(),
            "witness": indices(minimum),
        }
    doc["distance"]["d"] = min(value["value"] for value in doc["distance"].values())
    candidate.verify(doc)
    for side, checks, stabilizers in (("X", z, x), ("Z", x, z)):
        try:
            candidate.prove(
                n,
                sorted(checks),
                candidate.echelon(stabilizers),
                doc["distance"][side]["value"] + 1,
            )
        except candidate.Shorter:
            pass
        else:
            raise RuntimeError((doc, side))


def test_small_css():
    for n in range(3, 6):
        pool = {s: dual(n, s) for s in spaces(n) if len(s) > 1}
        count = 0
        for x, orth_x in pool.items():
            for z, orth_z in pool.items():
                if x < orth_z:
                    check_pair(n, x, z, orth_x, orth_z)
                    count += 1
        print(
            f"n={n} checked {count} ordered pairs of nonzero CSS spaces and both inflated bounds"
        )

    rng = random.Random(57)
    for n in range(6, 13):
        for _ in range(50):
            x = frozenset([0])
            for _ in range(rng.randrange(1, n - 1)):
                t = rng.randrange(1, 1 << n)
                x = x.union(t ^ v for v in x)
            orth_x = dual(n, x)
            z = frozenset([0])
            for _ in range(rng.randrange(1, len(orth_x).bit_length() - 1)):
                t = rng.choice(sorted(orth_x - z))
                z = z.union(t ^ v for v in z)
            check_pair(n, x, z, orth_x, dual(n, z))
    print("350 further generated CSS pairs matched exhaustive distances")


if __name__ == "__main__":
    test_small_css()
