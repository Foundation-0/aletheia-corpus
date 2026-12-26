#!/usr/bin/env python3
"""Exact-Q S-01 test. All fitted parameters and reported losses are rational."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random

DIM = 4
DENSE = (Q(2), Q(1, 2), Q(6), Q(9))
EXPERT = (Q(3), Q(1), Q(7), Q(10))
AXES = tuple(tuple(Q(i == j) for j in range(DIM)) for i in range(DIM))


def check(condition, label):
    if not condition:
        raise RuntimeError(label)


def dot(left, right):
    return sum((x * y for x, y in zip(left, right, strict=True)), Q(0))


def w4(row):
    """Symmetric signed 4-bit [-7,7], per-row exact scale, ties to even."""
    step = max(map(abs, row)) / 7
    return tuple(round(x / step) * step for x in row) if step else row


def samples(split, task):
    """Route tag is independent of the other three continuously varied features."""
    seeds = {"profile": 17, "train": 23, "test": 53}
    rng = Random(seeds[split] + 100 * task)
    active = (0, 1) if task == 0 else (2, 3)
    for i in range(24):
        tag = active[i % 2]
        latent = rng.choice((-4, -3, -2, 2, 3, 4))
        nuisance = tuple(Q(rng.randrange(-5, 6), 8) for _ in range(DIM))
        yield tuple(Q(latent) if j == tag else nuisance[j] * (j in active) for j in range(DIM)), tag


def router(x, tag, proxy):
    # Four one-hot tag scores and a weak residual feature. W4 rounds the latter away.
    inp = AXES[tag] + x
    rows = [tuple(4 * v for v in axis) + tuple(v / 16 for v in axis) for axis in AXES]
    scores = [dot(w4(row) if proxy else row, inp) for row in rows]
    return max(range(DIM), key=scores.__getitem__)


def features(x, tag, proxy=False):
    rows = [tuple(coef * v for v in axis) for coef, axis in zip(DENSE, AXES, strict=True)]
    dense = tuple(dot(w4(row) if proxy else row, x) for row in rows)
    route = router(x, tag, proxy)
    return dense + tuple(x[i] * EXPERT[i] if i == route else Q(0) for i in range(DIM))


def target(x, tag):
    return sum(features(x, tag), Q(0))


def top(scores, count):
    return tuple(sorted(sorted(range(len(scores)), key=lambda i: (-scores[i], i))[:count]))


def support(proxy):
    energy = []
    for task in (0, 1):
        rows = [features(x, tag, proxy) for x, tag in samples("profile", task)]
        energy.append(tuple(sum(v * v for v in col) / len(rows) for col in zip(*rows)))
    # Matched structural budget: two dense channels and two expert paths.
    # Normalize each coordinate by total energy to compare specificity across scales.
    scores = tuple((a - b) / (a + b) for a, b in zip(*energy, strict=True))
    return top(scores[:4], 2) + tuple(4 + i for i in top(scores[4:], 2))


def fit(mask, train):
    """Exact normal equations on harvested features. Zero columns keep coefficient zero."""
    rows = [(features(x, tag), target(x, tag)) for x, tag in train]
    active = [i for i in mask if any(feat[i] for feat, _ in rows)]
    cols = [tuple(feat[i] for feat, _ in rows) for i in active]
    y = tuple(y for _, y in rows)
    system = [[dot(col, other) for other in cols] + [dot(col, y)] for col in cols]
    for i in range(len(cols)):
        pivot = next(j for j in range(i, len(cols)) if system[j][i])
        system[i], system[pivot] = system[pivot], system[i]
        row = [v / system[i][i] for v in system[i]]
        system[i] = row
        for j in range(len(cols)):
            if j != i:
                system[j] = [a - system[j][i] * b for a, b in zip(system[j], row, strict=True)]
    return {i: row[-1] for i, row in zip(active, system, strict=True)}


def loss(weights, dataset):
    errors = []
    for x, tag in dataset:
        f = features(x, tag)
        errors.append((sum(w * f[i] for i, w in weights.items()) - target(x, tag)) ** 2)
    return sum(errors, Q(0)) / len(errors)


def matvec(matrix, x):
    return tuple(dot(row, x) for row in matrix)


def transpose(matrix):
    return tuple(zip(*matrix))


def gauge_test():
    # Teacher has rational SVD with distinct singular values. The active data
    # subspace is span(e0,e1). Insert A and A^-1 between encoder and decoder.
    s = (Q(7), Q(3), Q(12), Q(9))
    transforms = (
        ("permutation", tuple(AXES[i] for i in (2, 3, 0, 1)),
         tuple(AXES[i] for i in (2, 3, 0, 1))),
        ("rotation", ((Q(3, 5), 0, Q(4, 5), 0), (0, 1, 0, 0),
                      (Q(-4, 5), 0, Q(3, 5), 0), (0, 0, 0, 1)), None),
        ("scale", tuple(tuple(v * (Q(1, 8) if i == 0 else 8) for v in x)
                        for i, x in enumerate(AXES)),
         tuple(tuple(v * (8 if i == 0 else Q(1, 8)) for v in x)
               for i, x in enumerate(AXES))),
    )
    for name, a, inverse in transforms:
        inverse = transpose(a) if inverse is None else inverse

        def decode(z):
            return tuple(v * si for v, si in zip(matvec(inverse, z), s, strict=True))

        operator = transpose(tuple(decode(matvec(a, x)) for x in AXES))
        check(operator == tuple(tuple(si*v for v in axis) for si, axis in zip(s, AXES)),
              "invariance on basis")
        # Recover right singular vectors of the realized operator through its
        # Gram matrix. This fixture has exact rational simple eigenpairs.
        # Apply the task projector before taking the SVD. The largest global
        # singular directions are deliberately off-task.
        columns = tuple(col if i < 2 else (Q(0),)*DIM
                        for i, col in enumerate(transpose(operator)))
        gram = tuple(tuple(dot(u, v) for v in columns) for u in columns)
        singular_sq = tuple(gram[i][i] for i in range(DIM))
        order = tuple(sorted(range(DIM), key=singular_sq.__getitem__, reverse=True))
        for i in order:
            check(matvec(gram, AXES[i]) == tuple(singular_sq[i]*v for v in AXES[i]), "SVD eigenpair")
        canonical = order[:2]
        raw = top(tuple(sum(dot(row, x)**2 for x in AXES[:2]) for row in a), 2)
        # Raw weights are transplanted by anonymous slot into a fixed student.
        # Even the profile-selected slots can be wrong in that student gauge.
        fixed_slot = tuple(sum(s[i]**2 for i in range(2) if i not in mask)
                           for mask in (raw, canonical))
        # In the teacher gauge, masking paired factors still fails under mixing.
        projected = []
        for x in AXES[:2]:
            z = matvec(a, x)
            trunc = tuple(v if i in raw else Q(0) for i, v in enumerate(z))
            projected.append(sum((u-v)**2 for u, v in zip(decode(trunc), matvec(operator, x))))
        check(fixed_slot[1] == 0, "canonical exact")
        if name == "permutation":
            check(fixed_slot[0] > 0 and sum(projected) == 0, "anonymous expert/unit labels")
        if name == "rotation":
            check(sum(projected) > 0, "paired masking in mixed basis")
        if name == "scale":
            check(raw == canonical and a[0][0] != 1, "scale freedom")
            raw_magnitude = top(tuple(dot(row, row) for row in a), 2)
            check(0 not in raw_magnitude, "scale-dependent magnitude mask")
            print(f"scale magnitude selects {raw_magnitude}; task SVD selects {canonical}")
        print(f"gauge {name}: raw_slots={raw} fixed_student_SSE={fixed_slot[0]} "
              f"paired_teacher_SSE={sum(projected)} canonical_SSE={fixed_slot[1]}")

    # In an actual MoE the expert permutation must also permute router logits.
    p = (2, 3, 0, 1)
    weights = (Q(3), Q(1), Q(7), Q(10))
    for i in range(DIM):
        check(weights[p[p[i]]] == weights[i] and weights[p[i]] != weights[i],
              "joint router/expert permutation versus expert-only scramble")

    # W4 need not preserve routes when the teacher margin is small.
    weight = (Q(1), Q(1, 32))
    x = (Q(0), Q(1))
    check(dot(weight, x) > 0 == dot(w4(weight), x), "W4 margin counterexample")
    x = (Q(1), Q(1))
    check(dot((Q(1), Q(-1)), x) == 0 and dot((Q(1), Q(-1)), AXES[0][:2]) == 1,
          "equal on the task span and distinct off-span")
    print("W4 small-margin route: exact positive score becomes an exact tie")


def main():
    selected = support(True)
    oracle = support(False)
    check(selected == oracle == (0, 1, 4, 5), "W4 coordinate support")
    train = tuple(samples("train", 0))
    held = tuple(samples("test", 0))
    background = tuple(samples("test", 1))
    conditions = {
        "W4 functional": selected,
        "magnitude matched": top(DENSE, 2) + tuple(4+i for i in top(EXPERT, 2)),
        "scrambled slice": (0, 2, 5, 7),
        "whole weight": tuple(range(8)),
    }
    print(f"W4/oracle support={selected}; Jaccard=1 Recall=1; profile/train/test=24 each")
    functional = None
    for name, mask in conditions.items():
        weights = fit(mask, train)
        mse = loss(weights, held)
        if name == "W4 functional":
            functional = mse
        print(f"{name}: k={len(mask)} target_MSE={mse} background_MSE={loss(weights, background)}")
    check(functional is not None, "functional fit missing")
    all_random = [loss(fit(mask, train), held) for mask in combinations(range(8), 4)]
    matched = [loss(fit(d + e, train), held)
               for d in combinations(range(4), 2) for e in combinations(range(4, 8), 2)]
    for name, values in (("whole-weight random", all_random), ("stratified random", matched)):
        mean = sum(values, Q(0)) / len(values)
        check(mean > functional and min(values) == functional, f"{name} exact comparison")
        delta = 1 - functional / mean
        check(delta >= Q(1, 5), f"{name} 20% held-out MSE gate")
        print(f"{name}: n={len(values)} k=4 better={sum(v < functional for v in values)} "
              f"ties={values.count(functional)} worse={sum(v > functional for v in values)}")
    for name in ("scrambled slice", "magnitude matched"):
        check(loss(fit(conditions[name], train), held) > functional, name)
    gauge_test()
    print("PASS exact-Q fixture; real-model NLL and specificity gates are outside this test")


if __name__ == "__main__":
    main()
