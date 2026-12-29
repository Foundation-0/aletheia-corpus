"""Run the exact bridge checks and reproduce two failures on the pinned clones.

The Tortoise probe uses the packages in Tortoise/requirements.txt.
"""
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
import math
from pathlib import Path
import random
import sys
import warnings

import pandas as pd


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def check_qldpc(clones, hook_source):
    reducer = load("gf2", clones / "Topology/topology_lab/gf2.py")
    hook = load("hook_oracle", hook_source)
    order_x, order_y = 6, 6
    order = order_x * order_y
    group_table = [
        [
            ((left // order_y + right // order_y) % order_x) * order_y
            + (left % order_y + right % order_y) % order_y
            for right in range(order)
        ]
        for left in range(order)
    ]
    code = hook.Code(hook.two_block(group_table, (18, 1, 2), (3, 6, 12)))
    rows = {kind: [row for (key, _), row in code.rows.items() if key == kind] for kind in "XZ"}
    ranks = {kind: reducer.rank(checks) for kind, checks in rows.items()}
    assert (code.n, ranks, code.n - sum(ranks.values())) == (72, {"X": 30, "Z": 30}, 12)
    assert all(reducer.parity(x & z) == 0 for x in rows["X"] for z in rows["Z"])
    assert len(reducer.nullspace(rows["X"], code.n)) == 42
    print("Topology/QldpcHook: n=72 rankX=30 rankZ=30 k=12 nullityX=42 orthogonality=pass.")


def check_rotation(clones):
    lab = load("rotation_lab", clones / "Rotation/rotation/lab.py")
    cosine, sine, denominator = 3, 4, 5
    x, y, z = original = (2, 3, 7)
    rotated = (
        Fraction(cosine*x - sine*y, denominator),
        Fraction(sine*x + cosine*y, denominator),
        Fraction(z),
    )
    assert sum(value**2 for value in rotated) == sum(value**2 for value in original) == 62
    approx = lab.rotate_about_z(original, math.atan2(sine, cosine))
    assert all(math.isclose(a, float(b), abs_tol=1e-12) for a, b in zip(approx, rotated))
    assert 80**2 * 101 > 703**2
    print("Rotation/Bayt: rotated =", rotated, "norm squared=62; ROT-011 sign checked by squaring.")
    try:
        lab.expansion_rate_squared(1, 0, 1e-200, 0)
    except ZeroDivisionError:
        print("Rotation finite-scale bug: expected 1 with exactly zero numerator, observed ZeroDivisionError.")
    else:
        raise AssertionError("Expected the pinned failure.")


def check_tortoise(clones):
    sys.path.insert(0, str(clones / "Tortoise"))
    from tortoise import TortoiseExperiment

    rng = random.Random(52)
    table = pd.DataFrame({"t": range(160), "x": [0.0] * 160, "y": [rng.randrange(2) for _ in range(160)]})
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", pd.errors.PerformanceWarning)
        for features in (["x"], ["y"]):
            scores = TortoiseExperiment("y", features, "t", horizons=(1, 3)).run(table)
            brier = scores["logistic"]["brier"]
            assert (brier < 0.02) == (features == ["y"])
            print("Tortoise features", features, "logistic Brier", brier)


if __name__ == "__main__":
    portal = Path(__file__).resolve().parents[1]
    clones = portal / "clones"
    hook_source = portal.parent / "play2_open_frontier/opus56_qldpc_hook/deliverable/search/hook_oracle.py"
    check_qldpc(clones, hook_source)
    check_rotation(clones)
    check_tortoise(clones)
