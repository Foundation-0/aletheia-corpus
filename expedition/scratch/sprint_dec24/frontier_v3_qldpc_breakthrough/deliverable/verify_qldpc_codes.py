"""Rebuild matrices and replay every certificate, using Python and C++17."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from fractions import Fraction

sys.path.insert(0, str(Path(__file__).resolve().parent))
from codes import ROOT, IBM, LIFTS, make, audit, mask, echelon
from distance import proof, check_word, logical_labels, run
from geometry import metrics, build_rotations
from circuits import compact_bound, flagged_bound, columns
from protection import plan, protected_columns
from prior_art import compare

NAMES = [*LIFTS, *IBM, "S6", "S9", "S10", "S11", "S12", "S18"]
CERT = ROOT / "certificates"


def compact(a):
    n = a["n"]
    rows = a["X"] + a["Z"]
    gates = [[] for _ in range(1 + max(map(max, a["times"])))]
    for j, (r, tt) in enumerate(zip(rows, a["times"])):
        for q, u in zip(r, tt):
            gates[u].append([n + j, q] if j < len(a["X"]) else [q, n + j])
    return dict(
        total_qubits=n + len(rows),
        ancillas_per_check=1,
        legs=[[]],
        probe_edges=[],
        frame=[0],
        cycles=[],
        gates=gates,
    )


def replay_faults(a, design, s, events):
    # Independently propagate Pauli bits forward, including readout faults.
    n = a["n"]
    g, h = a[s], a["Z" if s == "X" else "X"]
    goff = n if s == "X" else n + len(h)
    hoff = n + len(g) if s == "X" else n
    errors = set()
    consumed = 0
    for e in events:
        if e[0] == "data" and e[2] == -1:
            errors.add(e[1])
            consumed += 1
    for t, layer in enumerate(design["gates"]):
        for u, v in layer:
            if s == "Z":
                u, v = v, u
            if u in errors:
                errors.symmetric_difference_update([v])
        for e in events:
            if e[0] == "ancilla":
                hit = sorted(a["times"][goff - n + e[1]])[e[2] - 1] == t
                q = goff + e[1]
            elif e[0] == "data":
                hit = t == e[2]
                q = e[1]
            else:
                continue
            if hit:
                assert any(q in gate for gate in layer)
                errors.symmetric_difference_update([q])
                consumed += 1
    for e in events:
        if e[0] == "read":
            errors.symmetric_difference_update([hoff + e[1]])
            consumed += 1
    assert consumed == len(events)
    assert not any(hoff <= q < hoff + len(h) for q in errors)
    word = sorted(q for q in errors if q < n)
    check_word(word, h, g, n)
    return word


def no_symmetry(a, s, exe):
    h = a["Z" if s == "X" else "X"]
    g = a[s]
    n = a["n"]
    labels = logical_labels(h, g, n)
    detect = [
        mask(j for j, v in enumerate(labels) if v >> k & 1) for k in range(a["k"])
    ]
    assert len(echelon(list(map(mask, h)) + detect)) == n - len(echelon(map(mask, g)))
    assert all(not (mask(r) & v).bit_count() % 2 for v in detect for r in g)
    # Reverse every data index and use every individual root.
    result = run(
        exe,
        [[n - 1 - q for q in reversed(r)] for r in reversed(h)],
        labels[::-1],
        [(i, i + 1) for i in range(n)],
        a["target"] - 1,
    )
    assert not result["support"]
    return result


def surface_hooks(a, s):
    d = a["target"]
    base = 0 if s == "X" else len(a["X"])
    for j, row in enumerate(a[s]):
        r = [q for u, q in sorted(zip(a["times"][base + j], row))]
        for i in range(len(r) + 1):
            piece = r[:i] if i * 2 < len(r) else r[i:]
            assert len({q % d if s == "X" else q // d for q in piece}) <= 1
    return dict(lower=d, upper=d, reason="disjoint transverse logical lines")


def verify(name, exe, rebuild):
    a = make(name)
    stats = audit(a)
    n, k, d = a["n"], a["k"], a["target"]
    assert stats["w"] == (8 if name == "Q20" else 4 if name.startswith("S") else 6)
    rot = CERT / (name + ".rotation.json")
    if rebuild:
        rot.write_text(json.dumps(build_rotations(a), separators=(",", ":")) + "\n")
    stats.update(metrics(a, json.loads(rot.read_text())))
    stats.update(
        n=n, k=k, d=d, rate=str(Fraction(k, n)), score=str(Fraction(k * d * d, n))
    )
    bare = compact(a)
    stats["compact_qubits"] = bare["total_qubits"]
    evidence = {"matrix_and_schedule": a, "data": {}, "compact": {}}
    if name in LIFTS:
        design = plan(a, "flag" if name == "P14" else "split")
        evidence["protected"] = design
        stats.update(
            protected_qubits=design["total_qubits"], protected_depth=design["depth"]
        )
        assert design["depth"] <= stats["w"] + 2
        assert design["depth"] == len(design["gates"])
    for s in "XZ":
        data = proof(exe, a, s)
        if name in LIFTS:
            data["second_exclusion"] = no_symmetry(a, s, exe)
        evidence["data"][s] = data
        # Compare analytic compact fault columns to propagation through the
        # explicitly generated gates, including the initial storage step.
        x, m = columns(a, s, 1)
        y, m2 = protected_columns(a, s, 1, bare)
        assert m == m2 and sorted(x) == sorted(y)
        assert all(v for v, lab, mul in x)
        if "orbits" in a:
            b = compact_bound(a, s, exe, 8)
            if "one_round_faults" in b:
                b["residual"] = replay_faults(a, bare, s, b["one_round_faults"])
                assert b["upper"] == len(b["one_round_faults"])
        else:
            b = surface_hooks(a, s)
        evidence["compact"][s] = b
        if name in LIFTS:
            z, _ = protected_columns(a, s, 1, design)
            assert all(v for v, lab, mul in z)
            if name == "P14":
                result = flagged_bound(dict(a, times=design["order"]), s, exe)
                assert result["lower"] == d
                design["weighted_" + s] = result
            else:
                assert all(t <= j for j, _, _, t in design["local_exhaustion"])
            stats["protected_distance"] = d
    intervals = [
        min(v[key] for v in evidence["compact"].values()) for key in ("lower", "upper")
    ]
    assert 1 < intervals[0] <= intervals[1] <= d
    stats["compact_distance"] = intervals
    evidence["metrics"] = stats
    (CERT / (name + ".json")).write_text(
        json.dumps(evidence, separators=(",", ":")) + "\n"
    )
    print(
        name,
        n,
        k,
        d,
        "compact",
        intervals,
        "protected",
        stats.get("protected_distance", "-"),
        flush=True,
    )
    return stats


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--rebuild-rotations", action="store_true", help="optional, needs NetworkX"
    )
    args = parser.parse_args()
    CERT.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "exact"
        subprocess.run(
            ["g++", "-std=c++17", "-O3", str(ROOT / "exact.cpp"), "-o", str(exe)],
            check=True,
        )
        # A weight-two dependence, then a zero-label stabilizer, then a
        # planted logical on a column with no incident checks.
        assert run(exe, [[0, 1]], [1, 0], [(0, 1), (1, 2)], 2)["support"] == [0, 1]
        assert not run(exe, [[0, 1]], [1, 1], [(0, 1), (1, 2)], 2)["support"]
        assert run(exe, [[0]], [0, 1], [(0, 1), (1, 2)], 1)["support"] == [1]
        metrics_table = {
            name: verify(name, exe, args.rebuild_rotations) for name in NAMES
        }
    (ROOT / "verification.json").write_text(
        json.dumps(dict(codes=metrics_table, comparison=compare()), indent=2) + "\n"
    )


if __name__ == "__main__":
    main()
