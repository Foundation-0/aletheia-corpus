"""Exact adversarial checks for board seq 8, using the pinned astra snapshot.

CPU only, standard library, no randomness, no floats, no assert statements.
Run with python3 -I -B flash_arch_seq8_adversarial.py.
"""
from collections import Counter
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SNAPSHOT = ROOT / "seq8_astra_snapshot_a2f09fc.py"
SPEC = spec_from_file_location("astra_seq8_snapshot", SNAPSHOT)
astra = module_from_spec(SPEC)
SPEC.loader.exec_module(astra)

checks = 0


def require(test, name):
    global checks
    checks += 1
    if not test:
        raise ArithmeticError(name)


def utility(row):
    return row[0] - row[1]


def tagged_binding_damage():
    baseline = astra.trial()
    require(baseline == (336, 0, 168, 336), "pinned baseline")
    rows = {}
    for mapping in product(astra.IDS, repeat=3):
        rows[mapping] = astra.trial(tag_perm=mapping)
    require(len(rows) == 27, "all tag mappings")
    distribution = Counter(rows.values())
    expected = {
        (168, 168, 168, 336): 8,
        (224, 112, 168, 336): 12,
        (280, 56, 168, 336): 6,
        (336, 0, 168, 336): 1,
    }
    require(distribution == Counter(expected), "damage distribution")
    single = {m: r for m, r in rows.items()
              if sum(a != b for a, b in zip(m, astra.IDS)) == 1}
    require(len(single) == 6, "six single-binding damages")
    require(all(r == (280, 56, 168, 336) for r in single.values()),
            "single damage silent wrong count")
    require(all(r[3] == baseline[3] for r in rows.values()), "matched resolver cost")
    print("baseline", baseline, "utility", utility(baseline))
    print("damage_distribution result:count", sorted(distribution.items()))
    for mapping, result in sorted(single.items()):
        print("single_tag_damage", mapping, result, "utility", utility(result))
    print("unique wrong tags bypass resolver: 56 silent wrong per damaged binding")


def walk(i, word):
    swaps = {"A": (1, 0, 2), "B": (0, 2, 1)}
    for token in word:
        i = swaps[token][i]
    return i


def paired_world_scan():
    # Same observed tag and query in both worlds. In world A the tag is intact
    # and the query misleads. In world B the tag is damaged and the query is right.
    # No scanner receiving only these observations can identify the world.
    words = astra.WORDS
    policies = (0, 1, 2, None)
    aggregate = {p: [0, 0, 0] for p in policies}
    for word in words:
        truths = (walk(0, word), walk(1, word))
        require(truths[0] != truths[1], "injective path separates worlds")
        for policy in policies:
            out = None if policy is None else walk(policy, word)
            pair_utility = 0
            for truth in truths:
                if out is None:
                    aggregate[policy][2] += 1
                elif out == truth:
                    aggregate[policy][0] += 1
                    pair_utility += 1
                else:
                    aggregate[policy][1] += 1
                    pair_utility -= 1
            require(pair_utility <= 0, "no positive paired-world utility")
    require(all(sum(row) == 2*len(words) for row in aggregate.values()),
            "all paired traces counted")
    require(max(row[0]-row[1] for row in aggregate.values()) == 0,
            "best matched scanner only ties zero")
    print("paired_world_policy correct wrong abstain utility")
    for policy, row in aggregate.items():
        print(policy, *row, row[0]-row[1])
    print("identifiability counterexample: no information-matched scanner strictly dominates")


def unique_max(values):
    top = max(values)
    return values.index(top) if values.count(top) == 1 else None


def affine_and_distance_scan():
    # For basis keys, weighted squared distance differs from
    # 2*w_i*q_i-w_i only by a term common to every candidate.
    q_values = (-1, F(-1, 2), 0, F(1, 2), 1, 2)
    precisions = (astra.WHITE, astra.EYE, astra.WHITE[::-1],
                  (3, 3, 3), (F(1, 3), F(5, 7), 11))
    tested = 0
    for q, weight in product(product(q_values, repeat=3), precisions):
        distance = []
        affine = []
        contrast = []
        for i in range(3):
            delta = tuple(q[j] - int(j == i) for j in range(3))
            distance.append(sum(weight[j]*delta[j]*delta[j] for j in range(3)))
            affine.append(2*weight[i]*q[i]-weight[i])
        raw = tuple((2*q[i]-1)*weight[i] for i in range(3))
        contrast = tuple(v-raw[-1] for v in raw)
        nearest = unique_max(tuple(-d for d in distance))
        require(nearest == unique_max(affine) == unique_max(contrast),
                "affine and exact distance equivalence")
        tested += 1
    require(tested == 1080, "affine scan count")
    print("affine_rank2_equals_weighted_nearest", tested, "of", tested)
    print("kill decision: L adds no operator on e0,e1,e2")


def composition_convention():
    require(walk(0, "AB") == 2 and walk(0, "BA") == 1,
            "left-to-right state convention")
    ab = tuple(walk(i, "AB") for i in astra.IDS)
    ba = tuple(walk(i, "BA") for i in astra.IDS)
    require(ab == (2, 0, 1) and ba == (1, 2, 0), "left-to-right mappings")
    print("left_to_right AB", ab, "BA", ba, "walk0", walk(0, "AB"), walk(0, "BA"))


if __name__ == "__main__":
    tagged_binding_damage()
    paired_world_scan()
    affine_and_distance_scan()
    composition_convention()
    print("PASS", checks, "exact adversarial checks")
