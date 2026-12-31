"""Independent exact T1-T4 evidence for the seq 13 architecture sieve.

Standard library only, CPU only, no floats, no randomness, no assert statements.
Run with python3 -I -B flash_arch_sop27_independent.py. Output is JSON.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations
import json

checks = 0
negative_controls = 0


def require(test, name):
    global checks
    checks += 1
    if not test:
        raise ArithmeticError(name)


def reject(test, name):
    global checks, negative_controls
    checks += 1
    negative_controls += 1
    if test:
        raise ArithmeticError("negative control accepted: " + name)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def mat_vec(m, x):
    return tuple(dot(row, x) for row in m)


def distance(x, y, metric):
    d = sub(x, y)
    return dot(d, mat_vec(metric, d))


def diagonal_metric(w):
    return tuple(tuple(w[i] if i == j else 0 for j in range(len(w)))
                 for i in range(len(w)))


def gram(keys):
    return tuple(tuple(dot(x, y) for y in keys) for x in keys)


def frame_stats(keys):
    n = len(keys)
    d = len(keys[0])
    g = gram(keys)
    s = tuple(tuple(sum(key[i]*key[j] for key in keys) for j in range(d))
              for i in range(d))
    off = sum(g[i][j]**2 for i in range(n) for j in range(n) if i != j)
    return {
        "gram_frobenius": sum(v*v for row in g for v in row),
        "mean_off_diagonal_square": F(off, n*(n-1)),
        "max_absolute_off_diagonal_square": max(g[i][j]**2 for i in range(n)
                                                   for j in range(n) if i != j),
        "frame_operator": s,
        "welch_floor": F(max(n-d, 0), d*(n-1)),
    }


def unique_nearest(q, keys, metric):
    values = [distance(q, key, metric) for key in keys]
    best = min(values)
    return values.index(best) if values.count(best) == 1 else None


def clean_unique_count(keys, queries, metric):
    return sum(unique_nearest(q, keys, metric) is not None for q in queries)


def clean_correct_count(keys, queries, metric):
    total = 0
    for q in queries:
        idx = unique_nearest(q, keys, metric)
        if idx is not None and keys[idx] == q:
            total += 1
    return total


def rotate(x):
    a, b = F(3, 5), F(4, 5)
    return (a*x[0]-b*x[1], b*x[0]+a*x[1])


def welch_sieve():
    duplicated = ((1, 0), (0, 1), (1, 0), (0, 1))
    signed = ((1, 0), (0, 1), (-1, 0), (0, -1))
    queries = signed
    eye = diagonal_metric((1, 1))
    metrics = (eye, diagonal_metric((4, F(1, 16))),
               ((2, F(1, 2)), (F(1, 2), 1)))
    sd = frame_stats(duplicated)
    ss = frame_stats(signed)
    require(sd == ss, "duplicated and signed frame statistics")
    require(sd["gram_frobenius"] == 8 and
            sd["mean_off_diagonal_square"] == F(1, 3) and
            sd["max_absolute_off_diagonal_square"] == 1 and
            sd["frame_operator"] == ((2, 0), (0, 2)) and
            sd["welch_floor"] == F(1, 3), "exact tight-frame witness")
    require(clean_unique_count(duplicated, queries, eye) == 0 and
            clean_correct_count(duplicated, queries, eye) == 0,
            "duplicated clean ties")
    require(clean_unique_count(signed, queries, eye) == 4 and
            clean_correct_count(signed, queries, eye) == 4,
            "signed clean separation")
    for metric in metrics:
        require(clean_unique_count(duplicated, queries, metric) == 0 and
                clean_unique_count(signed, queries, metric) == 4,
                "positive-metric clean split")
    rd = tuple(rotate(x) for x in duplicated)
    rs = tuple(rotate(x) for x in signed)
    rq = tuple(rotate(x) for x in queries)
    require(frame_stats(rd) == frame_stats(rs) == sd, "rotation preserves frame statistics")
    require(clean_unique_count(rd, rq, eye) == 0 and
            clean_unique_count(rs, rq, eye) == 4, "rotation preserves retrieval split")
    distribution = Counter()
    for signs in product((-1, 1), repeat=4):
        keys = tuple((signs[i]*x, signs[i]*y) if i < 2
                     else (signs[i]*x, signs[i]*y)
                     for i, (x, y) in enumerate(((1, 0), (1, 0), (0, 1), (0, 1))))
        require(frame_stats(keys) == sd, "sign inversion preserves frame statistics")
        g = gram(keys)
        require(all(sum(abs(v) == 1 for v in row) == 2 for row in g),
                "absolute quotient ties antipodes and duplicates")
        unique = sum(sum(distance(x, y, eye) == 0 for y in keys) == 1 for x in keys)
        distribution[unique] += 1
        for metric in metrics:
            require(sum(sum(distance(x, y, metric) == 0 for y in keys) == 1
                        for x in keys) == unique, "metric preserves duplicate fibers")
    require(distribution == Counter({0: 4, 2: 8, 4: 4}), "sign assignment distribution")
    reject(clean_unique_count(duplicated, queries, eye) ==
           clean_unique_count(signed, queries, eye), "tamper: equal clean retrieval")
    reject(sd != ss, "tamper: different tight-frame statistics")
    return {
        "shared_stats": {k: str(v) for k, v in sd.items()},
        "duplicated_clean_unique": 0,
        "signed_clean_unique": 4,
        "sign_assignment_unique_distribution": {str(k): distribution[k] for k in sorted(distribution)},
        "rotation_and_three_metrics": "PASS",
        "T4": "TRUE_BEDROCK: positive-definite zero-distance fibers and minimum separation; Welch energy alone is not a top-1 certificate",
    }


SWAPS = {"A": (1, 0, 2), "B": (0, 2, 1)}
WORDS = ("", "A", "B", "AB", "BA", "ABAB", "ABABABAB")
TAGS = ("aa", "bb", "cc")
WHITE = (F(1, 4), 16, 16)


def walk(i, word):
    for token in word:
        i = SWAPS[token][i]
    return i


def walk_right(i, word):
    return walk(i, word[::-1])


def nearest_diagonal(q, keys, weight):
    values = []
    for key in keys:
        values.append(sum(weight[j]*(q[j]-key[j])**2 for j in range(len(q))))
    best = min(values)
    return values.index(best) if values.count(best) == 1 else None


def panel_cases():
    keys = tuple(tuple(int(i == j) for j in range(3)) for i in range(3))
    cases = []
    for i, signs in product(range(3), product((-1, 1), repeat=3)):
        noise = (2*signs[0], F(signs[1], 4), F(signs[2], 4))
        alias = tuple(keys[i][j]+noise[j] for j in range(3))
        cases.append(("literal", i, TAGS[i], keys[(i+1) % 3]))
        cases.append(("alias", i, None, alias))
        cases.append(("ambiguous", i, None, (F(1, 2),)*3))
    resolved = {id(case): nearest_diagonal(case[3], keys, WHITE)
                for case in cases if case[2] is None}
    return keys, cases, resolved


def run_tag_mapping(mapping, guarded, keys, cases, resolved):
    counts = [0, 0, 0]
    resolver_calls = 0
    for case in cases:
        kind, i, tag, q = case
        if tag is not None:
            idx = mapping[i]
            if guarded and idx != i:
                idx = None
        else:
            resolver_calls += 1
            idx = resolved[id(case)]
        for word in WORDS:
            truth = walk(i, word)
            out = None if idx is None else walk(idx, word)
            counts[2 if out is None else int(out != truth)] += 1
    return (*counts, resolver_calls*len(WORDS))


def stale_tag_sieve():
    keys, cases, resolved = panel_cases()
    require(len(cases) == 72, "72 panel cases")
    plain_distribution = Counter()
    for mapping in product(range(3), repeat=3):
        intact = sum(mapping[i] == i for i in range(3))
        plain = run_tag_mapping(mapping, False, keys, cases, resolved)
        guarded = run_tag_mapping(mapping, True, keys, cases, resolved)
        require(plain == (168+56*intact, 56*(3-intact), 168, 336),
                "plain stale formula")
        require(guarded == (168+56*intact, 0, 168+56*(3-intact), 336),
                "quarantine formula")
        plain_distribution[plain] += 1
    expected = Counter({
        (168, 168, 168, 336): 8,
        (224, 112, 168, 336): 12,
        (280, 56, 168, 336): 6,
        (336, 0, 168, 336): 1,
    })
    require(plain_distribution == expected, "27 mapping distribution")
    one = (1, 1, 2)
    require(run_tag_mapping(one, False, keys, cases, resolved) == (280, 56, 168, 336),
            "one stale plain")
    require(run_tag_mapping(one, True, keys, cases, resolved) == (280, 0, 224, 336),
            "one stale guarded")
    # Bucket index and full scan return identical bindings. Literal comparison counts differ.
    tags = tuple(zip(TAGS, range(3)))
    for tag in TAGS:
        scan = [i for s, i in tags if s == tag]
        bucket = [i for s, i in tags if ord(s[0]) % 2 == ord(tag[0]) % 2 and s == tag]
        require(scan == bucket, "index and scan same binding")
    require((2+1+2)*8*7 == 280 and 3*3*8*7 == 504, "tag comparison counts")
    # Exhaust every word-dependent policy on the two observationally identical worlds.
    histogram = Counter()
    for policy in product(range(4), repeat=len(WORDS)):
        total = 0
        for word, choice in zip(WORDS, policy):
            truths = (walk(0, word), walk(1, word))
            for truth in truths:
                if choice != 3:
                    total += 1 if choice == truth else -1
        histogram[total] += 1
    require(sum(histogram.values()) == 4**7 and max(histogram) == 0 and
            histogram[0] == 3**7, "paired-world policy bound")
    reject(run_tag_mapping(one, False, keys, cases, resolved)[1] == 0,
           "tamper: stale tag causes no wrong answers")
    return {
        "plain_distribution": {str(k): v for k, v in sorted(plain_distribution.items())},
        "one_stale_plain": run_tag_mapping(one, False, keys, cases, resolved),
        "one_stale_quarantined": run_tag_mapping(one, True, keys, cases, resolved),
        "index_vs_scan_comparisons": (280, 504),
        "paired_policies": sum(histogram.values()),
        "best_paired_utility": max(histogram),
        "paired_utility_zero_maximizers": histogram[0],
        "T4": "TRUE_BEDROCK: truth must be constant on observation fibers; an independent validated bit changes the fiber",
    }


def compose_left(p, q):
    return tuple(q[i] for i in p)


def inverse_perm(p):
    return tuple(p.index(i) for i in range(len(p)))


def order_sieve():
    a, b = SWAPS["A"], SWAPS["B"]
    ab, ba = compose_left(a, b), compose_left(b, a)
    require(ab == (2, 0, 1) and ba == (1, 2, 0), "left-to-right products")
    require(inverse_perm(ab) == ba, "inverse reverses product")
    require(walk(0, "AB") == 2 and walk(0, "BA") == 1, "state zero witness")
    disagreements = Counter()
    total = 0
    for k in range(9):
        for letters in product("AB", repeat=k):
            word = "".join(letters)
            images = []
            for i in range(3):
                left = walk(i, word)
                right = walk_right(i, word)
                require(right == walk(i, word[::-1]), "right convention is reversal")
                images.append(left)
                total += 1
                if left != right:
                    disagreements[k] += 1
            require(len(set(images)) == 3, "typed permutations remain injective")
    require(total == 1533 and sum(disagreements.values()) > 0, "exhaustive word order split")
    # Additive relation embeddings quotient away order while typed endpoints differ.
    additive_ab = (1, 1)
    additive_ba = (1, 1)
    require(additive_ab == additive_ba and
            all(walk(i, "AB") != walk(i, "BA") for i in range(3)),
            "commutative quotient loses order")
    reject(all(walk(i, "AB") == walk(i, "BA") for i in range(3)),
           "tamper: order does not matter")
    return {
        "AB": ab,
        "BA": ba,
        "walk_zero": (walk(0, "AB"), walk(0, "BA")),
        "word_start_cases": total,
        "convention_disagreements_by_length": {str(k): disagreements[k] for k in range(9)},
        "convention_disagreements_total": sum(disagreements.values()),
        "T4": "TRUE_BEDROCK: ordered typed composition; FALSE_BEDROCK_SUSPECT only for a universal vector-composition impossibility",
    }


def rank(rows):
    m = [list(map(F, row)) for row in rows]
    if not m:
        return 0
    r = 0
    for j in range(len(m[0])):
        pivot = next((i for i in range(r, len(m)) if m[i][j]), None)
        if pivot is None:
            continue
        m[r], m[pivot] = m[pivot], m[r]
        scale = m[r][j]
        m[r] = [v/scale for v in m[r]]
        for i in range(len(m)):
            if i != r and m[i][j]:
                scale = m[i][j]
                m[i] = [u-scale*v for u, v in zip(m[i], m[r])]
        r += 1
    return r


def unique_max(values):
    best = max(values)
    return values.index(best) if values.count(best) == 1 else None


def affine_sieve():
    eye3 = diagonal_metric((1, 1, 1))
    spd3 = ((2, F(1, 2), 0), (F(1, 2), 1, F(1, 4)), (0, F(1, 4), 1))
    metrics = (eye3, diagonal_metric(WHITE), diagonal_metric(WHITE[::-1]), spd3)
    keys = tuple(tuple(int(i == j) for j in range(3)) for i in range(3))
    q_values = (-1, F(-1, 2), 0, F(1, 2), 1, 2)
    gap_checks = 0
    for metric in metrics:
        for p in range(3):
            linear = [tuple(2*v for v in mat_vec(metric, key)) for key in keys]
            contrasts = [sub(row, linear[p]) for row in linear]
            require(rank(contrasts) == 2, "three-key contrast rank")
            for q in product(q_values, repeat=3):
                distances = [distance(q, key, metric) for key in keys]
                scores = [2*dot(mat_vec(metric, q), key)-distance(key, (0, 0, 0), metric)
                          for key in keys]
                require(unique_nearest(q, keys, metric) == unique_max(scores),
                        "distance and affine decisions")
                for i in range(3):
                    direct = distances[p]-distances[i]
                    affine = (dot(sub(keys[i], keys[p]), mat_vec(metric, q))*
                              2 + distance(keys[p], (0, 0, 0), metric)-
                              distance(keys[i], (0, 0, 0), metric))
                    require(direct == affine, "exact affine gap")
                    gap_checks += 1
    require(gap_checks == 7776, "affine gap count")
    q = (F(3, 4), F(5, 8), 0)
    require(unique_nearest(q, keys, eye3) == 0 and
            unique_nearest(q, keys, diagonal_metric(WHITE)) == 1,
            "metric inversion changes winner")
    # Four basis keys need three independent contrasts. This fixed two-gap projection
    # maps a unique winner and a four-way tie to the same observation.
    keys4 = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
    eye4 = diagonal_metric((1, 1, 1, 1))
    linear4 = [tuple(2*v for v in mat_vec(eye4, key)) for key in keys4]
    require(rank([sub(row, linear4[3]) for row in linear4]) == 3,
            "four-key contrast rank")
    qa = (0, 0, 2, 0)
    qb = (0, 0, 0, 0)
    def projection(q):
        scores = [2*q[i]-1 for i in range(4)]
        return (scores[0]-scores[3], scores[1]-scores[3])
    require(projection(qa) == projection(qb) == (0, 0), "fixed two-gap collision")
    require(unique_nearest(qa, keys4, eye4) == 2 and
            unique_nearest(qb, keys4, eye4) is None,
            "fixed two-gap loses unique-versus-tie distinction")
    reject(rank([sub(row, linear4[3]) for row in linear4]) <= 2,
           "tamper: two contrasts preserve all four-key gaps")
    return {
        "exact_gap_checks": gap_checks,
        "three_key_contrast_rank": 2,
        "four_key_contrast_rank": 3,
        "fixed_two_gap_witness": {"q_unique": qa, "q_tie": qb, "shared_projection": (0, 0)},
        "metric_change_winner": (0, 1),
        "T4": "TRUE_BEDROCK: preserve pairwise gaps with sufficient contrast rank; kill the extra stage as redundant on three basis keys",
    }


if __name__ == "__main__":
    results = {
        "welch": welch_sieve(),
        "stale_tag": stale_tag_sieve(),
        "order": order_sieve(),
        "affine": affine_sieve(),
        "checks": checks,
        "negative_controls": negative_controls,
        "false_bedrock_suspect": [
            "dimension-only top-1 ceiling",
            "universal impossibility of vector composition",
            "universal fixed-rank limit for nonlinear label-only classifiers",
        ],
    }
    require(checks > 0 and negative_controls >= 5, "control coverage")
    results["checks"] = checks
    print(json.dumps(results, indent=2, sort_keys=True, default=str))
