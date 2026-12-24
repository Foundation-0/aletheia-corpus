"""Exact block-local transfer. No files, floats, data set or teacher rollout required."""
from fractions import Fraction as Q
from itertools import combinations, product
import json
from random import Random
import sys

D, S, DEPTH = 8, 4, 3
SEEDS = tuple(range(3330, 3338))
CAL = tuple(product((-1, 1), repeat=S))
TEST = tuple(product((-3, -2, 2, 3), repeat=S))


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def norm(u):
    return dot(u, u)


def tr(a):
    return tuple(zip(*a, strict=True))


def mv(a, v):
    return tuple(dot(row, v) for row in a)


def mm(a, b):
    cols = tr(b)
    return tuple(mv(cols, row) for row in a)


def scale(c, v):
    return tuple(c*x for x in v)


def add(u, v):
    return tuple(x+y for x, y in zip(u, v, strict=True))


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def outer(a, b):
    return tuple(scale(x, b) for x in a)


def inverse(a):
    n = len(a)
    z = [tuple(row) + e for row, e in zip(a, eye(n), strict=True)]
    for k in range(n):
        i = next((i for i in range(k, n) if z[i][k]), None)
        check(i is not None, "singular")
        z[k], z[i] = z[i], z[k]
        z[k] = scale(Q(1, z[k][k]), z[k])
        for i in range(n):
            if i != k:
                z[i] = add(z[i], scale(-z[i][k], z[k]))
    return tuple(row[n:] for row in z)


def bridge(es, eb):
    t = tr(es)
    return mm(inverse(mm(t, es)), mm(t, eb))


def rotate(rng):
    # A shared residual gauge built from three rounds of rational Givens rotations.
    rows = list(eye(D))
    for step in (1, 2, 4):
        for i in range(D):
            if i & step:
                continue
            j = i + step
            c, s = Q(3, 5), rng.choice((-1, 1))*Q(4, 5)
            a, b = rows[i], rows[j]
            rows[i] = add(scale(c, a), scale(s, b))
            rows[j] = add(scale(-s, a), scale(c, b))
    rng.shuffle(rows)
    check(mm(rows, tr(rows)) == eye(D), "nonorthogonal")
    return tuple(rows)


def anchors(r):
    # Global row pairs, plus a supplied stratum label. Last three axes vary
    # independently of the first five across the full vocabulary.
    rows = [(x, x + (t*x[3], u*x[0]*x[1], u*x[1]*x[2], u*x[0]*x[2]), t, u)
            for x in CAL for t in (-1, 1) for u in (-1, 0, 1)]
    maps = {}
    for tag in (0, 1, -1):
        es, eb = tr([(x, y) for x, y, t, u in rows if not tag or (t == tag and u == 0)])
        maps[tag] = bridge(es, mm(eb, r))
        expected = r[:3] + (add(r[3], scale(tag, r[4])),)
        check(maps[tag] == expected, "incorrect anchor fit")
    es, eb = tr([(x, y) for x, y, _, _ in rows])
    return maps, (es, mm(eb, r))


def atoms(seed, layer):
    # Canonical row convention. The last four rows in a matched base have
    # identical incoming and outgoing weights. Only two output vectors changed.
    rng = Random(100*seed + layer)
    i, j, k = layer, (layer+1) % 3, (layer+2) % 3
    e = eye(D)
    def direction():
        return scale(Q(1, 4), tuple(rng.choice((-2, -1, 1, 2)) for _ in range(3)) + (0,)*5)
    signal = [(add(e[i], scale(Q(1, 2), e[j])), scale(Q(1, 2), e[k])),
              (add(e[k], scale(-Q(1, 2), e[i])), scale(-Q(1, 2), e[j]))]
    background = [(add(e[j], scale(Q(1, 2), e[k])), scale(Q(1, 12), direction())),
                  (add(scale(-1, e[i]), scale(Q(1, 2), e[3])), scale(Q(1, 12), direction()))]
    nuisance = []
    for sign in (-1, 1):
        a = (0, 0, 0, sign, -sign) + tuple(rng.choice((-2, -1, 1, 2)) for _ in range(3))
        nuisance.append((a, scale(4, direction())))
    return signal + background + nuisance


def shard(seed, layer, r, extra=0):
    # Hidden ReLU permutations and positive rescalings are layer-specific.
    rng = Random(10000*seed + layer)
    units = []
    for idx, (a, b) in enumerate(atoms(seed, layer)):
        if idx < 2:
            a = add(a, scale(extra, eye(D)[5]))
        g = rng.choice((Q(2), Q(1, 2), Q(3, 2)))
        u, v = mv(tr(r), scale(g, a)), mv(tr(r), scale(1/g, b))
        base_v = scale(Q(1, 5), v) if idx < 2 else v
        units.append(((u, v), base_v))
    rng.shuffle(units)
    donor, reference = tr(units)
    return donor, reference


def project(p, bank):
    return tuple((mv(p, a), mv(p, b)) for a, b in bank)


def local(bank, x, jac=False):
    # Residual branch and (row-convention) derivatives, excluding identity.
    m = len(bank[0][1])
    out = (0,)*m
    deriv = [(0,)*m for _ in x] if jac else []
    for a, b in bank:
        h = dot(x, a)
        if h > 0:
            out = add(out, scale(h, b))
            for j, row in enumerate(deriv):
                deriv[j] = add(row, scale(a[j], b))
    return (out, *deriv)


def targets(p, donor):
    # Small probes are independently reset for each shard. Local teacher
    # responses and Jacobians never feed another teacher layer.
    rows = []
    for x in CAL:
        lifted = mv(tr(p), x)
        y, *jac = local(donor, lifted, True)
        rows.extend([mv(p, y), *mm(mm(p, jac), tr(p))])
    return tuple(rows)


def fit(bank, labels, use_j):
    # Best two projected hidden rays, exact multivariate least squares.
    # Each design column stacks 16 output features and optionally 64 derivatives.
    columns = []
    for a, _ in bank:
        col = []
        for x in CAL:
            h = dot(x, a)
            check(h != 0 or norm(a) == 0, "calibration point on a kink")
            col.append(max(h, 0))
            if use_j:
                col.extend(a if h > 0 else (0,)*S)
        columns.append(col)
    y = labels if use_j else labels[::S+1]
    gram = mm(columns, tr(columns))
    rhs = mm(columns, y)
    best = None
    for i, j in combinations(range(len(bank)), 2):
        g, h, k = gram[i][i], gram[i][j], gram[j][j]
        det = g*k-h*h
        if not det:
            continue
        coef = mm(((Q(k, det), Q(-h, det)), (Q(-h, det), Q(g, det))), (rhs[i], rhs[j]))
        gain = dot(coef[0], rhs[i]) + dot(coef[1], rhs[j])
        if best is None or gain > best[0]:
            best = (gain, ((bank[i][0], coef[0]), (bank[j][0], coef[1])))
    check(best is not None, "no independent features")
    return best[1]


def screen(p, donor, tables, geometry=False):
    es, eb = tables
    whole = project(p, donor)
    scores = []
    for (a, _), (u, v) in zip(donor, whole, strict=True):
        pred = mv(es, u)
        residual = add(mv(eb, a), scale(-1, pred))
        gap = 2*norm(u)-norm(a) if geometry else norm(pred)-norm(residual)
        scores.append(gap*norm(v))
    keep = sorted((i for i, score in enumerate(scores) if score > 0),
                  key=lambda i: -scores[i])
    check(len(keep) >= 2, "insufficient reliable atoms")
    return keep


def train_block(seed, layer, r, random_p, maps, tables):
    donor, base = shard(seed, layer, r)
    # Privileged paired-checkpoint support, unavailable with a lone checkpoint.
    selected = tuple(unit for unit, old in zip(donor, base, strict=True) if unit[1] != old)
    check(len(selected) == 2, "paired support")
    p = maps[0]
    whole, sliced = project(p, donor), project(p, selected)
    for (a, b), (u, v) in zip(donor, whole, strict=True):
        check(mm(mm(p, outer(a, b)), tr(p)) == outer(u, v), "transport")
    methods = {
        "raw": project(eye(D)[:S], donor),
        "raw2": project(eye(D)[:S], selected),
        "whole": whole,
        "norm2": tuple(sorted(whole, key=lambda ab: -norm(ab[0])*norm(ab[1]))[:2]),
        "slice": sliced,
        "random": project(random_p, donor),
        "random2": project(random_p, selected),
        "scramble2": tuple((a, b[1:3]+b[:1]+b[3:]) for a, b in sliced),
    }
    # Exploratory single-donor selector. No tag, task samples, base, or teacher
    # forward pass. Rank by predictable minus unexplained preactivation energy.
    keep = screen(p, donor, tables)
    methods["screen2"] = tuple(whole[i] for i in keep[:2])
    methods["screen_all"] = tuple(whole[i] for i in keep)
    methods["screen_y"] = fit(methods["screen_all"],
                              targets(p, tuple(donor[i] for i in keep)), False)
    # Vary contamination of the correct + stratum map toward global.
    for d in (64, 16, 4):
        mixed = tuple(add(scale(Q(1, d), a), scale(Q(d-1, d), b))
                      for a, b in zip(p, maps[1], strict=True))
        methods["leak_1_"+str(d)] = project(mixed, donor)
    for tag, prefix in ((0, "global"), (1, "plus"), (-1, "minus")):
        lift = maps[tag]
        bank = project(lift, donor)
        labels = targets(lift, donor)
        check(labels == tuple(row for x in CAL for row in local(bank, x, True)), "local chain rule")
        if tag:
            methods[prefix+"_whole"] = bank
            methods[prefix+"_norm2"] = tuple(sorted(bank, key=lambda ab:
                                                   -norm(ab[0])*norm(ab[1]))[:2])
        methods[prefix+"_y"] = fit(bank, labels, False)
        methods[prefix+"_yj"] = fit(bank, labels, True)
    return methods


def oracle(seed, layer, tag):
    # Algebraic restriction to the invariant task manifold, independent of R
    # and fitted P. Last three big input coordinates vanish, x5 = tag*x4.
    return tuple((a[:3] + (a[3] + tag*a[4],), b[:S]) for a, b in atoms(seed, layer))


def evaluate(blocks, points):
    for block in blocks:
        check(all(len(a) == len(b) == S for a, b in block), 'large rollout')
        points = tuple(add(x, local(block, x)[0]) for x in points)
    return points


def error(a, b):
    return sum(norm(add(x, scale(-1, y))) for x, y in zip(a, b, strict=True))


def trial(seed):
    r = rotate(Random(seed))
    maps, tables = anchors(r)
    random_p = rotate(Random(seed + 100))[:S]
    learned = {}
    for layer in range(DEPTH):
        for name, bank in train_block(seed, layer, r, random_p, maps, tables).items():
            learned.setdefault(name, []).append(bank)
    outputs, cache = {}, {}
    for key, blocks in learned.items():
        key_blocks = tuple(blocks)
        if key_blocks not in cache:
            cache[key_blocks] = evaluate(blocks, TEST)
        outputs[key] = cache[key_blocks]
    results = {}
    for tag, name in ((1, "plus"), (-1, "minus")):
        truth = evaluate([oracle(seed, l, tag) for l in range(DEPTH)], TEST)
        den = error(TEST, truth)
        check(den > 0, "degenerate task")
        scores = {key: Q(error(out, truth), den) for key, out in outputs.items()}
        check(scores[name+"_whole"] == 0, "invariant-manifold transport")
        results[name] = scores
    return results


def stress():
    # Fresh paired trials. Shift only the incoming weights of the two useful
    # units along a coordinate that is zero on both task manifolds.
    seeds = tuple(range(4330, 4338))
    results = {}
    for seed in seeds:
        r = rotate(Random(seed))
        maps, tables = anchors(r)
        p = maps[0]
        truth = evaluate([oracle(seed, layer, 1) for layer in range(DEPTH)], TEST)
        den = error(TEST, truth)
        scores = {}
        cache = {}
        for extra in (0, 1, Q(5, 4), 2):
            for geometry in (False, True):
                banks = []
                hits = 0
                for layer in range(DEPTH):
                    donor, ref = shard(seed, layer, r, extra)
                    whole = project(p, donor)
                    check(whole == project(p, shard(seed, layer, r)[0]), "projection drift")
                    keep = screen(p, donor, tables, geometry)[:2]
                    banks.append(tuple(whole[i] for i in keep))
                    hits += sum(donor[i][1] != ref[i] for i in keep)
                key = tuple(banks)
                if key not in cache:
                    cache[key] = Q(error(evaluate(banks, TEST), truth), den)
                name = ("geometry_" if geometry else "screen_") + str(extra)
                scores[name] = dict(nmse=str(cache[key]), recovered_of_6=hits)
        results[seed] = scores
    return results


def guard_tests():
    # Independent algebraic witnesses and failing mutations, also under -O.
    rejected = []
    def reject(name, action, message):
        try:
            action()
        except ValueError as e:
            check(str(e) == message, "unexpected error")
            rejected.append(name)
            return
        raise RuntimeError("missed fault " + name)
    a = ((1, 2), (0, 1))
    b = ((2, -1), (1, 3))
    g = ((2, 1), (0, 1))
    qk = mm(a, tr(b))
    ov = mm(a, b)
    check(mm(mm(a, g), tr(mm(b, tr(inverse(g))))) == qk, "QK gauge")
    check(mm(mm(a, g), mm(inverse(g), b)) == ov, "OV gauge")
    reject("wrong_QK", lambda: check(mm(mm(a, g), tr(mm(b, g))) == qk, "QK"), "QK")
    reject("wrong_OV", lambda: check(mm(mm(a, g), b) == ov, "OV"), "OV")
    reject("singular_anchor", lambda: bridge(((1, 1), (1, 1)), eye(2)), "singular")
    unit = (((1, -1), (2, 3)),)
    check(local(unit, (4, 4))[0] == (0, 0), "nullspace")
    reject("false_null", lambda: check(local(unit, (4, 3))[0] == (0, 0), "null"), "null")
    check(local(unit, (3, 2), True) == ((2, 3), (2, 3), (-2, -3)), "derivative")
    reject("bad_J", lambda: check(local(unit, (3, 2), True)[1:] == eye(2), "J"), "J")
    p = ((1, 0, 0), (0, 2, 0))
    dual = mm(tr(p), inverse(mm(p, tr(p))))
    check(mm(p, dual) == eye(2), "dual")
    reject("transpose_inverse", lambda: check(mm(p, tr(p)) == eye(2), "inverse"), "inverse")
    z = ((eye(S)[0], eye(S)[1]), (eye(S)[2], eye(S)[3]))
    check(fit(z, targets(eye(S), z), True) == z, "noiseless LS recovery")
    reject("rank_one_design", lambda: fit(z[:1]*2, targets(eye(S), z), True),
           "no independent features")
    reject("large_rollout", lambda: evaluate([((eye(D)[0], eye(D)[1]),)], CAL),
           "large rollout")
    return rejected


def report():
    faults = guard_tests()
    runs = [trial(seed) for seed in SEEDS]
    summary = {}
    for tag in ("plus", "minus"):
        rows = {}
        for key in runs[0][tag]:
            v = [r[tag][key] for r in runs]
            mean = sum(v)/len(v)
            rows[key] = dict(mean=str(mean), range=[str(min(v)), str(max(v))],
                             wins_identity=sum(x < 1 for x in v),
                             wins_whole=sum(x < r[tag]["whole"] for x, r in zip(v, runs, strict=True)),
                             wins_y=sum(x < r[tag][tag+"_y"] for x, r in zip(v, runs, strict=True)))
        summary[tag] = rows
    print(json.dumps(dict(python=sys.version.split()[0], seeds=SEEDS, d_big=D, d_small=S,
                          layers=DEPTH, n_cal=len(CAL), n_test=len(TEST), faults_rejected=faults,
                          summary=summary, stress=stress(), exact_nmse=runs, all_passed=True), sort_keys=True,
                     indent=2, default=str))


if __name__ == "__main__":
    report()
