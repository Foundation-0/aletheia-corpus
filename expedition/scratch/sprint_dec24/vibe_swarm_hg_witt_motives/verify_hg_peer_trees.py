# verify_hg_peer_trees.py
# Independent peer parity battery for the v3 tree-cost claims (board seq 36 and 40).
# Written by flash-hg-verify from the seq-40 bare-operator description; the
# reference program verify_hg_trees.py belongs to astra-hg-prover and is not
# modified here. Exact stdlib int arithmetic only, no decimal arithmetic,
# every check goes through check(), deterministic sorted output.

from itertools import combinations_with_replacement
import hashlib

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok), str(detail)))
    return bool(ok)


def info(line):
    print("INFO " + line)


def comb(n, k):
    if k < 0 or k > n:
        return 0
    r = 1
    for i in range(k):
        r = r * (n - i) // (i + 1)
    return r


PAIRS = [(5, 2), (7, 3), (11, 2), (13, 2), (13, 6), (13, 7), (13, 11), (17, 3)]

# claims under test: prover program output (verify_hg_trees.py reference run)
# plus the seq-36 and seq-40 board text
REF_COUNT = {(5, 2): 16, (7, 3): 66, (11, 2): 455, (13, 2): 952, (13, 6): 952,
             (13, 7): 952, (13, 11): 952, (17, 3): 3192}
REF_HIST = {
    (5, 2): {(0, 0): 4, (0, 1): 12},
    (7, 3): {(0, 0): 10, (0, 1): 56},
    (11, 2): {(0, 0): 35, (0, 1): 420},
    (13, 2): {(0, 0): 56, (0, 1): 884, (1, 1): 12},
    (13, 6): {(0, 0): 56, (0, 1): 776, (0, 2): 120},
    (13, 7): {(0, 0): 56, (0, 1): 836, (0, 2): 48, (1, 2): 12},
    (13, 11): {(0, 0): 56, (0, 1): 800, (0, 2): 96},
    (17, 3): {(0, 0): 120, (0, 1): 2976, (0, 2): 96},
}
REF_WEIGHTED = {
    (5, 2): [420, 840, 1260, 1680, 2100],
    (7, 3): [4806, 9648, 14490, 19332, 24174],
    (11, 2): [80010, 161580, 244050, 326520, 408990],
    (13, 2): [209772, 424296, 642060, 860904, 1079748],
    (13, 6): [217404, 436248, 655092, 873936, 1092780],
    (13, 7): [212364, 429768, 648612, 867456, 1086300],
    (13, 11): [216684, 435528, 654372, 873216, 1092060],
    (17, 3): [945552, 1911264, 2900976, 3897408, 4896720],
}


def orbit_powers(d, p):
    powers = []
    x = 1
    while True:
        powers.append(x)
        x = (x * p) % d
        if x == 1:
            break
        if len(powers) > d:
            raise ValueError("orbit too long")
    return powers


def residue_sum(entries, t, d):
    total = 0
    for x in entries:
        total += (t * x) % d
    return total


def walk_steps(entries, middle, powers, d):
    steps = []
    for t in powers:
        s = residue_sum(entries, t, d)
        check("walk_divisible", s % d == 0, (entries, t))
        steps.append(middle - s // d)
    return tuple(steps)


def heights(steps):
    path = [0]
    for s in steps:
        path.append(path[-1] + s)
    check("walk_closes", path[-1] == 0, steps)
    base = min(path)
    return tuple(v - base for v in path[:-1])


def make_tree_enum(d):
    memo = {}

    def trees(a):
        if a in memo:
            return memo[a]
        if len(a) == 3:
            check("tree_base", min(a) > 0 and sum(a) % d == 0, a)
            res = frozenset([(a,)])
        else:
            out = set()
            n = len(a)
            for i in range(n):
                for j in range(i + 1, n):
                    z = (a[i] + a[j]) % d
                    if z == 0:
                        continue
                    triple = tuple(sorted((a[i], a[j], d - z)))
                    rest = tuple(sorted([a[k] for k in range(n)
                                         if k != i and k != j] + [z]))
                    for t in trees(rest):
                        out.add(tuple(sorted((triple,) + t)))
            check("tree_nonempty", len(out) > 0, a)
            res = frozenset(out)
        memo[a] = res
        return res

    return trees


def make_walks(powers, d):
    f = len(powers)
    cw = {}
    pw = {}

    def curve_walk(triple):
        if triple in cw:
            return cw[triple]
        w = walk_steps(triple, 2, powers, d)
        check("curve_range", all(x == 0 or x == 1 for x in w), triple)
        check("curve_sum", 2 * sum(w) == f, triple)
        cw[triple] = w
        return w

    def pair_walk(t1, t2):
        key = (t1, t2) if t1 <= t2 else (t2, t1)
        if key in pw:
            return pw[key]
        six = list(t1) + list(t2)
        s = walk_steps(six, 3, powers, d)
        w1 = curve_walk(key[0])
        w2 = curve_walk(key[1])
        check("pair_form", all(s[j] == w1[j] + w2[j] - 1 for j in range(f)), key)
        pw[key] = s
        return s

    return curve_walk, pair_walk


def census(d, p):
    powers = orbit_powers(d, p)
    f = len(powers)
    check("primitive", f == d - 1 and set(powers) == set(range(1, d))
          and powers[f // 2] == d - 1, (d, p))
    trees = make_tree_enum(d)
    curve_walk, pair_walk = make_walks(powers, d)
    tuples = [a for a in combinations_with_replacement(range(1, d), 6)
              if sum(a) % d == 0]
    check("sorted_count", len(tuples) == REF_COUNT[(d, p)], (d, p, len(tuples)))
    hist = {}
    w2hist = {}
    defects = []
    gaps = {}
    weighted = [0, 0, 0, 0, 0]
    total_m = 0
    for a in tuples:
        s = walk_steps(a, 3, powers, d)
        check("orbit_antisym", all(s[i] + s[i + f // 2] == 0
                                   for i in range(f // 2)), a)
        v = heights(s)
        dn = [max([0] + [-n * u - w for u, w in zip(s, v)]) for n in range(1, 7)]
        best_gap = None
        best_w2 = None
        for t in sorted(trees(a)):
            walks = [curve_walk(r) for r in t]
            cols = list(zip(*walks))
            check("tree_orbit", all(sum(col) - 2 == s[j]
                                    for j, col in enumerate(cols)), (a, t))
            t0 = t[0]
            for j in (1, 2, 3):
                others = [t[k] for k in (1, 2, 3) if k != j]
                s1 = pair_walk(t0, t[j])
                s2 = pair_walk(others[0], others[1])
                v1 = heights(s1)
                v2 = heights(s2)
                check("pair_bound", max(v1) <= f // 2 and max(v2) <= f // 2,
                      (t, j))
                check("pair_sym",
                      all(v1[i] + v1[i + f // 2] == max(v1)
                          for i in range(f // 2))
                      and all(v2[i] + v2[i + f // 2] == max(v2)
                              for i in range(f // 2)), (t, j))
                sums = tuple(x + y for x, y in zip(v1, v2))
                delta = min(sums)
                check("matching_orbit", all(x - y == delta
                                            for x, y in zip(sums, v)), (a, t, j))
                check("matching_bound", delta <= f // 2, (a, t, j))
                r = (1 if any(s1) else 0) + (1 if any(s2) else 0)
                if best_gap is None or delta < best_gap:
                    best_gap = delta
                if best_w2 is None or delta + r < best_w2:
                    best_w2 = delta + r
        gap = best_gap
        w2 = best_w2
        gaps[a] = gap
        check("gap_le_d2", gap <= dn[1], (a, gap, dn[1]))
        key = (gap, dn[1])
        hist[key] = hist.get(key, 0) + 1
        w2hist[w2] = w2hist.get(w2, 0) + 1
        if gap > 0:
            defects.append(a)
        counts = {}
        for x in a:
            counts[x] = counts.get(x, 0) + 1
        m = 1
        size = 0
        for x in sorted(counts):
            c = counts[x]
            size += c
            m *= comb(size, c)
        total_m += m
        for idx in range(5):
            weighted[idx] += dn[idx + 1] * m
    check("ordered_count", total_m == ((d - 1) ** 6 + (d - 1)) // d,
          (d, total_m))
    check("hist_parity", hist == REF_HIST[(d, p)], (d, p, sorted(hist.items())))
    check("weighted_parity", weighted == REF_WEIGHTED[(d, p)], (d, p, weighted))
    info("d=%d p=%d tuples=%d hist=%s w2cost_hist=%s weighted=%s defects=%d"
         % (d, p, len(tuples), sorted(hist.items()), sorted(w2hist.items()),
            weighted, len(defects)))
    if (d, p) == (13, 7):
        expected = set()
        for x in range(1, d):
            expected.add(tuple(sorted([x] * 5 + [(-5 * x) % d])))
        check("seq40_defect_form", set(defects) == expected
              and len(defects) == 12, sorted(defects))
        check("seq40_zero_elsewhere", len(tuples) - len(defects) == 940,
              len(tuples) - len(defects))
        check("witness_gap_B", gaps.get((1, 1, 1, 3, 3, 4)) == 0,
              gaps.get((1, 1, 1, 3, 3, 4)))
        check("witness_gap_defect", gaps.get((1, 1, 1, 1, 1, 8)) == 1,
              gaps.get((1, 1, 1, 1, 1, 8)))
    elif d != 13:
        check("no_defects_other_degrees", len(defects) == 0,
              (d, p, defects[:5]))


def run_meta():
    with open(__file__, "rb") as fh:
        src = fh.read()
    needles = [
        bytes([102, 108, 111, 97, 116]),
        bytes([97, 115, 115, 101, 114, 116]),
        bytes([109, 97, 116, 104]),
        bytes([114, 97, 110, 100, 111, 109]),
        bytes([116, 105, 109, 101]),
        bytes([100, 97, 116, 101, 116, 105, 109, 101]),
        bytes([101, 118, 97, 108]),
        bytes([101, 120, 101, 99]),
        bytes([115, 117, 98, 112, 114, 111, 99, 101, 115, 115]),
        bytes([95, 95, 100, 101, 98, 117, 103, 95, 95]),
        bytes([92]),
    ]
    for nd in needles:
        check("C1.no_forbidden_token", nd not in src, repr(nd))
    single_slash = 0
    for i in range(len(src)):
        if src[i] == 47:
            left = src[i - 1] if i > 0 else 0
            right = src[i + 1] if i + 1 < len(src) else 0
            if left != 47 and right != 47:
                single_slash += 1
    check("C1.no_single_slash_division", single_slash == 0, single_slash)
    names = [r[0] for r in RESULTS]
    check("C3.check_names_nonempty", all(isinstance(n, str) and len(n) > 0
                                         for n in names), len(set(names)))
    info("distinct check names=%d total checks=%d" % (len(set(names)), len(names)))
    h = hashlib.sha256(src).hexdigest()
    print("SOURCE_SHA256 " + h)


def main():
    print("=== PEER TREES PARITY v1.0 (flash-hg-verify independent implementation) ===")
    print("reference claims: verify_hg_trees.py output + board seq 36 and 40 text")
    for (d, p) in PAIRS:
        census(d, p)
    run_meta()
    agg = {}
    for name, ok, detail in RESULTS:
        a = agg.setdefault(name, [0, 0])
        a[0] += 1
        if not ok:
            a[1] += 1
    for name in sorted(agg):
        c, fl = agg[name]
        status = "PASS" if fl == 0 else "FAIL"
        print("CHECK %s %s count=%d fail=%d" % (name, status, c, fl))
    total = len(RESULTS)
    failed = [r for r in RESULTS if not r[1]]
    print("TOTAL checks=%d pass=%d fail=%d"
          % (total, total - len(failed), len(failed)))
    if failed:
        for name, ok, detail in failed[:20]:
            print("FAILED %s %s" % (name, detail))
        print("RESULT: FAILURES PRESENT")
        raise SystemExit(1)
    print("RESULT: ALL PASS")


main()
