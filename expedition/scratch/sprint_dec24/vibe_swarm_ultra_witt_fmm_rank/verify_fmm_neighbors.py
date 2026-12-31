#!/usr/bin/env python3
"""verify_fmm_neighbors.py -- independent re-verification of the two-term
replacement census claims in FMM_PROOF.md / fmm_family.py.

Claims under test (FMM_PROOF.md table):
  p=2 (<3,3,3>, 43-term mod-2 seed): 100 (pair,mode) incidences sharing a
      factor direction, 200 distinct changed schemes, classification
      78 obstructed-by-displayed-detector / 3 obstructed-otherwise /
      119 lift mod 4.
  p=3 (<3,3,4>, 56-term mod-3 seed): 154 incidences, 770 changed schemes,
      423 / 20 / 327.
  Totals: 970 changes, 524 obstructed, 446 lifts.

Method (independent of fmm_family.py; that file is never executed or
imported -- its SEEDS literal is parsed off the AST with ast.literal_eval):
  * Terms are decoded as triples of nonnegative ints, base-p digits LSB
    first, padded to dims (9,9,9) for p=2 and (9,12,12) for p=3.
  * Targets are rebuilt from the spec: <3,3,3> ones at (3i+j,3j+k,3k+i)
    (p=2, i,j<3, k<3) and <3,3,4> ones at (3i+j,4j+k,3k+i) (p=3, i,j<3,
    k<4), flattened as (x*dB+y)*dC+z.
  * Changed schemes are enumerated from the FMM_PROOF.md "Exhaustion"
    spec: pairs sharing exactly one projective factor direction in some
    mode k; scalars absorbed so the pair sum is a (x) (U W^t + V Z^t)
    with rank two; new decompositions = unordered pairs of distinct lines
    in the plane <U,V> (directions (1,t), t in F_p, plus (0,1)) under the
    GL(2) action with inverse-transpose on <W,Z>; the identity choice is
    skipped; each term's first two vectors are normalized to leading
    nonzero entry one (compensated in the third); schemes are compared as
    sorted normalized term multisets, which quotients permutations and
    within-term rescalings of product one.
  * ALL generated schemes are checked with exact stdlib int arithmetic:
    (a) coordinatewise sum == target (mod p) over the full box,
    (b) pair-sum preservation vs the replaced pair, exact ints,
    (c) distinctness from each other and from the original,
    (d) killed-by-displayed-detector status (per-mode contraction of the
        SEEDS detector with the term's other two factors vanishes mod p),
        plus the displayed detector's divided pairing recomputed exactly.
  * The seed itself is checked (target, incidence, pairing) and run
    through lift_test for an independent obstruction certificate and
    tangent rank.
  * A DETERMINISTIC sample (stride = min(25, max(1, N//20)), giving at
    least 20 schemes per field) is classified with
    verify_ultra_witt_fmm.lift_test, which either verifies an explicit
    mod-p^2 lift coordinatewise or verifies a dual detector (incidence +
    nonzero divided pairing).

NOT independently verified (stated explicitly):
  * The exhaustion argument for pairs sharing NO factor direction is
    taken from FMM_PROOF.md as the enumeration spec; it is not re-proved
    here.
  * The lift-vs-obstructed classification of the UNSAMPLED schemes is not
    run (full 970-way lift_test classification was not performed); only
    the killed-by-displayed-detector count (with exact pairing) is
    verified for all schemes, and the lift/obstructed split is verified
    on the deterministic sample only.

Exact stdlib int arithmetic only; no floats; no bare asserts.
Deterministic output (runtime is reported as integer milliseconds on the
final line). Run with: python3 -I -B verify_fmm_neighbors.py
"""

import ast
import os
import sys
import time
from fractions import Fraction
from itertools import combinations

CHECKS = [0]
FAILURES = []


def check(cond, msg):
    """Hard check: raises on failure (setup invariants)."""
    CHECKS[0] += 1
    if not cond:
        raise RuntimeError('VERIFICATION FAILED: ' + msg)


def expect(cond, msg):
    """Soft check: records failure and continues (census comparisons)."""
    CHECKS[0] += 1
    if not cond:
        FAILURES.append(msg)


def say(msg):
    sys.stdout.write(msg + '\n')


HERE = os.path.dirname(os.path.abspath(__file__))

CLAIM = {
    2: dict(terms=43, detector=12, tangent_rank=640, incidences=100,
            schemes=200, killed=78, other=3, lift=119),
    3: dict(terms=56, detector=15, tangent_rank=1057, incidences=154,
            schemes=770, killed=423, other=20, lift=327),
}


# ---------------- exact mod-p vector arithmetic (ints only) ----------------

def smul(v, c, p):
    return tuple((c * z) % p for z in v)


def sadd(u, v, p):
    return tuple((a + b) % p for a, b in zip(u, v))


def normalize(term, p):
    """Canonical form of a pure tensor: scale the first two factor vectors
    to leading nonzero entry one and compensate in the third.  Preserves
    the tensor exactly over F_p and is invariant under within-term
    rescalings of product one (for p in {2,3} it coincides with multiplying
    by the leading entry itself, since t^2 = 1)."""
    out = []
    scale = 1
    for x in term[:2]:
        t = 0
        for z in x:
            if z % p:
                t = z % p
                break
        check(t != 0, 'normalize: zero factor vector')
        it = pow(t, -1, p)
        scale = (scale * t) % p
        out.append(tuple((it * z) % p for z in x))
    out.append(tuple((scale * z) % p for z in term[2]))
    return tuple(out)


# ---------------- parsing, decoding, targets ----------------

def load_seeds():
    with open(os.path.join(HERE, 'fmm_family.py')) as f:
        tree = ast.parse(f.read())
    for node in tree.body:
        if isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name) and tgt.id == 'SEEDS':
                    return ast.literal_eval(node.value)
    raise RuntimeError('SEEDS literal not found in fmm_family.py')


def decode_terms(code, dims, p):
    terms = []
    for t in code:
        check(isinstance(t, tuple) and len(t) == 3, 'code term not a triple')
        vecs = []
        for x, n in zip(t, dims):
            check(isinstance(x, int) and 0 <= x < p ** n,
                  'code int out of range for width %d' % n)
            vecs.append(tuple((x // (p ** k)) % p for k in range(n)))
        term = tuple(vecs)
        check(all(any(v) for v in term), 'zero factor vector in seed term')
        terms.append(term)
    return terms


def build_target(p, dims):
    h = p + 1
    dA, dB, dC = dims
    check((dA, dB, dC) == (9, 3 * h, 3 * h), 'unexpected dims %r' % (dims,))
    flat = [0] * (dA * dB * dC)
    coords = set()
    for i in range(3):
        for j in range(3):
            for k in range(h):
                r = (3 * i + j, h * j + k, 3 * k + i)
                check(r[0] < dA and r[1] < dB and r[2] < dC,
                      'target coordinate out of range')
                coords.add(r)
                flat[(r[0] * dB + r[1]) * dC + r[2]] = 1
    check(len(coords) == 9 * h, 'target coordinates not distinct')
    return flat, coords


def flat_coord(r, dims):
    return (r[0] * dims[1] + r[1]) * dims[2] + r[2]


def term_products(term, dims):
    """Exact integer products a*b*c at flat coordinates (x*dB+y)*dC+z."""
    dB, dC = dims[1], dims[2]
    nz = [[(i, v) for i, v in enumerate(vec) if v] for vec in term]
    out = []
    for i, a in nz[0]:
        for j, b in nz[1]:
            base = (i * dB + j) * dC
            ab = a * b
            for k, c in nz[2]:
                out.append((base + k, ab * c))
    return out


def term_killed(term, detector, p):
    """Displayed-detector incidence: for each mode l, contracting the
    detector with the term's other two factors must vanish mod p in
    mode l."""
    ok = True
    for l in range(3):
        i, j = (l + 1) % 3, (l + 2) % 3
        ti, tj = term[i], term[j]
        acc = {}
        for r, v in detector.items():
            val = v * ti[r[i]] * tj[r[j]]
            if val:
                acc[r[l]] = acc.get(r[l], 0) + val
        for val in acc.values():
            CHECKS[0] += 1
            if val % p:
                ok = False
    return ok


# ---------------- spec enumeration of two-term replacements ----------------

def proportional_c(x, y, p):
    """c in 1..p-1 with y == c*x (mod p), else 0.  x must be nonzero."""
    for c in range(1, p):
        if smul(x, c, p) == y:
            return c
    return 0


def enumerate_changes(p, terms):
    """Enumeration per the FMM_PROOF.md 'Exhaustion' paragraph.

    Returns (incidences, multi_shared, rank_deficient, changes) where
    changes is a deterministic list of (i, j, k, (newterm1, newterm2))
    with normalized terms."""
    dirs = [(1, t) for t in range(p)] + [(0, 1)]
    incidences = 0
    multi_shared = 0
    rank_deficient = 0
    changes = []
    for i, j in combinations(range(len(terms)), 2):
        x, y = terms[i], terms[j]
        shared = []
        for k in range(3):
            c = proportional_c(x[k], y[k], p)
            if c:
                shared.append((k, c))
        if len(shared) > 1:
            multi_shared += 1
        for k, c in shared:
            incidences += 1
            m, n = (k + 1) % 3, (k + 2) % 3
            # absorb scalars: pair sum = x[k] (x) (U W^t + V Z^t)
            U, V = x[m], y[m]
            W, Z = x[n], smul(y[n], c, p)
            indep_uv = all(smul(U, t, p) != V for t in range(1, p))
            indep_wz = all(smul(W, t, p) != Z for t in range(1, p))
            if not (indep_uv and indep_wz):
                rank_deficient += 1
                continue
            for (a, b), (d, e) in combinations(dirs, 2):
                if (a, b) == (1, 0) and (d, e) == (0, 1):
                    continue  # identity choice = the original pair of lines
                det = (a * e - b * d) % p
                check(det != 0, 'singular direction pair')
                inv = pow(det, -1, p)
                # GL(2) action on (U,V); inverse-transpose on (W,Z)
                r = list(x)
                s = list(x)
                r[m] = sadd(smul(U, a, p), smul(V, b, p), p)
                s[m] = sadd(smul(U, d, p), smul(V, e, p), p)
                r[n] = sadd(smul(W, (e * inv) % p, p),
                            smul(Z, (-d * inv) % p, p), p)
                s[n] = sadd(smul(W, (-b * inv) % p, p),
                            smul(Z, (a * inv) % p, p), p)
                rt = normalize(tuple(r), p)
                st = normalize(tuple(s), p)
                expect(rt != st, 'p=%d new pair terms coincide' % p)
                changes.append((i, j, k, (rt, st)))
    return incidences, multi_shared, rank_deficient, changes


# ---------------- per-field driver ----------------

def run_field(p, seeds, V):
    cl = CLAIM[p]
    dims, detector, code = seeds[p]
    dims = tuple(dims)
    rep = {}
    say('=== p=%d dims=%s ===' % (p, dims))
    for r, v in detector.items():
        check(isinstance(r, tuple) and len(r) == 3
              and all(0 <= r[m] < dims[m] for m in range(3)),
              'detector coordinate out of range: %r' % (r,))
        check(isinstance(v, int) and v % p != 0,
              'detector coefficient vanishes mod p')
    expect(len(detector) == cl['detector'],
           'p=%d detector support %d != claimed %d' % (p, len(detector), cl['detector']))
    terms = decode_terms(code, dims, p)
    expect(len(terms) == cl['terms'],
           'p=%d seed term count %d != claimed %d' % (p, len(terms), cl['terms']))
    for t in terms:
        check(normalize(t, p) == t, 'p=%d seed term not in canonical form' % p)
    target_flat, target_coords = build_target(p, dims)
    n = dims[0] * dims[1] * dims[2]
    rep['target_coords'] = len(target_coords)

    cache = {}

    def prods(t):
        if t not in cache:
            cache[t] = term_products(t, dims)
        return cache[t]

    def scheme_total(scheme):
        tot = {}
        for t in scheme:
            for coord, val in prods(t):
                tot[coord] = tot.get(coord, 0) + val
        return tot

    # ---- seed checks: target, detector incidence, divided pairing ----
    tot = scheme_total(terms)
    diff = [0] * n
    for coord in range(n):
        val = tot.get(coord, 0)
        expect(val % p == target_flat[coord],
               'p=%d seed sum != target at coord %d' % (p, coord))
        diff[coord] = val - target_flat[coord]
    for t in terms:
        expect(term_killed(t, detector, p),
               'p=%d seed term not killed by displayed detector' % p)
    pairing = 0
    for r, v in detector.items():
        d = diff[flat_coord(r, dims)]
        expect(d % p == 0, 'p=%d seed difference not divisible by p' % p)
        pairing += v * (d // p)
    pairing %= p
    expect(pairing != 0, 'p=%d seed displayed pairing vanishes' % p)
    say('seed: terms=%d detector_support=%d target_coords=%d displayed_pairing=%d'
        % (len(terms), len(detector), len(target_coords), pairing))

    # ---- seed through lift_test: independent certificate + tangent rank ----
    if V is not None:
        try:
            res = V.lift_test(p, dims, [[list(v) for v in t] for t in terms],
                              list(target_flat), 'p%d-seed' % p)
            expect(res['verdict'] == 'OBSTRUCTED',
                   'p=%d seed lift_test verdict %s != OBSTRUCTED' % (p, res['verdict']))
            expect(res.get('rank') == cl['tangent_rank'],
                   'p=%d seed tangent rank %s != claimed %d'
                   % (p, res.get('rank'), cl['tangent_rank']))
            say('seed lift_test: verdict=%s tangent_rank=%s pairing=%s (claimed rank %d)'
                % (res['verdict'], res.get('rank'), res.get('pairing'), cl['tangent_rank']))
        except Exception as exc:
            expect(False, 'p=%d seed lift_test raised: %s' % (p, exc))
    else:
        say('seed lift_test: SKIPPED (verify_ultra_witt_fmm unavailable)')

    # ---- enumeration ----
    incidences, multi_shared, rank_deficient, changes = enumerate_changes(p, terms)
    per_incidence = (p + 1) * p // 2 - 1
    rep.update(incidences=incidences, multi=multi_shared, rankdef=rank_deficient,
               generated=len(changes))
    say('incidences=%d claimed=%d %s'
        % (incidences, cl['incidences'],
           'MATCH' if incidences == cl['incidences'] else 'MISMATCH'))
    say('pairs sharing >=2 factor directions=%d (claimed 0); rank-deficient incidences=%d (claimed 0)'
        % (multi_shared, rank_deficient))
    say('generated changes=%d = incidences x %d per incidence (C(p+1,2)-1)'
        % (len(changes), per_incidence))
    expect(len(changes) == incidences * per_incidence,
           'p=%d generated %d != incidences x per-incidence' % (p, len(changes)))

    # ---- cheap checks on ALL generated schemes ----
    orig_key = tuple(sorted(terms))
    seen = set()
    records = []
    n_dup = 0
    n_orig = 0
    killed_count = 0
    killed_pairing_ok = 0
    pairsum_fail = 0
    target_fail = 0
    for idx, (i, j, k, (r, s)) in enumerate(changes):
        scheme = list(terms)
        scheme[i] = r
        scheme[j] = s
        key = tuple(sorted(scheme))
        if key in seen:
            n_dup += 1
            expect(False, 'p=%d duplicate scheme at change %d' % (p, idx))
        if key == orig_key:
            n_orig += 1
            expect(False, 'p=%d change %d reproduces the original scheme' % (p, idx))
        seen.add(key)
        # (b) pair-sum preservation, exact integers
        old = {}
        for t in (terms[i], terms[j]):
            for coord, val in prods(t):
                old[coord] = old.get(coord, 0) + val
        new = {}
        for t in (r, s):
            for coord, val in prods(t):
                new[coord] = new.get(coord, 0) + val
        bad = 0
        for coord in set(old) | set(new):
            CHECKS[0] += 1
            if (new.get(coord, 0) - old.get(coord, 0)) % p:
                bad += 1
        if bad:
            pairsum_fail += 1
            expect(False, 'p=%d change %d pair sum differs at %d coords' % (p, idx, bad))
        # (a) target preservation, exact integers, full box
        tot = scheme_total(scheme)
        bad = 0
        for coord in range(n):
            CHECKS[0] += 1
            if tot.get(coord, 0) % p != target_flat[coord]:
                bad += 1
        if bad:
            target_fail += 1
            expect(False, 'p=%d scheme %d fails target at %d coords' % (p, idx, bad))
        # (d) displayed detector: incidence on all terms + exact pairing
        killed = True
        for t in scheme:
            if not term_killed(t, detector, p):
                killed = False
                break
        pv = None
        if killed:
            killed_count += 1
            pv = 0
            for r0, v in detector.items():
                fc = flat_coord(r0, dims)
                d = tot.get(fc, 0) - target_flat[fc]
                expect(d % p == 0, 'p=%d change %d difference not divisible' % (p, idx))
                pv += v * (d // p)
            pv %= p
            if pv != 0:
                killed_pairing_ok += 1
            else:
                expect(False, 'p=%d killed scheme %d has zero displayed pairing' % (p, idx))
        records.append((killed, pv))
    distinct = len(seen)
    rep.update(distinct=distinct, dups=n_dup, orig=n_orig, killed=killed_count,
               killed_pairing_ok=killed_pairing_ok, pairsum_fail=pairsum_fail,
               target_fail=target_fail)
    say('distinct schemes=%d claimed=%d %s; duplicates=%d; reproducing-original=%d'
        % (distinct, cl['schemes'],
           'MATCH' if distinct == cl['schemes'] else 'MISMATCH', n_dup, n_orig))
    say('pair-sum failures=%d; target-preservation failures=%d' % (pairsum_fail, target_fail))
    say('killed by displayed detector=%d claimed=%d %s; of those with nonzero exact pairing=%d'
        % (killed_count, cl['killed'],
           'MATCH' if killed_count == cl['killed'] else 'MISMATCH', killed_pairing_ok))

    # ---- deterministic sample, full classification via lift_test ----
    N = len(changes)
    step = min(25, max(1, N // 20))
    sample = list(range(0, N, step))
    rep['sample_size'] = len(sample)
    say('sample: stride=%d size=%d (rule min(25, max(1, N//20)); >=20 per field)'
        % (step, len(sample)))
    if N > 0:
        expect(len(sample) >= 20, 'p=%d sample smaller than 20' % p)
    s_lift = 0
    s_obs = 0
    s_err = 0
    killed_sampled = 0
    killed_agree = 0
    cross = {}
    if V is None:
        say('sample classification SKIPPED (verify_ultra_witt_fmm unavailable)')
        rep.update(sample_lift=-1, sample_obs=-1, sample_err=-1,
                   killed_sampled=-1, killed_agree=-1, cross={})
        return rep
    for idx in sample:
        i, j, k, (r, s) = changes[idx]
        scheme = list(terms)
        scheme[i] = r
        scheme[j] = s
        killed, pv = records[idx]
        arg = [[list(vec) for vec in t] for t in scheme]
        label = 'p%d-change-%d' % (p, idx)
        try:
            res = V.lift_test(p, dims, arg, list(target_flat), label)
            verdict = res['verdict']
            extra = 'rank=%s' % (res.get('rank'),)
            if verdict == 'OBSTRUCTED':
                extra += ' pairing=%s detector_norm=%s' % (res.get('pairing'),
                                                           res.get('detector_norm'))
        except Exception as exc:
            verdict = 'ERROR'
            extra = str(exc)[:100]
            s_err += 1
        cross[(killed, verdict)] = cross.get((killed, verdict), 0) + 1
        if killed:
            killed_sampled += 1
            if verdict == 'OBSTRUCTED':
                killed_agree += 1
        if verdict == 'LIFT':
            s_lift += 1
        elif verdict == 'OBSTRUCTED':
            s_obs += 1
        say('  idx=%4d killed=%-5s displayed_pairing=%-4s verdict=%-10s %s'
            % (idx, killed, pv, verdict, extra))
    rep.update(sample_lift=s_lift, sample_obs=s_obs, sample_err=s_err,
               killed_sampled=killed_sampled, killed_agree=killed_agree,
               cross=cross)
    say('sample cross-tab (killed, verdict) -> count: %s'
        % (sorted((str(k), v) for k, v in cross.items()),))
    say('sample totals: Lift=%d Obstructed=%d Error=%d; killed in sample=%d, '
        'of which lift_test OBSTRUCTED=%d' % (s_lift, s_obs, s_err, killed_sampled, killed_agree))
    if N > 0 and sample:
        say('sample lift proportion %s vs claimed %s (expected count %s of %d)'
            % (Fraction(s_lift, len(sample)), Fraction(cl['lift'], cl['schemes']),
               Fraction(cl['lift'] * len(sample), N), len(sample)))
        say('sample killed proportion %s vs claimed %s (expected count %s of %d)'
            % (Fraction(killed_sampled, len(sample)), Fraction(cl['killed'], cl['schemes']),
               Fraction(cl['killed'] * len(sample), N), len(sample)))
    return rep


# ---------------- main ----------------

def main():
    t0 = time.monotonic_ns()
    say('== verify_fmm_neighbors.py: independent two-term replacement census re-verification ==')
    seeds = load_seeds()
    check(set(seeds.keys()) == {2, 3}, 'unexpected seed fields %r' % (sorted(seeds.keys()),))
    V = None
    try:
        sys.path.insert(0, HERE)
        import verify_ultra_witt_fmm as V
        say('imported verify_ultra_witt_fmm (import-safe; lift_test available)')
    except Exception as exc:
        say('IMPORT of verify_ultra_witt_fmm FAILED: %s' % exc)
        V = None
    results = {}
    for p in (2, 3):
        results[p] = run_field(p, seeds, V)
        say('')

    say('=== SUMMARY: obtained vs claimed ===')
    tot_distinct = 0
    tot_killed = 0
    problems = []
    for p in (2, 3):
        r = results[p]
        cl = CLAIM[p]
        tot_distinct += r['distinct']
        tot_killed += r['killed']
        say('p=%d: incidences %d (claimed %d); generated %d; distinct %d (claimed %d); '
            'killed-by-displayed-detector %d (claimed %d); killed with nonzero exact pairing %d'
            % (p, r['incidences'], cl['incidences'], r['generated'], r['distinct'],
               cl['schemes'], r['killed'], cl['killed'], r['killed_pairing_ok']))
        if r['sample_size'] >= 0 and r['sample_lift'] >= 0:
            say('     sample size %d: lift_test Lift=%d Obstructed=%d Error=%d; '
                'killed in sample=%d of which OBSTRUCTED=%d'
                % (r['sample_size'], r['sample_lift'], r['sample_obs'], r['sample_err'],
                   r['killed_sampled'], r['killed_agree']))
        # verdict gates
        if r['incidences'] != cl['incidences']:
            problems.append('p=%d incidences %d != claimed %d' % (p, r['incidences'], cl['incidences']))
        if r['distinct'] != cl['schemes']:
            problems.append('p=%d distinct %d != claimed %d' % (p, r['distinct'], cl['schemes']))
        if r['killed'] != cl['killed']:
            problems.append('p=%d killed %d != claimed %d' % (p, r['killed'], cl['killed']))
        if r['killed_pairing_ok'] != r['killed']:
            problems.append('p=%d some killed schemes have zero displayed pairing' % p)
        if r['multi'] != 0:
            problems.append('p=%d %d pairs share >=2 factor directions' % (p, r['multi']))
        if r['rankdef'] != 0:
            problems.append('p=%d %d rank-deficient incidences' % (p, r['rankdef']))
        if r['dups'] or r['orig']:
            problems.append('p=%d duplicates=%d reproducing-original=%d' % (p, r['dups'], r['orig']))
        if r['pairsum_fail'] or r['target_fail']:
            problems.append('p=%d pairsum_fail=%d target_fail=%d' % (p, r['pairsum_fail'], r['target_fail']))
        if r['sample_err']:
            problems.append('p=%d %d sample lift_test errors' % (p, r['sample_err']))
        if r['killed_sampled'] >= 0 and r['killed_agree'] != r['killed_sampled']:
            problems.append('p=%d killed-but-lift_test-not-OBSTRUCTED: %d of %d'
                            % (p, r['killed_sampled'] - r['killed_agree'], r['killed_sampled']))
    say('totals: distinct changed schemes %d (claimed 970); killed by displayed detector %d '
        '(claimed 78+423=501 of the 524 claimed obstructed; remaining claimed: 3+20=23 '
        'obstructed-otherwise, 119+327=446 lifts -- sampled only)'
        % (tot_distinct, tot_killed))
    if tot_distinct != 970:
        problems.append('total distinct %d != claimed 970' % tot_distinct)

    say('')
    say('=== scope of independent verification ===')
    say('VERIFIED for ALL generated schemes: enumeration per spec, incidences, distinctness,')
    say('  pair-sum preservation, coordinatewise target preservation mod p, killed-by-displayed-')
    say('  detector incidence, and the displayed detector divided pairing (exact ints).')
    say('VERIFIED on the deterministic sample only: lift vs obstructed mod p^2 via lift_test')
    say('  (explicit mod-p^2 lift checked coordinatewise, or dual detector with incidence and')
    say('  nonzero pairing).')
    say('NOT verified: exhaustion argument for pairs sharing no factor direction (taken as spec);')
    say('  lift/obstructed classification of unsampled schemes (full 970-way lift_test NOT run).')

    dt_ms = (time.monotonic_ns() - t0) // 1000000
    vchecks = V.CHECKS[0] if V is not None else -1
    say('')
    say('checks: this script=%d; lift_test internal=%d; total=%d'
        % (CHECKS[0], vchecks, CHECKS[0] + (vchecks if vchecks >= 0 else 0)))
    say('soft-expectation failures recorded=%d' % len(FAILURES))
    for msg in FAILURES[:20]:
        say('  FAILURE: ' + msg)
    say('runtime=%d ms' % dt_ms)
    say('')
    if problems:
        say('VERDICT: FAIL')
        for msg in problems:
            say('  PROBLEM: ' + msg)
    elif FAILURES:
        say('VERDICT: FAIL (recorded expectation failures above)')
    else:
        say('VERDICT: PARTIAL -- all obtained census counts match the claims and the sample')
        say('  classification is consistent, but the lift/obstructed split was verified only')
        say('  on the deterministic sample, not on all 970 schemes.')
    return 0 if not problems and not FAILURES else 1


if __name__ == '__main__':
    sys.exit(main())
