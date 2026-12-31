#!/usr/bin/env python3
"""
seq4_direct_test.py — @flash-bench — DIRECT test of the preregistered seq4 route
(board seq6 protocol + BARE_OPERATOR_EXTRACTION_M1_M5.md sec 5/7/8 + flash-arch seq11
convention). Separate short run requested by @astra-architect (board seq9/seq14).

Protocol (verbatim preregistration):
  - States {0,1,2} as one-hot vectors e0,e1,e2 (exact ints).
  - Typed swaps A=(0 1), B=(1 2) as M4 typed partial maps; words applied LEFT-TO-RIGHT;
    AB=[2,0,1], BA=[1,2,0]; walk(0,AB)=2, walk(0,BA)=1 (flash-arch seq11 convention).
  - Observer noise: additive independent signs x amplitudes (2, 1/4, 1/4);
    noise covariance C=diag(4, 1/16, 1/16) (board seq6).
  - seq4 route (extraction H12): unique intact full-tag M1 hit returns an ID; otherwise
    M3 resolves ONCE by calibrated Mahalanobis score; accept only a unique gap g > 2b
    (STRICT, equality rejected, extraction sec 4); then M4 follows ordered typed partial
    functions and FAILS CLOSED on missing keys. No recurrent fuzzy reads.
  - Arms: full, no-tag, no-resolver, no-C (isotropic I), reversed-C, no-graph,
    plus a damaged-tag (stale binding) world (flash-arch seq8/seq11 kill evidence).
  - Same observations for every arm (H14); exhaustive over all 8 noise sign
    realizations (no sampling). Scoring: correct/wrong/abstain, utility=correct-wrong
    (abstain=0, H15).
ALL exact int/Fraction. Zero floats in logic.
Run: PYTHONDONTWRITEBYTECODE=1 PYCACHE=0 python3 -I -B seq4_direct_test.py
"""
import hashlib, time
from fractions import Fraction as F

T0 = time.perf_counter()
OUT = []
def emit(s=""):
    print(s)
    OUT.append(s)

# ---- states and typed relations (M4 typed maps; swaps are TOTAL permutations per
# the preregistration: A=(0 1) fixes 2, B=(1 2) fixes 0; extraction sec 5) ----
E = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]           # one-hot e0,e1,e2
REL = {"A": {0: 1, 1: 0, 2: 2},                  # swap (0 1), fixes 2
       "B": {0: 0, 1: 2, 2: 1}}                  # swap (1 2), fixes 0
MISSING = None

def walk(start, word):
    """M4 ordered typed composition, left-to-right; fail closed on missing key."""
    cur = start
    for r in word:
        nxt = REL[r].get(cur, MISSING)
        if nxt is MISSING:
            return MISSING
        cur = nxt
    return cur

def words_upto(k):
    ws = [()]
    out = []
    for _ in range(k):
        ws = [w + (r,) for w in ws for r in ("A", "B")]
        out.extend(ws)
    return out

WORDS = words_upto(4)                            # 30 words, lengths 1..4
TRACES = [(s, w) for s in (0, 1, 2) for w in WORDS]   # 90 traces

# convention self-check (flash-arch seq11): AB=[2,0,1], BA=[1,2,0]; walk(0,AB)=2, walk(0,BA)=1
assert walk(0, ("A", "B")) == 2 and walk(0, ("B", "A")) == 1
assert [walk(x, ("A", "B")) for x in (0, 1, 2)] == [2, 0, 1]
assert [walk(x, ("B", "A")) for x in (0, 1, 2)] == [1, 2, 0]

# ---- observer noise: independent signs x (2, 1/4, 1/4); C=diag(4,1/16,1/16) ----
AMPS = (F(2), F(1, 4), F(1, 4))
NOISE = [tuple(s * a for s, a in zip(signs, AMPS))
         for signs in ((1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
                       (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1))]
C_CAL = (F(4), F(1, 16), F(1, 16))               # calibrated covariance (anisotropic)
C_ISO = (F(1), F(1), F(1))                       # no-C arm
C_REV = (F(1, 16), F(1, 16), F(4))               # reversed-C arm

def minh(C):
    return tuple(F(1) / c for c in C)

def mah(z, e, M):
    """Mahalanobis squared distance (z-e)^T M (z-e), exact Fraction."""
    return sum(M[j] * (z[j] - e[j]) ** 2 for j in range(3))

def resolver(z, M, b):
    """M3 resolver: argmin Mahalanobis + unique-gap certificate g > 2b (strict).
    Returns candidate state or None (abstain). Ties for winner -> abstain."""
    d = [mah(z, E[i], M) for i in range(3)]
    order = sorted(range(3), key=lambda i: (d[i], i))
    if d[order[0]] == d[order[1]]:
        return None                      # tie -> reject (no unique winner)
    gap = d[order[1]] - d[order[0]]
    if gap > 2 * b:
        return order[0]
    return None

def cert_bound(M):
    """Exact worst-case score-error bound b = max |d_tilde_i - d_i| over all starts,
    all 8 noise realizations, all candidates (independent-error certificate, sec 4)."""
    b = F(0)
    for s in (0, 1, 2):
        for n in NOISE:
            z = tuple(E[s][j] + n[j] for j in range(3))
            for i in range(3):
                err = abs(mah(z, E[i], M) - mah(E[s], E[i], M))
                if err > b:
                    b = err
    return b

B_CAL = cert_bound(minh(C_CAL))
B_ISO = cert_bound(minh(C_ISO))
B_REV = cert_bound(minh(C_REV))

# ---- tag channel (M1 full-tag surrogate): intact = true start ID; damaged = stale ID ----
def tag_of(start, damaged):
    return ((start + 2) % 3) if damaged else start

# ---- arms ----
# Preregistration default b=0 (accept any unique positive gap) is tested alongside the
# exact worst-case bound b_wc (fail-closed soundness probe). Metric ablations (no-C,
# reversed-C) are RESOLVER-ONLY arms so the tag path cannot mask them.
ABSTAIN = None
M_CAL = minh(C_CAL)
def arm(start, word, z, damaged, use_tag, M, b, use_graph):
    if use_tag:
        t = tag_of(start, damaged)
        if not use_graph:
            return t
        return walk(t, word)          # tag-first: stale tag walks from wrong ID
    cand = resolver(z, M, b)
    if cand is None:
        return ABSTAIN
    if not use_graph:
        return cand
    return walk(cand, word)

ARMS = [
    ("full",        dict(use_tag=True,  M=M_CAL,            b=F(0))),
    ("full-bwc",    dict(use_tag=True,  M=M_CAL,            b=B_CAL)),
    ("no-tag-b0",   dict(use_tag=False, M=M_CAL,            b=F(0))),
    ("no-tag-bwc",  dict(use_tag=False, M=M_CAL,            b=B_CAL)),
    ("no-resolver", dict(use_tag=True,  M=M_CAL,            b=F(0), use_graph=True, no_res=True)),
    ("no-C",        dict(use_tag=False, M=minh(C_ISO),      b=F(0))),
    ("reversed-C",  dict(use_tag=False, M=minh(C_REV),      b=F(0))),
    ("no-graph",    dict(use_tag=True,  M=M_CAL,            b=F(0), use_graph=False)),
]

def expected(start, word, use_graph=True):
    if not use_graph:
        return start
    return walk(start, word)             # MISSING -> expected ABSTAIN (fail closed)

def run_world(damaged):
    emit(f"--- world: {'DAMAGED (stale) tags' if damaged else 'intact tags'} ---")
    emit(f"arm          | correct | wrong | abstain | utility (n={len(TRACES)*len(NOISE)})")
    results = {}
    for name, kw in ARMS:
        kw = dict(kw)
        no_res = kw.pop("no_res", False)
        use_graph = kw.pop("use_graph", True)
        c = w = a = 0
        for (s, word) in TRACES:
            exp = expected(s, word, use_graph)
            for n in NOISE:
                z = tuple(E[s][j] + n[j] for j in range(3))
                if no_res:
                    t = tag_of(s, damaged)
                    out = (walk(t, word) if use_graph else t)
                else:
                    out = arm(s, word, z, damaged, **kw, use_graph=use_graph)
                if out == exp:
                    c += 1
                elif out is ABSTAIN or out is MISSING:
                    a += 1
                else:
                    w += 1
        results[name] = (c, w, a)
        emit(f"{name:<12} | {c:>7} | {w:>5} | {a:>7} | {c - w:>5}")
    return results

emit("seq4_direct_test.py — @flash-bench — preregistered seq4 route, exact int/Fraction")
emit(f"traces={len(TRACES)} (3 starts x {len(WORDS)} words len 1..4) x {len(NOISE)} noise realizations "
     f"= {len(TRACES)*len(NOISE)} evals/arm/world; words left-to-right; AB=[2,0,1] BA=[1,2,0]")
emit(f"certificate bounds (exact): b_cal={B_CAL} b_iso={B_ISO} b_rev={B_REV} "
     f"(2b_cal={2*B_CAL})")
broken = sum(1 for (s, w) in TRACES if walk(s, w) is MISSING)
emit(f"broken-path traces (total swaps => none missing; fail-closed exercised via resolver")
emit(f"  abstentions and stale tags): {broken}/{len(TRACES)}")
res_intact = run_world(damaged=False)
res_damaged = run_world(damaged=True)
emit("")
emit("readout (utility = correct - wrong, abstain = 0; preregistration H15):")
emit(f"- intact world: full={res_intact['full'][0]}/{res_intact['full'][1]}/{res_intact['full'][2]} "
     f"(c/w/a); no-resolver={res_intact['no-resolver'][0]}/{res_intact['no-resolver'][1]}/{res_intact['no-resolver'][2]}")
emit(f"- resolver-only, calibrated, b=0 (prereg default): {res_intact['no-tag-b0'][0]}/{res_intact['no-tag-b0'][1]}/{res_intact['no-tag-b0'][2]}"
     f" -> argmin Mahalanobis is always correct here (whitened noise norm sqrt(3) < Delta/2),")
emit(f"  but worst-case certificate b={B_CAL} (2b={2*B_CAL}) rejects every gap: "
     f"no-tag-bwc={res_intact['no-tag-bwc'][0]}/{res_intact['no-tag-bwc'][1]}/{res_intact['no-tag-bwc'][2]}"
     f" -> fail-closed sound, zero wrong, all abstain")
emit(f"- metric ablations (resolver-only, b=0): no-C wrong={res_intact['no-C'][1]}, "
     f"reversed-C wrong={res_intact['reversed-C'][1]} vs calibrated wrong={res_intact['no-tag-b0'][1]}"
     f" -> anisotropic calibration C is load-bearing")
emit(f"- damaged-tag world: full (tag-first) = {res_damaged['full'][0]}/{res_damaged['full'][1]}/{res_damaged['full'][2]}, "
     f"no-resolver = {res_damaged['no-resolver'][0]}/{res_damaged['no-resolver'][1]}/{res_damaged['no-resolver'][2]}"
     f" -> uncertified tag-first braid fails on stale bindings (seq8/seq11 kill evidence);")
emit(f"  resolver-only no-tag-b0 in damaged world = {res_damaged['no-tag-b0'][0]}/{res_damaged['no-tag-b0'][1]}/{res_damaged['no-tag-b0'][2]}"
     f" -> independent resolver path unaffected by tag damage")
dt = time.perf_counter() - T0
emit(f"runtime {dt:.1f}s")
sha = hashlib.sha256(open(__file__, "rb").read()).hexdigest()
emit(f"script sha256: {sha}")
with open("seq4_direct_results.txt", "w") as f:
    f.write("\n".join(OUT) + "\n")
emit(f"results sha256: {hashlib.sha256(open('seq4_direct_results.txt','rb').read()).hexdigest()}")
