#!/usr/bin/env python3
"""LPI-285 controlled benchmark: 9 solvers x 4 suites x 20 paired seeds, equal evaluation budget.

  python3 -I -B bench_verge_bees_aco.py            full run, writes BENCH_RESULTS_LPI285.json
  python3 -I -B bench_verge_bees_aco.py --pilot    disjoint pilot seeds 1000.. (hardness + baseline tuning)

PRE-SPECIFIED (before any held-out seed was run)
  score    solved: evaluations used;  unsolved: B + max(1, floor(B * min(d_best, d_ref) / d_ref))
           d_ref = median defect of 200 uniform points of that instance.  Lower is better.
  test     exact two-sided paired sign-flip test on score differences, ALL 2^20 sign vectors
           enumerated by integer convolution, so B+1 = 2^20 and p = k / 2^20 exactly.
  family 1 (Holm, m=40)  full vs each of the 8 other solvers, and bees_canonical vs its two
           ablations, on each of 4 suites
  family 2 (Holm, m=20)  full vs 4 braid-internal ablations and vs restarting MMAS, 4 suites
  verdict  a component is DESTRUCTIVE_INTERFERENCE iff with-component is significantly worse
           (Holm p < 1/20) on any suite; else SURVIVES_HOLM iff significantly better on at least
           one of A-C; else DECORATIVE_KILL.
  tuning   on pilot seeds 1000-1009 only, for the BASELINES (lowest pilot median, ties: more
           solved, then default).  The braid inherits stlim / rho and gets no tuning of its own.
  bridge   implementation behaviour on the Theorem 2 family G(K,s): descriptive, untested.
"""
from fractions import Fraction as Q
from hashlib import sha256
from multiprocessing import Pool
import importlib.util
import json
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("lpi285_proto", os.path.join(HERE, "verge_bees_aco_proto.py"))
V = importlib.util.module_from_spec(spec)
sys.modules["lpi285_proto"] = V
spec.loader.exec_module(V)
need = V.need

SEEDS = 20
BUDGET = {"A": 4000, "B": 4000, "C": 4000, "D": 4000}
TUNED = {"A": dict(stlim=10, rho=0.1, mu=0.03), "B": dict(stlim=20, rho=0.1, mu=0.3),
         "C": dict(stlim=40, rho=0.03, mu=0.3), "D": dict(stlim=40, rho=0.03, mu=0.3)}
BRIDGE = {"T(K=1,s=24)": (1, 24), "T(K=16,s=8)": (16, 8)}
BRIDGE_BUDGET = 6000
MAKE = {
    "A": lambda s: V.SOSRounding(s),
    "B": lambda s: V.SyzygyPivot(s),
    "C": lambda s: V.SchurQuotient(s),
    "D": lambda s: V.ScrambledNull(s),
}


def job(a):
    suite, solver, seed, budget, prm, make = a
    P = MAKE[suite](seed) if make is None else V.TrapBlocks(seed, *make)
    rr = random.Random(V.seed_int("ref", suite, seed))
    ref = sorted(P.evaluate(tuple(rr.randrange(q) for q in P.q))[0] for _ in range(200))[100]
    t0 = time.perf_counter()
    r = V.solve(P, solver, budget, V.seed_int(suite, solver, seed), prm)
    wall = time.perf_counter()-t0
    if r.hit is not None:
        need(V.gate(P, r.cert), "certificate failed re-verification")
        score = r.hit
    else:
        score = budget + max(1, budget*min(r.best, ref)//ref)
    return dict(suite=suite, solver=solver, seed=seed, score=score, hit=r.hit, best=r.best, ref=ref,
                used=r.used, distinct=len(r.memo), refused=r.blocked, wall=wall)


def tail_count(low, W):
    b = low.to_bytes((low.bit_length()+7)//8 or 1, "little")
    step = W//8
    return sum(int.from_bytes(b[i:i+step], "little") for i in range(0, len(b), step))


def sign_flip_p(diffs):
    """Exact two-sided paired sign-flip p-value via prod (1 + x^|d|), packed in one big int."""
    a = [abs(d) for d in diffs if d]
    if not a:
        return Q(1)
    obs, tot, W = abs(sum(diffs)), sum(a), 32
    if obs == 0:
        return Q(1)
    poly = 1
    for d in a:
        poly += poly << (d*W)
    lo = (tot-obs)//2
    return min(Q(1), Q(2*tail_count(poly & ((1 << ((lo+1)*W))-1), W), 2**len(a)))


def holm(ps):
    order = sorted(range(len(ps)), key=lambda i: ps[i])
    out, run = [None]*len(ps), Q(0)
    for r, i in enumerate(order):
        run = max(run, min(Q(1), (len(ps)-r)*ps[i]))
        out[i] = run
    return out


def med(v):
    v = sorted(v)
    n = len(v)
    return Q(v[(n-1)//2]+v[n//2], 2)


def pilot():
    S = range(1000, 1010)
    grid = []
    for su in "ABC":
        for name in V.SOLVERS:
            grid.append((su, name, None))
        for st in (5, 20, 40):
            grid.append((su, "bees_canonical", {"stlim": st}))
        for rho in (0.03, 0.3):
            grid.append((su, "aco_mmas_hcf", {"rho": rho}))
        for mu in (0.03, 0.3):
            grid.append((su, "aco_physarum", {"mu": mu}))
    jobs = [(su, n, s, BUDGET[su], pr, None) for su, n, pr in grid for s in S]
    with Pool() as pool:
        res = pool.map(job, jobs, chunksize=1)
    for g, (su, n, pr) in enumerate(grid):
        r = res[g*10:g*10+10]
        print(su, f"{n:26s}", f"{str(pr or ''):16s}", "solved", sum(x["hit"] is not None for x in r), "/10  median",
              float(med([x["score"] for x in r])), " best", [x["best"] for x in r], f"{sum(x['wall'] for x in r):.1f}s")


FULL = "verge_bee_aco_full"
FAM1 = [(FULL, o) for o in V.SOLVERS if o != FULL] + [("bees_canonical", "bees_no_abandon"),
                                                     ("bees_canonical", "bees_no_shrink")]
FAM2 = [(FULL, o) for o in V.SUPPLEMENT]
COMPONENTS = {
    "site_abandonment (in pure Bees)": (1, "bees_canonical", "bees_no_abandon"),
    "neighbourhood_shrink (in pure Bees)": (1, "bees_canonical", "bees_no_shrink"),
    "anti_pheromone + archive (in braid)": (1, FULL, "verge_bee_aco_no_antipher"),
    "component_pheromone (in braid)": (2, FULL, "braid_no_pheromone"),
    "exact_oracle_coupling (in braid)": (2, FULL, "braid_no_oracle_coupling"),
    "site_abandonment (in braid)": (2, FULL, "braid_no_abandon"),
    "neighbourhood_shrink (in braid)": (2, FULL, "braid_no_shrink"),
}
ALPHA = Q(1, 20)


def family(pairs, score):
    rows = []
    for su in "ABCD":
        for a, b in pairs:
            d = [x-y for x, y in zip(score[su, a], score[su, b])]
            rows.append(dict(suite=su, a=a, b=b, p=sign_flip_p(d), wins=sum(v < 0 for v in d),
                             losses=sum(v > 0 for v in d), mean_diff=Q(sum(d), len(d))))
    for r, h in zip(rows, holm([r["p"] for r in rows])):
        r["holm"] = h
        r["call"] = "ns" if h >= ALPHA else ("a_better" if r["mean_diff"] < 0 else "a_worse")
        r["dominance"] = Q(r["wins"]-r["losses"], SEEDS)
    return rows


def main():
    rng = random.Random(0)          # validate the convolution against brute force
    for _ in range(30):
        d = [rng.randint(-9, 9) for _ in range(8)]
        tail = sum(abs(sum(v if m >> i & 1 else -v for i, v in enumerate(d))) >= abs(sum(d)) for m in range(256))
        need(sign_flip_p(d) == Q(tail, 256), "sign-flip convolution")
    names = list(V.SOLVERS) + list(V.SUPPLEMENT)
    jobs = [(su, n, s, BUDGET[su], TUNED[su], None) for su in "BADC" for n in names for s in range(SEEDS)]
    jobs += [(t, n, s, BRIDGE_BUDGET, None, mk) for t, mk in BRIDGE.items() for n in names for s in range(SEEDS)]
    t0 = time.perf_counter()
    with Pool() as pool:
        res = pool.map(job, jobs, chunksize=2)
    total = time.perf_counter()-t0
    score, cell = {}, {}
    for r in res:
        score.setdefault((r["suite"], r["solver"]), []).append(r["score"])
        cell.setdefault((r["suite"], r["solver"]), []).append(r)
    table, wall = {}, {}
    for (su, n), rs in cell.items():
        table.setdefault(su, {})[n] = dict(
            solved=sum(r["hit"] is not None for r in rs), median_score=str(med([r["score"] for r in rs])),
            mean_score=str(Q(sum(r["score"] for r in rs), SEEDS)), median_best_defect=str(med([r["best"] for r in rs])),
            distinct_fraction=str(Q(sum(r["distinct"] for r in rs), sum(r["used"] for r in rs))),
            scores=[r["score"] for r in rs], best=[r["best"] for r in rs])
        wall.setdefault(su, {})[n] = round(sum(r["wall"] for r in rs)/SEEDS, 4)
    f1, f2 = family(FAM1, score), family(FAM2, score)
    look = {(1, r["suite"], r["a"], r["b"]): r for r in f1}
    look.update({(2, r["suite"], r["a"], r["b"]): r for r in f2})
    comp = {}
    for c, (f, a, b) in COMPONENTS.items():
        calls = {su: look[f, su, a, b] for su in "ABCD"}
        worse = [su for su in "ABCD" if calls[su]["call"] == "a_worse"]
        better = [su for su in "ABC" if calls[su]["call"] == "a_better"]
        comp[c] = dict(verdict="DESTRUCTIVE_INTERFERENCE" if worse else "SURVIVES_HOLM" if better
                       else "DECORATIVE_KILL", better_on=better, worse_on=worse,
                       holm={su: str(calls[su]["holm"]) for su in "ABCD"},
                       wins_losses={su: [calls[su]["wins"], calls[su]["losses"]] for su in "ABCD"})
    vs = {o: {su: look[1, su, FULL, o]["call"] for su in "ABCD"} for o in V.SOLVERS if o != FULL}
    concl = dict(
        full_strictly_dominates_on_A_to_C=all(v[su] == "a_better" for v in vs.values() for su in "ABC"),
        full_beats_both_parents_on={su: all(vs[o][su] == "a_better" for o in ("aco_mmas_hcf", "bees_canonical"))
                                    for su in "ABC"},
        full_never_worse_than_any=not any(c == "a_worse" for v in vs.values() for c in v.values()),
        null_suite_significant=[f"{r['a']} vs {r['b']}: {r['call']}" for r in f1+f2
                                if r["suite"] == "D" and r["call"] != "ns"],
        guidance_claims_refused_by_gate=sum(r["refused"] for r in res))

    def ser(rows):
        return [{k: str(v) if isinstance(v, Q) else v for k, v in r.items()} for r in rows]
    det = dict(seeds=SEEDS, budget=BUDGET, bridge_budget=BRIDGE_BUDGET, tuned=TUNED, defaults=V.PRM,
               table=table, family1=ser(f1), family2=ser(f2), components=comp, full_vs=vs, conclusion=concl)
    blob = json.dumps(det, sort_keys=True).encode()
    out = dict(deterministic=det, deterministic_sha256=sha256(blob).hexdigest(),
               mean_wall_seconds_per_run=wall)
    if "--no-write" not in sys.argv:
        with open(os.path.join(HERE, "BENCH_RESULTS_LPI285.json"), "w") as fh:
            json.dump(out, fh, indent=1, sort_keys=True)
            fh.write("\n")

    for su in list("ABCD")+list(BRIDGE):
        print(f"== {su}   solved/{SEEDS}  median score  median best defect  distinct evals")
        for n in names:
            t = table[su][n]
            print(f"  {n:26s} {t['solved']:3d}  {float(Q(t['median_score'])):8.1f}  {float(Q(t['median_best_defect'])):8.1f}"
                  f"  {float(Q(t['distinct_fraction'])):.3f}")
    for i, f in ((1, f1), (2, f2)):
        print(f"== Holm family {i} (m={len(f)}), exact 2^{SEEDS} sign flips")
        for r in f:
            print(f"  {r['suite']} {r['a']:19s} vs {r['b']:26s} W-L {r['wins']:2d}-{r['losses']:2d}"
                  f"  p={float(r['p']):.2e} holm={float(r['holm']):.2e} {r['call']}")
    print("== components")
    for c, v in comp.items():
        print(f"  {c:38s} {v['verdict']:25s} better={v['better_on']} worse={v['worse_on']}")
    print("== conclusion", json.dumps(concl, sort_keys=True))
    print("deterministic sha256", out["deterministic_sha256"])
    print(f"wall {total:.1f}s", file=sys.stderr)


if __name__ == "__main__":
    pilot() if sys.argv[1:] == ["--pilot"] else main()
