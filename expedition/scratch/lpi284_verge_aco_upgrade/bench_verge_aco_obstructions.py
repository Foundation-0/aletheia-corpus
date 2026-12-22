#!/usr/bin/env python3
"""LPI-284B-R2: 20-seed, equal-budget ablation benchmark for verge_aco_proto.

stdout is deterministic (used for 3-mode R4 parity). Wall-clock goes only to the JSON (--write).
"""
from fractions import Fraction as Q
from pathlib import Path
import hashlib
import importlib.util
import json
import multiprocessing as mp
import sys
import time

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("verge_aco_proto", HERE / "verge_aco_proto.py")
P = importlib.util.module_from_spec(spec)
spec.loader.exec_module(P)

SEEDS = range(20)
SUITES = {"S1_proof_dag": ["dag4", "dag6", "dag8"], "S2_ldl_support": ["ldl"], "S3_rref_syzygy": ["rref"],
          "S4a_scrambled_null": ["x_dag4", "x_dag6", "x_ldl", "x_rref"],
          "S4b_hub_success": ["hub4", "hub6", "hub8"]}
ARMS = {**P.SOLVERS, **P.AUX}
FULL = "verge_aco_full"
ABLATION = {"orbit_antipheromone": "verge_aco_no_antipher",
            "leverage_electrical_flow": "verge_aco_no_leverage",
            "hcf_mirror_ascent": "aux_no_hcf", "acs_local_evap": "aux_no_acs"}
CAL_REPS = 400


def build(name, seed):
    base = name.removeprefix("x_")
    rng = P.rng_for("instance", base, seed)            # scrambled twins reuse the same instance
    if base.startswith("dag"):
        layers = P.gen_dag(rng, int(base[3:]))
    elif base.startswith("hub"):
        layers = P.gen_dag(rng, int(base[3:]), hub_success=True)
    else:
        layers = P.gen_pencils(rng) if base == "ldl" else P.gen_syzygy(rng)
    return P.scramble(P.rng_for("scramble", base, seed), layers) if name != base else layers


def run_seed(seed):
    rows = []
    for insts in SUITES.values():
        for name in insts:
            layers = build(name, seed)
            budget = sum(L.n for L in layers)
            for L in layers:                           # warm the shared oracle memo
                for c in range(L.n):
                    L.evaluate(c)
            for arm, cfg in ARMS.items():
                r = P.solve(layers, budget, P.rng_for("run", seed, name, arm), **cfg)
                accepted = P.firewall(layers, r["certs"])
                P.require(accepted == r["solved"], "firewall and solver disagree")
                rows.append((name, seed, arm, r["evals"], r["solved"], budget, r["policy_ns"]))
            if name == "ldl":                          # how trivial is S2 for a Rayleigh-sorted search?
                hit = sum(L.evaluate(max(range(L.n), key=L.rayleigh))[0] for L in layers)
                rows.append(("ldl_rayleigh_first", seed, "ref", hit, True, len(layers), 0))
    return rows


def overhead(name):
    """Microseconds per candidate: orbit-key and port construction versus the exact oracle."""
    n = tb = to = 0
    for seed in range(5):
        for L in build(name, seed):
            t0 = time.perf_counter_ns()
            if name == "ldl":
                F = P.PencilLayer(L.A, L.C, L.scale)
            elif name == "rref":
                F = P.SyzygyLayer(L.cols)
            else:
                F = P.ProofDagLayer(L.m, L.coef, list(range(L.m + 2)), L.hub)
            t1 = time.perf_counter_ns()
            for c in range(F.n):
                F.evaluate(c)
            n, tb, to = n + F.n, tb + t1 - t0, to + time.perf_counter_ns() - t1
    return {"key_build_us": round(tb / n / 1000, 2), "oracle_us": round(to / n / 1000, 2)}


def calibrate(job):
    """Exact Theorem-1 policy (no positive trail, no transfer) against its closed-form mean."""
    m, name, rep = job
    cfg = {"scalar": {}, "no_anti": {"lev": True}, "no_leverage": {"anti": True},
           "full": {"anti": True, "lev": True}}[name]
    layers = P.gen_dag(P.rng_for("cal", m, rep), m, transfer=False)
    return m, name, P.solve(layers, 10**7, P.rng_for("calrun", m, name, rep), positive=False, **cfg)["evals"]


def theory(m, name):
    x = Q(m if name in ("no_anti", "full") else m * m)
    r = Q(1, m) if name in ("no_leverage", "full") else Q(1)
    return m * (1 + r * (x + 1) + (1 - r) * (x / (x + 1) + Q(1, 2)))


def signflip_p(d):
    """Exact two-sided paired sign-flip p over all 2^n assignments, by integer DP."""
    dist = {0: 1}
    for x in d:
        new = {}
        for s, k in dist.items():
            new[s + x] = new.get(s + x, 0) + k
            new[s - x] = new.get(s - x, 0) + k
        dist = new
    obs = abs(sum(d))
    return Q(sum(k for s, k in dist.items() if abs(s) >= obs), 2 ** len(d))


def holm(ps):
    out, run = {}, Q(0)
    for i, (k, p) in enumerate(sorted(ps.items(), key=lambda kv: (kv[1], kv[0]))):
        run = max(run, min(Q(1), (len(ps) - i) * p))
        out[k] = run
    return out


def quart(v):
    """Median and quartiles by linear interpolation, exact."""
    s, n = sorted(v), len(v) - 1
    out = []
    for q in (Q(1, 4), Q(1, 2), Q(3, 4)):
        i, f = divmod(q * n, 1)
        out.append(s[i] + f * (s[min(i + 1, n)] - s[i]))
    return out


def num(q, k=1):
    return f"{float(q):.{k}f}"


def main():
    with mp.get_context("fork").Pool() as pool:
        raw = [r for rows in pool.map(run_seed, SEEDS, chunksize=1) for r in rows]
        jobs = [(m, n, k) for m in (4, 6, 8) for n in ("scalar", "no_anti", "no_leverage", "full")
                for k in range(CAL_REPS)]
        cal = pool.map(calibrate, jobs, chunksize=50)
    ev = {(n, s, a): (e, ok, b, t) for n, s, a, e, ok, b, t in raw}

    summary, per_seed = {}, {}
    for su, insts in SUITES.items():
        for a in ARMS:
            tot = [sum(ev[i, s, a][0] for i in insts) for s in SEEDS]
            per_seed[su, a] = tot
            q1, med, q3 = quart(tot)
            solved = sum(ev[i, s, a][1] for i in insts for s in SEEDS)
            summary.setdefault(su, {})[a] = {
                "median_evals": num(med), "iqr": [num(q1), num(q3)], "mean_evals": num(Q(sum(tot), len(tot))),
                "solved": solved, "runs": len(insts) * len(SEEDS),
                "per_instance_median": {i: num(quart([ev[i, s, a][0] for s in SEEDS])[1]) for i in insts}}

    ps, diffs = {}, {}
    for su in SUITES:
        for a in ARMS:
            if a != FULL:
                d = [x - y for x, y in zip(per_seed[su, a], per_seed[su, FULL], strict=True)]
                ps[su, a], diffs[su, a] = signflip_p(d), Q(sum(d), len(d))   # > 0: full is cheaper
    adj = holm(ps)

    def tag(key):
        if adj[key] >= Q(1, 20):
            return "DECORATIVE_KILL"
        return "SURVIVES_HOLM" if diffs[key] > 0 else "DESTRUCTIVE_INTERFERENCE"
    tests = {su: {a: {"mean_saving_of_full": num(diffs[su, a]), "p_exact": f"{float(ps[su, a]):.3g}",
                      "p_holm": f"{float(adj[su, a]):.3g}", "tag": tag((su, a))}
                  for a in ARMS if a != FULL} for su in SUITES}
    ops = {op: {su: tag((su, a)) for su in SUITES} for op, a in ABLATION.items()}

    calib = {}
    for m in (4, 6, 8):
        for n in ("scalar", "no_anti", "no_leverage", "full"):
            v = [e for mm, nn, e in cal if (mm, nn) == (m, n)]
            mean = Q(sum(v), len(v))
            var = sum((x - mean) ** 2 for x in v) / (len(v) - 1)
            z = float(mean - theory(m, n)) / (float(var) / len(v)) ** 0.5
            calib[f"m={m} {n}"] = {"theory": num(theory(m, n), 3), "observed_mean": num(mean, 3),
                                   "z": f"{z:+.2f}"}
    ray = [sum(r[3] for r in raw if r[0] == "ldl_rayleigh_first"),
           sum(r[5] for r in raw if r[0] == "ldl_rayleigh_first")]
    core = {"seeds": len(SEEDS), "budget_rule": "sum over layers of candidate count, same for all arms",
            "holm_family_size": len(ps), "min_attainable_p": "2/2^20", "summary": summary,
            "tests_vs_full": tests, "operator_tags": ops, "theorem1_calibration": calib,
            "s2_rayleigh_first_layers_solved_in_one_eval": ray,
            "per_seed_evals": {su: {a: per_seed[su, a] for a in ARMS} for su in SUITES}}
    digest = hashlib.sha256(json.dumps(core, sort_keys=True).encode()).hexdigest()

    print("median evals [solved/runs] per suite")
    for a in ARMS:
        print(f"{a:24s}" + "".join(f" {summary[su][a]['median_evals']:>7s} [{summary[su][a]['solved']:2d}/"
                                   f"{summary[su][a]['runs']}]" for su in SUITES))
    for su in SUITES:
        for a, t in tests[su].items():
            print(f"{su:20s} {a:24s} saving={t['mean_saving_of_full']:>7s} p={t['p_exact']:>8s} "
                  f"holm={t['p_holm']:>8s} {t['tag']}")
    for op, t in ops.items():
        print(op, " ".join(f"{su.split('_')[0]}={x}" for su, x in t.items()))
    for k, c in calib.items():
        print(f"theorem1 {k:18s} theory={c['theory']} observed={c['observed_mean']} z={c['z']}")
    print(f"S2 rayleigh-first one-eval layers {ray[0]}/{ray[1]}")
    print("core_digest", digest)
    if "--write" in sys.argv[1:]:
        wall = {}
        for su, insts in SUITES.items():
            for a in ARMS:
                e = sum(ev[i, s, a][0] for i in insts for s in SEEDS)
                t = sum(ev[i, s, a][3] for i in insts for s in SEEDS)
                wall.setdefault(su, {})[a] = round(t / e / 1000, 2)
        out = {"core_digest": digest, **core, "wall_clock_nondeterministic": {
            "policy_us_per_eval": wall, "note": "policy = routing only; key build is paid once per candidate",
            "per_candidate": {k: overhead(k) for k in ("dag4", "dag6", "dag8", "ldl", "rref")}}}
        (HERE / "BENCH_RESULTS_LPI284B.json").write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main()
