#!/usr/bin/env python3
"""CPU-only SOP-27 peel. Default stdout is a deterministic JSON certificate."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import partial
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import runpy
import sys


HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def exact_oracle():
    checks = Counter()

    def check(group, got, want):
        require(got == want, f"{group}: {got!r} != {want!r}")
        checks[group] += 1

    def risk(a, A, B, C):
        return A if a is None else (A * a**2 + 2 * C * a + B) / (1 + a)**2

    def t_of(a):
        return Q(1) if a is None else a / (1 + a)

    # None represents the limiting zero-gain endpoint a = infinity.
    for s, e, u, v in product(map(Q, (-2, -1, 0, 1, 2)), repeat=4):
        A, B, C = (s*s + u*u)/2, (e*e + v*v)/2, -(s*e + u*v)/2
        D = A + B - 2*C
        t0 = (B - C) / D if D else Q(0)
        t_star = min(Q(1), max(Q(0), t0))
        a_star = None if t_star == 1 else t_star / (1 - t_star)
        check("boundary_class", t_star,
              Q(0) if B <= C else Q(1) if A <= C else (B - C) / D)
        for a in (Q(0), Q(1, 100), Q(1, 2), Q(3), None):
            t = t_of(a)
            direct = ((t*s - (1-t)*e)**2 + (t*u - (1-t)*v)**2) / 2
            check("direct_risk", risk(a, A, B, C), direct)
            excess = direct - risk(a_star, A, B, C)
            check("constrained_excess", excess, D*(t-t_star)*(t+t_star-2*t0))
            check("optimality", excess >= 0, True)
            if a is not None:
                n, d = A*a*a + 2*C*a + B, (1+a)**2
                derivative = ((2*A*a + 2*C)*d - 2*(1+a)*n) / d**2
                check("derivative", derivative, 2*((A-C)*a-(B-C))/(1+a)**3)
            if 0 < t_star < 1 and a is not None:
                check("interior_a", a_star, (B-C)/(A-C))
                check("interior_minimum", risk(a_star, A, B, C), (A*B-C*C)/D)
                check("interior_excess", excess, ((A-C)*a-(B-C))**2 / (D*(1+a)**2))

    # A non-diagonal activation Gram witness and a direct token-space expansion.
    s, e = (Q(2), Q(-1)), (Q(-1), Q(3))
    activations = ((Q(1), Q(2)), (Q(2), Q(-1)), (Q(1), Q(0)))
    M = [[sum(x[i]*x[j] for x in activations)/3 for j in range(2)] for i in range(2)]
    for gains in product((Q(0), Q(1, 3), Q(1)), repeat=2):
        z = [s[i] + e[i] for i in range(2)]
        residual = [gains[i]*z[i] - s[i] for i in range(2)]
        direct = sum(sum(x[i]*residual[i] for i in range(2))**2 for x in activations)/3
        quadratic = sum(M[i][j]*(gains[i]*gains[j]*z[i]*z[j]
                                  - 2*gains[i]*z[i]*s[j] + s[i]*s[j])
                        for i, j in product(range(2), repeat=2))
        check("full_gram", quadratic, direct)

    # Known A,B, random calibration C. The variance threshold is in gain space.
    A, B, C = Q(4), Q(1), Q(1, 2)
    D = A + B - 2*C
    optimum = (A - C) / D
    baseline_gain = A / (A + B)
    for low, high in product((Q(-1), Q(0), Q(1, 2), Q(1), Q(2)), repeat=2):
        estimates = [min(Q(1), max(Q(0), (A-c)/(A+B-2*c))) for c in (low, high)]
        mean = sum(estimates)/2
        variance = sum((g-mean)**2 for g in estimates)/2
        budget = (baseline_gain-optimum)**2 - (mean-optimum)**2
        def loss(g):
            return risk(None if not g else (1-g)/g, A, B, C)
        delta = sum(map(loss, estimates))/2 - loss(baseline_gain)
        check("bias_variance", delta, D*(variance-budget))
        check("variance_threshold", delta < 0, variance < budget)
    for estimate in (Q(-1), Q(0), Q(1, 3), Q(1), Q(2)):
        estimated_D = A + B - 2*estimate
        raw_gain = (A-estimate)/estimated_D
        check("C_only_sensitivity", raw_gain-optimum, (A-B)*(estimate-C)/(estimated_D*D))
        check("C_only_clipped_error", min(Q(1), max(Q(0), raw_gain))-optimum,
              min(1-optimum, max(-optimum, (A-B)*(estimate-C)/(estimated_D*D))))
    return {"checks": sum(checks.values()), "groups": dict(checks), "failures": 0}


def gram(left, right):
    return left.T @ right / left.shape[0]


def output_moments(s, e, metric):
    # C uses the sign of the coefficient in +2Ca.
    return tuple(float((metric * cov).sum())
                 for cov in (gram(s, s), gram(e, e), -gram(s, e)))


def cross_gain(torch, A, B, C):
    D = A + B - 2*C
    denominator = torch.where(D > 0, D, 1)
    return torch.where(D > 0, ((A-C)/denominator).clamp(0, 1), 1)


def quadratic(s, e, metric):
    z = s + e
    return metric * gram(z, z), (metric * gram(z, s)).sum(1), (metric * gram(s, s)).sum()


def quadratic_risk(model, g):
    H, p, const = model
    return float(g @ H @ g - 2*(p @ g) + const)


def box_fit(H, p):
    """Coordinate minimization with a checked box KKT residual."""
    g = (p / H.diag()).clamp(0, 1)
    for _ in range(1000):
        for k in range(len(g)):
            g[k] = (g[k] - (H[k] @ g - p[k])/H[k, k]).clamp(0, 1)
        gradient = H @ g - p
        residual = float((g - (g-gradient).clamp(0, 1)).abs().max())
        if residual < 1e-15:
            return g, residual
    raise RuntimeError("box fit did not reach the KKT tolerance")


def replay_sign_audit(views, poles, observed):
    x, y = views[:, 0], views[:, 1]
    signed_lag = 2 * poles * (x * y).mean(0)
    return float((observed - ((x*poles).square().mean(0) + y.square().mean(0)
                              + signed_lag)).abs().max())


def threshold(model, oracle, candidate, comparator):
    H, p, _ = model
    def penalty(g):
        delta = g - oracle
        return float(delta @ H @ delta), float(2*(H @ oracle-p) @ delta)
    spent, spent_boundary = penalty(candidate)
    budget, budget_boundary = penalty(comparator)
    return {"quadratic_spent": spent, "quadratic_budget": budget,
            "boundary_spent": spent_boundary, "boundary_budget": budget_boundary,
            "excess_over_comparator": (spent + spent_boundary) - (budget + budget_boundary)}


def evaluate(stage, original, torch, poles, curvature, fixed, cal_w, cal_e,
             held_w, held_e, eval_x, bootstrap):
    replay, moments = stage["replay"], stage["moments"]
    s, e = replay(cal_w, cal_e, poles)
    A, B, c = moments(s, e)
    C = -c
    pos_A, pos_B, pos_c = moments(*replay(cal_w, cal_e, poles.abs()))
    sn_A, sn_B, sn_c = stage["quotient_scramble"](cal_w, cal_e, poles)

    def weighted(*values):
        return tuple(x @ curvature for x in values)

    def expanded(g):
        return g.expand_as(curvature)

    gains = {**fixed, "no_damping": torch.ones_like(curvature)}
    for name, (a, b, cross) in {
        "transport": (A, B, C),
        "magnitude": (pos_A, pos_B, -pos_c),
        "scrambled": (sn_A, sn_B, -sn_c),
    }.items():
        sa, sb, sc = weighted(a, b, cross)
        spectral_name = "magnitude_only" if name == "magnitude" else name+"_spectral"
        gains[spectral_name] = 1 / (1 + b/a)
        gains[name+"_scalar"] = expanded(1 / (1 + sb/sa))
        cross_name = "cross_aware" if name == "transport" else name+"_cross"
        gains[cross_name+"_scalar"] = expanded(cross_gain(torch, sa, sb, sc))
        gains[cross_name+"_spectral"] = cross_gain(torch, a, b, cross)
    clipped = stage["clipped_lag"]
    gains["clipped_proxy"] = 1 / (1 + clipped(cal_e, poles.abs())/clipped(cal_w, poles.abs()))
    cal_model = quadratic(s, e, curvature.diag())
    cal_box, cal_kkt = box_fit(*cal_model[:2])
    require(float((cal_box - gains["cross_aware_spectral"]).abs().max()) < stage["TOL"],
            "calibration box optimum disagrees with diagonal fit")

    # All eligible gains above are frozen before any held-out calculation.
    hs, he = replay(held_w, held_e, poles)
    metric = gram(eval_x, eval_x)
    held_model = quadratic(hs, he, metric)
    held_diag = quadratic(hs, he, metric.diag().diag())
    losses = stage["score_all"](hs, he, gains, eval_x)
    q_error = max(abs(quadratic_risk(held_model, g)-losses[k]) for k, g in gains.items())
    A_out, B_out, C_out = output_moments(hs, he, metric)
    rational_error = max(abs(A_out*(1-gains[k][0])**2 + 2*C_out*gains[k][0]*(1-gains[k][0])
                             + B_out*gains[k][0]**2 - value)
                         for k, value in losses.items() if k.endswith("_scalar"))
    require(max(q_error, float(rational_error)) < stage["TOL"], "held-out decomposition mismatch")

    ha, hb, hc = moments(hs, he)
    lag_error = max(replay_sign_audit(x, poles, y)
                    for x, y in ((cal_w, A), (cal_e, B), (held_w, ha), (held_e, hb)))
    require(lag_error < stage["TOL"], "signed replay energy mismatch")
    for views, energy in ((cal_w, sn_A), (cal_e, sn_B)):
        expected = (poles.square()*views[:, 0].square() + views[:, 1].square()).mean(0)
        require(float((energy-expected).abs().max()) < stage["TOL"], "scramble energy mismatch")
    null_lags = tuple((x*y).mean(0) for x, y in ((cal_w[:, 0], cal_e[:, 0]),
                                                (cal_w[:, 1], cal_e[:, 1])))
    null_expected = poles.square()*null_lags[0] + null_lags[1]
    require(float((sn_c - null_expected).abs().max()) < stage["TOL"], "scramble C mismatch")

    legacy_base = stage["BASELINES"]
    fixed_base = stage["FIXED"] + stage["NATIVE"]
    proxy = min(stage["PROXIES"], key=losses.get)
    rivals = legacy_base + tuple(k for k in gains if k.startswith(
        ("transport_", "scrambled_", "magnitude_cross_")))
    best = min(rivals, key=losses.get)

    # Oracle diagnostics only. Keep calibration A,B fixed to isolate swapping C.
    a, b, _ = weighted(A, B, C)
    hc_on_cal_weights = (-hc) @ curvature
    hA = torch.as_tensor(A_out, dtype=curvature.dtype)
    hB = torch.as_tensor(B_out, dtype=curvature.dtype)
    hC = torch.as_tensor(C_out, dtype=curvature.dtype)
    scalar_oracle = expanded(cross_gain(torch, hA, hB, hC))
    spec_oracle, kkt = box_fit(*held_model[:2])
    interventions = {
        "held_C_only_scalar": expanded(cross_gain(torch, a, b, hc_on_cal_weights)),
        "held_C_only_spectral": cross_gain(torch, A, B, -hc),
        "held_full_scalar_oracle": scalar_oracle,
        "held_full_spectral_oracle": spec_oracle,
        "held_diagonal_spectral_oracle": cross_gain(torch, ha, hb, -hc),
    }
    diagnostic_risks = stage["score_all"](hs, he, interventions, eval_x)
    comparisons = {}
    for arm, oracle in (("scalar", scalar_oracle), ("spectral", spec_oracle)):
        candidate = "cross_aware_"+arm
        losses_by_group = {
            "fixed": min(losses[k] for k in fixed_base),
            "legacy_proxy": losses[proxy],
            "two_term": min(losses[k] for k in stage["SIGNED"]),
            "matched_cross_magnitude": min(losses[k] for k in gains if k.startswith("magnitude_cross_")),
            "scrambled": min(losses[k] for k in gains if k.startswith("scrambled_")),
            "no_damping": losses["no_damping"],
        }
        budget = threshold(held_model, oracle, gains[candidate], gains[best])
        require(abs(budget["excess_over_comparator"] - (losses[candidate]-losses[best]))
                < stage["TOL"], "held-out threshold mismatch")
        comparisons[arm] = {
            "delta_vs_best_by_group": {k: losses[candidate]-v for k, v in losses_by_group.items()},
            "delta_vs_matched_ratio": losses[candidate]-losses["transport_"+arm],
            "delta_vs_matched_cross_scramble": losses[candidate]-losses["scrambled_cross_"+arm],
            "threshold_vs_best_rival": budget,
            "full_minus_diagonal": losses[candidate]-quadratic_risk(held_diag, gains[candidate]),
            "zero_damping_modes": int((gains[candidate] == 1).sum()),
        }
    legacy = original(torch, poles, curvature, fixed, cal_w, cal_e, held_w, held_e, eval_x, bootstrap)
    require(max(abs(legacy["risk"][k]-losses[k]) for k in legacy["risk"]) < stage["TOL"],
            "Stage 1 arm failed replay")
    return {**legacy, "risk": losses, "peel": {
        "comparisons": comparisons, "best_rival": best, "best_legacy_proxy": proxy,
        "best_legacy_baseline": min(legacy_base, key=losses.get),
        "held_full_scalar_AB_C": [A_out, B_out, C_out],
        "held_full_scalar_signal_error_correlation": -C_out/(A_out*B_out)**0.5,
        "held_output_cross_deletion_delta_at_scalar_B_over_A":
            float(2*C_out*gains["transport_scalar"][0]*(1-gains["transport_scalar"][0])),
        "max_signed_energy_expansion_error": lag_error,
        "max_full_quadratic_error": q_error,
        "max_scalar_rational_error": float(rational_error),
        "held_metric_offdiagonal_max": float((metric-metric.diag().diag()).abs().max()),
        "cal_diagonal_oracle_kkt_residual": cal_kkt,
        "held_full_oracle_kkt_residual": kkt,
        "held_diagnostic_risk": diagnostic_risks,
    }}


def benchmark(repo):
    path = HERE / "verify_e1_ridge.py"
    stage = runpy.run_path(str(path))
    torch = stage["cpu_setup"]()
    v32, v33, hashes = stage["load_study"](repo)
    saved = json.loads((HERE / "STAGE1_VERDICT.json").read_text())
    require(hashes == saved["provenance"]["study_source_sha256"], "pinned source hashes changed")
    require(stage["exact_oracle"]() == saved["exact_q"], "Stage 1 exact checks changed")
    original = stage["evaluate_regime"]
    seed_benchmark = stage["seed_benchmark"]
    seed_benchmark.__globals__["evaluate_regime"] = partial(evaluate, stage, original)
    seeds = [seed_benchmark(torch, v32, v33, seed) for seed in stage["SEEDS"]]
    for row, reference in zip(seeds, saved["seeds"], strict=True):
        require(row["seed"] == reference["seed"] and row["codec"] == reference["codec"],
                "Stage 1 fixture hashes changed")
        for name, cell in row["regimes"].items():
            prior = reference["regimes"][name]
            require(max(abs(cell["risk"][k]-prior["risk"][k]) for k in prior["risk"])
                    < stage["TOL"], "stored Stage 1 risks changed")
            require(max(abs(x-y) for k, vals in prior["per_mode"].items()
                        for x, y in zip(vals, cell["per_mode"][k], strict=True)) < stage["TOL"],
                    "stored Stage 1 moments changed")
    wins = Counter()
    attempts = Counter()
    for row in seeds:
        for name, cell in row["regimes"].items():
            if name == "aligned":
                continue
            for arm, result in cell["peel"]["comparisons"].items():
                deltas = result["delta_vs_best_by_group"]
                for label, delta in deltas.items():
                    wins[f"{arm}/{label}"] += delta < 0
                wins[f"{arm}/stage1_baselines"] += all(deltas[k] < 0 for k in ("fixed", "legacy_proxy"))
                wins[f"{arm}/all_rivals"] += all(delta < 0 for k, delta in deltas.items()
                                                if k != "no_damping")
                attempts[arm] += 1
    return {"seeds": seeds, "anti_mixed_attempts": attempts, "anti_mixed_strict_wins": wins,
            "verdict": "PROMOTE_TO_STAGE2" if all(
                wins[f"{arm}/all_rivals"] == n for arm, n in attempts.items()) else "HOLD",
            "provenance": {"python": sys.version.split()[0], "torch": torch.__version__,
                           "compute_device": "cpu", "revision": stage["REVISION"],
                           "study_source_sha256": hashes,
                           "stage1_verifier_sha256": sha256(path.read_bytes()).hexdigest(),
                           "stage1_verdict_sha256": sha256(
                               (HERE / "STAGE1_VERDICT.json").read_bytes()).hexdigest()}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path("[REDACTED_SECRET:unix_home_path]/Projects/siliquant"))
    parser.add_argument("--exact-only", action="store_true")
    args = parser.parse_args()
    report = {"exact_q": exact_oracle()}
    if not args.exact_only:
        report.update(benchmark(args.repo))
    print(json.dumps(report, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
