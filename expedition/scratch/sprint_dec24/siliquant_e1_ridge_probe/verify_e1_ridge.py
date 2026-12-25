#!/usr/bin/env python3
"""LPI-345 / LPI-347 CPU-only operator probe. Stdout is deterministic JSON."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from math import isqrt
import os
from pathlib import Path
import subprocess
import sys
from types import ModuleType

STUDY = "studies/siligoedel-v33-sleep-fwht"
REVISION = "172201507e99f4dfa7af61f696ebf673ba44704e"
DEFAULT_REPO = Path("[REDACTED_SECRET:unix_home_path]/Projects/siliquant")
TOL = 1e-12
SEEDS = (101, 202, 303)
REGIMES = ("aligned", "anti_aligned", "mixed_spectrum")
FIXED = ("fixed_0.01", "fixed_0.1", "fixed_1.0")
NATIVE = ("native_wt_0.01", "native_wt_0.1", "native_wt_1.0")
PROXIES = ("magnitude_scalar", "magnitude_only", "clipped_proxy")
SIGNED = ("transport_scalar", "transport_spectral")
BASELINES = FIXED + NATIVE + PROXIES


def exact_oracle():
    checks = Counter()
    failures = []

    def check(group, got, want):
        checks[group] += 1
        if got != want:
            failures.append({"check": group, "got": str(got), "want": str(want)})

    def direct_risk(pole, mu, nu, damping):
        total = Q(0)
        for w0, w1, e0, e1 in product((-1, 1), repeat=4):
            s, e = pole * w0 + w1, pole * e0 + e1
            pmf = (1 + mu * w0 * w1) * (1 + nu * e0 * e1) / 16
            total += pmf * ((s + e) / (1 + damping) - s) ** 2
        return total

    grid = (Q(-1), Q(-1, 2), Q(0), Q(1, 2), Q(1))
    for pole, mu, nu in product(grid, repeat=3):
        a_energy = 1 + pole**2 + 2 * pole * mu
        b_energy = 1 + pole**2 + 2 * pole * nu
        if not a_energy:
            for damping in (Q(0), Q(1), Q(3)):
                check("zero_signal", direct_risk(pole, mu, nu, damping),
                      b_energy / (1 + damping)**2)
            continue
        optimum = b_energy / a_energy
        minimum = direct_risk(pole, mu, nu, optimum)
        check("stationary", a_energy * optimum - b_energy, Q(0))
        check("minimum", minimum, a_energy * b_energy / (a_energy + b_energy))
        for damping in (Q(0), Q(1, 100), Q(1, 10), Q(1), Q(3), optimum):
            measured = direct_risk(pole, mu, nu, damping)
            check("risk", measured, (a_energy * damping**2 + b_energy) / (1 + damping)**2)
            excess = a_energy * (damping - optimum)**2 / ((1 + damping)**2 * (1 + optimum))
            check("excess", measured - minimum, excess)

    plus, minus = Q(5, 7), Q(5, 3)
    for pole, optimum, minimum in ((Q(1, 2), plus, Q(35, 48)),
                                   (Q(-1, 2), minus, Q(15, 32))):
        check("pole_minimum", direct_risk(pole, Q(1, 2), Q(0), optimum), minimum)
        check("matched_correlations", direct_risk(pole, Q(1, 2), Q(1, 2), Q(1)),
              (1 + pole**2 + pole) / 2)
    check("pole_optima", (Q(5, 4) / Q(7, 4), Q(5, 4) / Q(3, 4)), (plus, minus))
    check("pole_gap", minus - plus, Q(20, 21))
    fixed_one_excess = tuple(direct_risk(p, Q(1, 2), Q(0), Q(1))
                             - direct_risk(p, Q(1, 2), Q(0), opt)
                             for p, opt in ((Q(1, 2), plus), (Q(-1, 2), minus)))
    check("fixed_one_excess", fixed_one_excess, (Q(1, 48), Q(1, 32)))
    # t = a/(1+a). Equalize sqrt(A+B) * |t - t_*| across the two worlds.
    # sqrt(3)/sqrt(2) is irrational, so certify a rational uniform lower bound
    # by splitting at the midpoint of the two t_* and using min(A+B).
    midpoint_floor = Q(2) * ((minus / (1 + minus) - plus / (1 + plus)) / 2)**2
    check("sign_blind_uniform_floor", midpoint_floor, Q(25, 1152))

    def view_stats(signs):
        n = len(signs)
        mean = Q(sum(signs), n)
        between = mean**2
        within = sum((s - mean)**2 for s in signs) / (n - 1)
        correction = between - within / n
        clipped = max(Q(0), correction)
        losses = [sum(Q((s - y)**2, n) for s in signs) for y in (1, -1)]
        return clipped, min(losses), Q((signs[0] - 1)**2), losses[0], correction

    five = view_stats((1, 1, 1, -1, -1))
    opposite = view_stats((-1, -1, -1, 1, 1))
    check("five_view", five, (Q(0), Q(8, 5), Q(0), Q(8, 5), Q(-1, 5)))
    check("five_reversed", opposite, (Q(0), Q(8, 5), Q(4), Q(12, 5), Q(-1, 5)))
    clipped_root = Q(isqrt(five[0].numerator), isqrt(five[0].denominator))
    check("clipped_root_exact", clipped_root**2, five[0])
    clipped_proxy = 2 * (1 - clipped_root)
    check("clipped_proxy", clipped_proxy, Q(2))
    four_a, four_b = view_stats((1, 1, -1, -1)), view_stats((-1, -1, -1, 1))
    for index, left, right, expected in (
        ("signed_target", five, opposite, Q(2, 5)),
        ("first_fixed_target", five, opposite, Q(2)),
        ("pooled_optimum", four_a, four_b, Q(1, 2)),
    ):
        entry = {"signed_target": 3, "first_fixed_target": 2, "pooled_optimum": 1}[index]
        f0, f1 = left[entry], right[entry]
        midpoint = (f0 + f1) / 2
        check("fiber_equal_summary", left[0], right[0])
        check("fiber_floor_" + index, abs(f0 - f1) / 2, expected)
        for prediction in (f0, midpoint, f1, Q(-1), Q(5)):
            worst = max(abs(prediction - f0), abs(prediction - f1))
            # Triangle inequality proves this for any real prediction.
            check("fiber_triangle_bound", worst >= expected, True)
        check("fiber_sharpness", max(abs(midpoint - f0), abs(midpoint - f1)), expected)

    for n in range(2, 9):
        for signs in product((-1, 1), repeat=n):
            mean = Q(sum(signs), n)
            stats = view_stats(signs)
            check("pooled_sign_law", stats[1], 2 * (1 - abs(mean)))
            check("finite_correction", stats[4], (n * mean**2 - 1) / (n - 1))
            check("pooled_permutation", stats[:2], view_stats(signs[::-1])[:2])

    # Deterministic error e=-s/2 violates the uncorrelated risk hypothesis.
    correlated = (Q(1, 2) / (1 + Q(1, 4)) - 1)**2
    check("cross_term_counterexample", correlated, Q(9, 25))
    return {
        "checks": sum(checks.values()), "groups": dict(checks), "failures": failures,
        "e1": {"aligned_a": str(plus), "anti_aligned_a": str(minus), "matched_a": "1",
               "pole_gap": str(minus - plus), "minima": ["35/48", "15/32"],
               "fixed_one_excess": list(map(str, fixed_one_excess)),
               "uniform_sign_blind_excess_lower_bound": str(midpoint_floor),
               "correlated_witness": {"A": "1", "B": "1/4", "C": "-1/2",
                                      "ratio_risk": str(correlated), "zero_damping_risk": "1/4"}},
        "e3": {"five_view_clipped": str(clipped_proxy), "pooled": str(five[1]), "first": str(five[2]),
               "five_view_reversed_pooled": str(opposite[1]),
               "absolute_error_fiber_floors": {
                   "five_signed_target": "2/5", "five_first_target": "2",
                   "four_pooled_optimum": "1/2", "five_global_reversal_pooled_optimum": "0",
               }},
    }


def git_bytes(repo, *args):
    return subprocess.check_output(["git", "--no-optional-locks", "-C", str(repo), *args])


def load_study(repo):
    modules, hashes = [], {}
    for name in ("siligoedel_v32b_core", "siligoedel_v33_core"):
        path = f"{STUDY}/{name}.py"
        source = git_bytes(repo, "show", f"{REVISION}:{path}")
        hashes[path] = sha256(source).hexdigest()
        module = ModuleType(name)
        sys.modules[name] = module
        exec(compile(source, f"{REVISION}:{path}", "exec"), module.__dict__)
        modules.append(module)
    return *modules, hashes


def replay(source, error, poles):
    return source[:, 0] * poles + source[:, 1], error[:, 0] * poles + error[:, 1]


def moments(signal, error):
    return signal.square().mean(0), error.square().mean(0), (signal * error).mean(0)


def quotient_scramble(source, error, poles):
    # Exhaust the two relative signs per pair, with equal mass. Jointly
    # flipping the coefficient and coordinates for a view leaves each orbit
    # unchanged. This removes inter-view terms and preserves all amplitudes.
    positive = replay(source, error, poles)
    negative = replay(source, error, -poles)
    return tuple((a + b) / 2 for a, b in zip(moments(*positive), moments(*negative)))


def score_rows(signal, error, gain, projected_x):
    residual = (signal + error) * gain - signal
    return (residual @ projected_x.T).square().mean(1)


def score_all(signal, error, gains, projected_x):
    return {name: float(score_rows(signal, error, gain, projected_x).mean())
            for name, gain in gains.items()}


def clipped_lag(views, poles):
    first, last = views[:, 0], views[:, 1]
    # One-dimensional finite correction for V=2 is exactly E[first*last].
    # PSD clipping followed by nonnegative-pole transport discards both signs.
    return ((first * poles).square() + last.square()).mean(0) + (
        2 * poles * (first * last).mean(0).clamp(min=0)
    )


def e3_float(torch, coordinate):
    z = coordinate - coordinate.mean()
    z = z / z.square().mean().sqrt()

    def metrics(signs, order):
        ordered = torch.tensor(signs, device="cpu", dtype=torch.float64)[order]
        views = z[:, None] * ordered[None, :]
        mean = views.mean(1)
        between = mean.square().mean()
        within = (views - mean[:, None]).square().sum(1).mean() / (len(signs) - 1)
        clipped = (between - within / len(signs)).clamp(min=0)
        losses = [(views - y * z[:, None]).square().mean() for y in (1, -1)]
        return {"clipped": float(2 * (1 - clipped.sqrt())), "pooled": float(min(losses)),
                "first": float((views[:, 0] - z).square().mean()), "signed": float(losses[0])}

    signs = (1, 1, 1, -1, -1)
    original = metrics(signs, [0, 1, 2, 3, 4])
    permuted = metrics(signs, [4, 2, 1, 0, 3])
    opposite = metrics(tuple(-sign for sign in signs), [0, 1, 2, 3, 4])
    return {"original": original, "permuted": permuted, "opposite": opposite,
            "signed_fiber_floor": abs(original["signed"] - opposite["signed"]) / 2,
            "pooled_invariance_max_delta": max(abs(original[k] - permuted[k])
                                               for k in ("clipped", "pooled", "signed"))}


def seed_benchmark(torch, v32, v33, seed):
    width, rank, cal_rows, held_rows, tokens = 64, 16, 256, 512, 256
    generator = torch.Generator(device="cpu").manual_seed(seed)

    def draw(*shape):
        return torch.randn(shape, generator=generator, device="cpu", dtype=torch.float64)

    eye = torch.eye(rank, device="cpu", dtype=torch.float64)
    latent = draw(width, 8) / 8

    def activations():
        # Shared anisotropy with independent tokens and a common DC offset.
        return draw(tokens, width) * 0.4 + draw(tokens, 8) @ latent.T + 0.3

    cal_x = v33.project_h64_ac(activations())
    held_x = v33.project_h64_ac(activations())
    hessian = cal_x.T @ cal_x / tokens
    h_rot = v32.rotate_hessian_h64(hessian, work_dtype=torch.float64)
    direct_rot = v32.fwht_orth_torch(cal_x)
    rotation_residual = float((h_rot - direct_rot.T @ direct_rot / tokens).abs().max())
    u, h_a, _ = v32.build_pcwsc_upper_chol(h_rot, work_dtype=torch.float64)
    chol_residual = float(((u.T @ u) @ h_a - torch.eye(width, device="cpu",
                                                       dtype=torch.float64)).abs().max())

    adapter, _ = v33.compute_right_subspace_qr(v33.project_h64_ac(draw(rank, width)))
    h_sub = adapter.T @ hessian @ adapter
    curvature, rotation = torch.linalg.eigh(h_sub)
    mode_basis = adapter @ rotation
    eval_x = held_x @ mode_basis
    rho = torch.linspace(0.25, 0.85, rank, device="cpu", dtype=torch.float64)
    spread = torch.linspace(1.3, 0.45, rank, device="cpu", dtype=torch.float64)

    def snapshot_pair(rows):
        z0, innovation = draw(rows, rank), draw(rows, rank)
        z1 = z0 * rho + innovation * (1 - rho.square()).sqrt()
        weights = (torch.stack((z0, z1), dim=1) * spread) @ mode_basis.T
        flat = weights.reshape(-1, width)
        packed, decoded, _, roundtrip, _ = v32.pack_e8_h64_pcwsc(
            flat, hessian, u_precomputed=u, h_a_precomputed=h_a
        )
        errors = decoded.to(torch.float64).reshape_as(weights) - weights
        return weights @ mode_basis, errors @ mode_basis, sha256(packed).hexdigest(), roundtrip

    cal_w, cal_e, cal_hash, cal_rt = snapshot_pair(cal_rows)
    held_w, held_e, held_hash, held_rt = snapshot_pair(held_rows)
    fixed = {}
    for alpha, unit_name, native_name in zip((0.01, 0.1, 1.0), FIXED, NATIVE):
        unit, _ = v33.wt_nrem_filter_matrix(eye, alpha_rel=alpha, gamma=0)
        native, _ = v33.wt_nrem_filter_matrix(curvature.diag(), alpha_rel=alpha, gamma=0)
        fixed[unit_name] = unit.diag()
        fixed[native_name] = native.diag()

    r = torch.full_like(curvature, 0.5)
    mixed = r * torch.where(torch.arange(rank, device="cpu") % 2 == 0, -1, 1)
    bootstrap_rng = torch.Generator(device="cpu").manual_seed(seed + 10000)
    bootstrap = torch.randint(held_rows, (1024, held_rows), generator=bootstrap_rng, device="cpu")
    cells = {
        regime: evaluate_regime(torch, poles, curvature, fixed, cal_w, cal_e,
                                held_w, held_e, eval_x, bootstrap)
        for regime, poles in zip(REGIMES, (r, -r, mixed))
    }
    return {"seed": seed, "samples": {"calibration_pairs": cal_rows,
                                      "heldout_pairs": held_rows, "tokens_per_split": tokens},
            "codec": {"calibration_sha256": cal_hash, "heldout_sha256": held_hash,
                      "voronoi_roundtrip_max": max(cal_rt, held_rt), "bits_per_weight": 4.125},
            "hessian_rotation_max_residual": rotation_residual,
            "cholesky_inverse_max_residual": chol_residual,
            "hessian_min_eigenvalue": float(curvature.min()),
            "hessian_max_eigenvalue": float(curvature.max()),
            "e3": e3_float(torch, cal_x[:, 0]), "regimes": cells}


def evaluate_regime(torch, poles, curvature, fixed, cal_w, cal_e, held_w, held_e, eval_x, bootstrap):
    cal_s, cal_err = replay(cal_w, cal_e, poles)
    held_s, held_err = replay(held_w, held_e, poles)
    a, b, c = moments(cal_s, cal_err)
    a_h, b_h, c_h = moments(held_s, held_err)
    scalar = (b @ curvature) / (a @ curvature)
    spectral = b / a
    pos_a, pos_b, _ = moments(*replay(cal_w, cal_e, poles.abs()))
    clipped = clipped_lag(cal_e, poles.abs()) / clipped_lag(cal_w, poles.abs())
    scramble_a, scramble_b, scramble_c = quotient_scramble(cal_w, cal_e, poles)
    scramble_scalar = (scramble_b @ curvature) / (scramble_a @ curvature)
    scramble_spectral = scramble_b / scramble_a

    # Direct minimizer of E[((S+E)*g-S)^2] for g in [0,1], as a diagnostic.
    corrected = ((a + c) / (a + b + 2 * c)).clamp(0, 1)
    scalar_corrected = (((a + c) @ curvature) / ((a + b + 2 * c) @ curvature)).clamp(0, 1)
    gains = {**fixed, "magnitude_only": 1 / (1 + pos_b / pos_a),
             "magnitude_scalar": 1 / (1 + (pos_b @ curvature) / (pos_a @ curvature)),
             "clipped_proxy": 1 / (1 + clipped), "transport_scalar": 1 / (1 + scalar),
             "transport_spectral": 1 / (1 + spectral), "cross_aware_spectral": corrected,
             "cross_aware_scalar": scalar_corrected,
             "scrambled_scalar": 1 / (1 + scramble_scalar),
             "scrambled_spectral": 1 / (1 + scramble_spectral),
             "no_damping": torch.ones_like(curvature)}
    losses = score_all(held_s, held_err, gains, eval_x)
    cal_x = curvature.sqrt().diag()
    cal_scores = score_all(cal_s, cal_err, {k: gains[k] for k in FIXED + NATIVE}, cal_x)
    best_static = min(cal_scores, key=cal_scores.get)
    # Conditional on the independently sampled held-out activation matrix.
    upper = {}
    for arm in SIGNED:
        paired = (score_rows(held_s, held_err, gains[arm], eval_x)
                  - score_rows(held_s, held_err, gains[best_static], eval_x))
        upper[arm] = float(paired[bootstrap].mean(1).quantile(0.95))

    # Equivalent view re-indexing includes its transport coefficients.
    order = [1, 0]
    reverse_poles = torch.stack((poles, torch.ones_like(poles)))[order]
    perm_s, perm_e = ((x[:, order] * reverse_poles).sum(1) for x in (held_w, held_e))
    perm_cs, perm_ce = ((x[:, order] * reverse_poles).sum(1) for x in (cal_w, cal_e))
    perm_a, perm_b, _ = moments(perm_cs, perm_ce)
    perm_gains = dict(gains, transport_spectral=1 / (1 + perm_b / perm_a),
                      transport_scalar=1 / (1 + (perm_b @ curvature) / (perm_a @ curvature)))
    permuted = score_all(perm_s, perm_e, perm_gains, eval_x)
    # A joint mode sign gauge must commute with either replay or scrambling.
    gauge = torch.where(torch.arange(len(poles), device="cpu") % 2 == 0, -1, 1)
    ga, gb, gc = quotient_scramble(cal_w * gauge, cal_e * gauge, poles)
    gauge_s, gauge_e = replay(held_w * gauge, held_e * gauge, poles)
    gauge_scores = score_all(gauge_s, gauge_e, gains, eval_x * gauge)
    gauge_delta = max(float((x - y).abs().max()) for x, y in
                      ((ga, scramble_a), (gb, scramble_b), (gc, scramble_c)))
    weight = sum(curvature)
    ratio = spectral.tolist()
    diagonal_risk_gap = (2 * spectral * c_h / (1 + spectral).square()) @ curvature / weight
    return {
        "risk": losses, "best_calibration_static": best_static, "paired_upper95": upper,
        "scalar_a": float(scalar), "spectral_a_min": min(ratio), "spectral_a_max": max(ratio),
        "scrambled_scalar_a": float(scramble_scalar),
        "per_mode": {"poles": poles.tolist(), "curvature": curvature.tolist(),
                     "cal_A": a.tolist(), "cal_B": b.tolist(), "cal_C": c.tolist(),
                     "held_A": a_h.tolist(), "held_B": b_h.tolist(), "held_C": c_h.tolist()},
        "cal_cross_coefficient": float((c @ curvature) /
                                       ((a @ curvature) * (b @ curvature)).sqrt()),
        "held_cross_coefficient": float((c_h @ curvature) /
                                        ((a_h @ curvature) * (b_h @ curvature)).sqrt()),
        "held_largest_abs_mode_cross_coefficient": float((c_h / (a_h * b_h).sqrt()).abs().max()),
        "uncorrelated_minus_full_diagonal_risk_per_unit_curvature": float(diagonal_risk_gap),
        "cross_aware_gain_over_ratio": {arm: losses["transport_" + arm]
                                        - losses["cross_aware_" + arm]
                                        for arm in ("scalar", "spectral")},
        "scrambled_heldout_gain_vs_best_baseline": {
            arm: min(losses[k] for k in BASELINES) - losses["scrambled_" + arm]
            for arm in ("scalar", "spectral")},
        "scrambled_heldout_gain_vs_best_fixed": {
            arm: min(losses[k] for k in FIXED + NATIVE) - losses["scrambled_" + arm]
            for arm in ("scalar", "spectral")},
        "permuted_risk": permuted,
        "permutation_max_delta": max(abs(losses[k] - permuted[k]) for k in losses),
        "gauge_max_delta": max(gauge_delta, *(abs(losses[k] - gauge_scores[k]) for k in losses)),
    }


def gates(oracle, seeds):
    failures = []
    outcomes = dict(exact_q=not oracle["failures"], heldout=True, scramble=True,
                    quotient_controls=True, operator_checks=True)

    def record(gate, seed, regime, **details):
        outcomes[gate] = False
        failures.append(dict(gate=gate, seed=seed, regime=regime, **details))

    for row in seeds:
        seed = row["seed"]
        if (row["hessian_min_eigenvalue"] <= 0 or
                max(row["hessian_rotation_max_residual"], row["cholesky_inverse_max_residual"],
                    row["codec"]["voronoi_roundtrip_max"]) > TOL):
            record("operator_checks", seed, "all")
        e3 = row["e3"]
        if (e3["pooled_invariance_max_delta"] > TOL or
                any(abs(e3["original"][k] - v) > TOL for k, v in
                    (("clipped", 2), ("pooled", 1.6), ("first", 0))) or
                abs(e3["permuted"]["first"] - 4) > TOL or
                any(abs(e3["opposite"][k] - v) > TOL for k, v in
                    (("clipped", 2), ("pooled", 1.6), ("first", 4), ("signed", 2.4))) or
                abs(e3["signed_fiber_floor"] - 0.4) > TOL):
            record("quotient_controls", seed, "E3", measured=e3)
        for regime, cell in row["regimes"].items():
            risk = cell["risk"]
            if max(cell["permutation_max_delta"], cell["gauge_max_delta"]) > TOL:
                record("quotient_controls", seed, regime,
                       permutation=cell["permutation_max_delta"], gauge=cell["gauge_max_delta"])
            if regime == "aligned":
                for arm in SIGNED:
                    # Match the same-resolution magnitude control. The scalar
                    # magnitude control uses the unit-curvature ratio of sums.
                    baseline = "magnitude_scalar" if arm == "transport_scalar" else "magnitude_only"
                    if abs(risk[arm] - risk[baseline]) > TOL:
                        record("heldout", seed, regime, arm=arm, baseline=baseline,
                               arm_risk=risk[arm], baseline_risk=risk[baseline])
                continue
            for arm in SIGNED:
                best = min(BASELINES, key=risk.get)
                if not risk[arm] < risk[best]:
                    record("heldout", seed, regime, arm=arm, baseline=best,
                           arm_risk=risk[arm], baseline_risk=risk[best],
                           excess=risk[arm] - risk[best])
                null = arm.replace("transport", "scrambled")
                if risk[best] - risk[null] > TOL:
                    record("scramble", seed, regime, arm=null, baseline=best,
                           arm_risk=risk[null], baseline_risk=risk[best],
                           gain=risk[best] - risk[null])

    counterexample = min((f for f in failures if f["gate"] == "heldout"
                          and f["regime"] != "aligned"),
                         key=lambda f: (f["seed"], REGIMES.index(f["regime"]), SIGNED.index(f["arm"])),
                         default=failures[0] if failures else None)
    return {"gates_before_parity": outcomes, "failures": failures,
            "minimal_measured_counterexample": counterexample,
            "benchmark_verdict": "PASS" if all(outcomes.values()) else "KILL"}


def cpu_setup():
    for var in ("CUDA_VISIBLE_DEVICES", "HIP_VISIBLE_DEVICES", "ROCR_VISIBLE_DEVICES"):
        os.environ[var] = ""
    for var in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
        os.environ[var] = "1"
    import torch

    if torch.version.cuda is not None or torch.version.hip is not None:
        raise RuntimeError("Run with a CPU-only PyTorch build")
    torch.set_default_device("cpu")
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    return torch


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=DEFAULT_REPO)
    parser.add_argument("--exact-only", action="store_true")
    args = parser.parse_args()
    oracle = exact_oracle()
    report = {"exact_q": oracle}
    if not args.exact_only:
        torch = cpu_setup()
        v32, v33, hashes = load_study(args.repo)
        seeds = [seed_benchmark(torch, v32, v33, seed) for seed in SEEDS]
        report.update(gates(oracle, seeds), seeds=seeds, provenance={
            "python": sys.version.split()[0], "torch": torch.__version__,
            "study_revision": REVISION, "study_source_sha256": hashes,
            "siliquant_checkout_head": git_bytes(args.repo, "rev-parse", "HEAD").decode().strip(),
            "fixture": "seeded anisotropic activations and correlated rank-16 replay updates",
            "heldout_metric": "MSE of replay update outputs in original activation units",
            "quantizer": "V3.2B E8_H64 PC-WSC; native BF16 decode promoted to float64",
            "control": "balanced calibration relative-sign randomization; original held-out unchanged",
            "aligned_gate_reference": "same-resolution magnitude-only arm",
            "strict_win_gate": "both ratio arms must beat every listed fixed and proxy baseline",
            "scramble_gate": "neither scrambled ratio arm may beat the best fixed/proxy baseline by over 1e-12",
            "paired_upper95": "percentile bootstrap over held-out replay pairs with fixed held-out activations",
            "compute_device": "cpu", "fit_dtype": "float64",
        })
    print(json.dumps(report, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
