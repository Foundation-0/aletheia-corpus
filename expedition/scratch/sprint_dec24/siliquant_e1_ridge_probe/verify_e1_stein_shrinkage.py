#!/usr/bin/env python3
"""Fit cross-moment shrinkage on the pinned CPU calibration split."""
import argparse
from fractions import Fraction
from functools import partial
import json
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
ESTIMATORS = ("stein", "pooled_scalar_sign", "cv2")
ARMS = tuple(f"{method}_{kind}" for method in ESTIMATORS for kind in ("scalar", "spectral"))
SHRINKAGE_GRID = tuple(i / 100 for i in range(101))


def exact_jackknife_check():
    samples = tuple(map(Fraction, (-4, -1, 0, 2, 8)))
    n = len(samples)
    estimate = sum(samples) / n
    leave_one = tuple((sum(samples) - x) / (n - 1) for x in samples)
    center = sum(leave_one) / n
    jackknife = Fraction(n - 1, n) * sum((x - center)**2 for x in leave_one)
    variance_of_mean = sum((x - estimate)**2 for x in samples) / (n * (n - 1))
    if jackknife != variance_of_mean:
        raise RuntimeError("Delete-one variance disagrees with sample variance / n")
    return str(jackknife)


def moments(views):
    terms = [(s.square(), e.square(), -s * e) for s, e in views]
    return tuple(sum(components) / len(terms) for components in zip(*terms, strict=True))


def stein(torch, samples, target, *, dimensionwise):
    estimate = samples.mean(0)
    # For a sample mean, delete-one jackknife variance equals s²/n.
    variance = samples.var(0, correction=1) / len(samples)
    # Measure mean-square spread about the pooled target. The scalar uses its
    # squared distance to the pooled target, without tuning on evaluation loss.
    mean_square = (estimate - target).square()
    if dimensionwise:
        mean_square = mean_square.mean()
    safe = torch.where(mean_square > 0, mean_square, 1)
    weight = torch.where(mean_square > 0, (1 - variance / safe).clamp_min(0), 0)
    return weight * estimate + (1 - weight) * target, variance, weight


def fit(torch, cross_gain, replay, cal_w, cal_e, poles, curvature, *, scramble=False):
    views = [replay(cal_w, cal_e, poles)]
    if scramble:
        # Average both relative signs within each pair before variance or CV.
        views.append(replay(cal_w, cal_e, -poles))
    a, b, c = moments(views)
    normalized = curvature / curvature.sum()
    shrinkage_grid = c.new_tensor(SHRINKAGE_GRID)
    gains, diagnostics = {}, {}

    for kind in ("scalar", "spectral"):
        def parameters(index):
            samples = c[index]
            target = samples.mean()
            signed_target = (samples @ normalized).mean().sign() * samples.mean(0).abs().mean()
            if kind == "scalar":
                return (a[index] @ normalized).mean(), (b[index] @ normalized).mean(), \
                    samples @ normalized, target, signed_target
            return a[index].mean(0), b[index].mean(0), samples, target, signed_target

        def gain_for(aa, bb, cc):
            return cross_gain(torch, aa, bb, cc)

        aa, bb, samples, target, signed_target = parameters(slice(None))
        shrunk, variance, weight = stein(torch, samples, target, dimensionwise=kind == "spectral")
        gains[f"stein_{kind}"] = gain_for(aa, bb, shrunk).expand_as(curvature)
        gains[f"pooled_scalar_sign_{kind}"] = gain_for(aa, bb, signed_target).expand_as(curvature)
        diagnostics[kind] = {"sample_c": samples.mean(0).tolist(), "target": target.item(),
                             "signed_target": signed_target.item(), "variance": variance.tolist(),
                             "stein_retention": weight.tolist()}

        # Fit A, B, C and the target on one half. Score its complement against
        # the same diagonal calibration metric (with the pinned mode basis).
        fold_risk = []
        for train, valid in ((slice(0, None, 2), slice(1, None, 2)),
                             (slice(1, None, 2), slice(0, None, 2))):
            fa, fb, fc, ft, _ = parameters(train)
            va, vb, vc, _, _ = parameters(valid)
            grid = shrinkage_grid[:, None] if kind == "spectral" else shrinkage_grid
            gain = gain_for(fa, fb, (1 - grid) * fc.mean(0) + grid * ft)
            damping = 1 - gain
            risk = va * damping.square() + 2 * vc.mean(0) * damping * gain + vb * gain.square()
            fold_risk.append(risk @ normalized if kind == "spectral" else risk)
        chosen = SHRINKAGE_GRID[int((fold_risk[0] + fold_risk[1]).argmin())]
        cv_c = (1 - chosen) * samples.mean(0) + chosen * target
        gains[f"cv2_{kind}"] = gain_for(aa, bb, cv_c).expand_as(curvature)
        diagnostics[kind]["cv_shrinkage"] = chosen
    return gains, diagnostics


def evaluate(peel, stage, original, torch, poles, curvature, fixed, cal_w, cal_e,
             held_w, held_e, eval_x, bootstrap):
    replay = stage["replay"]
    fit_args = (torch, peel["cross_gain"], replay, cal_w, cal_e, poles, curvature)
    signed, fitted = fit(*fit_args)
    scramble, null_fitted = fit(*fit_args, scramble=True)
    magnitude, _ = fit(torch, peel["cross_gain"], replay, cal_w, cal_e, poles.abs(), curvature)

    # All gains and hyperparameters above are frozen before this point.
    baseline = peel["evaluate"](stage, original, torch, poles, curvature, fixed, cal_w, cal_e,
                                held_w, held_e, eval_x, bootstrap)
    hs, he = replay(held_w, held_e, poles)
    score = stage["score_all"]
    risks = score(hs, he, signed, eval_x)
    null_risks = score(hs, he, scramble, eval_x)
    magnitude_risks = score(hs, he, magnitude, eval_x)
    prior_risk = baseline["risk"]
    prior = prior_risk[baseline["peel"]["best_rival"]]
    oracle = baseline["peel"]["held_diagnostic_risk"]["held_full_spectral_oracle"]
    rivals = {**prior_risk, **{f"scrambled_{k}": v for k, v in null_risks.items()},
              **{f"magnitude_{k}": v for k, v in magnitude_risks.items()}}
    best = min(rivals, key=rivals.get)
    strict = rivals[best]
    baseline["stein"] = {
        "calibration": fitted, "scrambled_calibration": null_fitted,
        "heldout": {
            arm: {"risk": risks[arm], "scrambled_risk": null_risks[arm],
                  "magnitude_risk": magnitude_risks[arm], "excess_above_oracle": risks[arm] - oracle,
                  "excess_vs_prior_rival": risks[arm] - prior,
                  "excess_vs_all_rivals": risks[arm] - strict,
                  "scramble_excess_vs_prior_rival": null_risks[arm] - prior}
            for arm in ARMS},
        "full_spectral_oracle_risk": oracle, "prior_rival_budget": prior - oracle,
        "strict_rival": best, "strict_rival_budget": strict - oracle,
    }
    return baseline


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[3] / "siliquant")
    args = parser.parse_args()
    peel = runpy.run_path(str(HERE / "verify_e1_peel_q.py"))
    reference_evaluate = peel["evaluate"]
    peel["benchmark"].__globals__["evaluate"] = partial(evaluate, {**peel, "evaluate": reference_evaluate})
    report = peel["benchmark"](args.repo)
    report["exact_q"] = peel["exact_oracle"]()
    report["exact_jackknife_variance_witness"] = exact_jackknife_check()
    cells = [cell["stein"]["heldout"] for row in report["seeds"]
             for regime, cell in row["regimes"].items() if regime != "aligned"]
    counts = {arm: {
        "prior_rival_wins": sum(c[arm]["excess_vs_prior_rival"] < 0 for c in cells),
        "strict_rival_wins": sum(c[arm]["excess_vs_all_rivals"] < 0 for c in cells),
        "scrambled_beats_prior_rival": sum(
            c[arm]["scramble_excess_vs_prior_rival"] < 0
            for c in cells),
        "signed_beats_matched_scramble": sum(c[arm]["risk"] < c[arm]["scrambled_risk"] for c in cells),
    } for arm in ARMS}
    promotable = [arm for arm in ("stein_scalar", "stein_spectral")
                  if counts[arm]["strict_rival_wins"] == len(cells)
                  and counts[arm]["scrambled_beats_prior_rival"] < len(cells)]
    report["stein_anti_mixed"] = {"cells": len(cells), "arms": counts, "promotable": promotable}
    report["prior_unregularized_verdict"] = report["verdict"]
    report["verdict"] = "PROMOTE_TO_STAGE2" if promotable else "PARTIAL/HOLD"
    print(json.dumps(report, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
