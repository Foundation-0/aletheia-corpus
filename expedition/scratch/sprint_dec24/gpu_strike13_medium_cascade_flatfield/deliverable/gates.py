"""Predeclared OOD gates. Scores are raw, before temperature fitting."""

from statistics import median

CANDIDATES = ("ols", "wiener", "cascade")


def best(quality):
    return min(CANDIDATES, key=lambda k: quality["eval_ood"][k]["kl"])


def gates(quality, folds, timing):
    arm = best(quality)
    ood = quality["eval_ood"]
    reduction = 100 * (1 - ood[arm]["kl"] / ood["raw"]["kl"])
    beats = all(
        ood[arm][metric] < ood[base][metric]
        for base in ("raw", "diag_affine")
        for metric in ("kl", "ppl")
    )
    null = all(ood["null"][metric] > ood["raw"][metric] for metric in ("kl", "ppl"))
    speeds = {
        k: {w["rep"]: w["event_tps"] for w in timing if w["arm"] == k}
        for k in ("raw", arm)
    }
    if speeds["raw"].keys() != speeds[arm].keys() or len(speeds[arm]) < 3:
        raise ValueError("incomplete paired timing")
    delta = median(100 * (v / speeds["raw"][r] - 1) for r, v in speeds[arm].items())
    gap = max(folds[arm]["max_logit_diff"].values())
    size = folds[arm]["extra_weight_bytes"]
    stats = {
        "K-1": dict(
            passed=reduction >= 10 and beats and null,
            reduction_pct=reduction,
            beats_both=beats,
            null_worse=null,
        ),
        "K-2": dict(
            passed=ood["cascade"]["kl"] < ood["wiener"]["kl"],
            kl_delta=ood["cascade"]["kl"] - ood["wiener"]["kl"],
        ),
        "K-3": dict(
            passed=size == 0 and abs(delta) <= 1 and gap < 1e-4,
            extra_weight_bytes=size,
            paired_median_delta_pct=delta,
            max_logit_diff=gap,
            pairs=len(speeds[arm]),
        ),
    }
    verdict = "PROMOTE" if all(v["passed"] for v in stats.values()) else "NO_RELEASE"
    return dict(best=arm, gates=stats, verdict=verdict)
