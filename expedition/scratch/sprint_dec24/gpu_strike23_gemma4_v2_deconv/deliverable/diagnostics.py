"""Summarize LUT motion and the two error measures without reranking candidates."""

from statistics import mean, median
from math import sqrt
from families import *


def correlate(x, y):
    a, b = mean(x), mean(y)
    xy = sum((u - a) * (v - b) for u, v in zip(x, y, strict=True))
    scale = sqrt(sum((u - a) ** 2 for u in x) * sum((v - b) ** 2 for v in y))
    return xy / scale if scale else None


def describe(sel, curves, rows):
    import levels
    import torch

    torch.set_num_threads(2)
    codebooks = {}
    for mode in ("LUT_per_proj", "LUT_global"):
        for lam in (0.01, 1.0):
            tables = levels.books(mode, lam)
            tag = mode + "_" + str(lam)
            changes = {}
            for key, table in tables.items():
                delta = table.double() - torch.tensor(
                    levels.GAUSSIAN, dtype=torch.double
                )
                changes[key[:-4]] = dict(
                    shift=float(delta.square().mean().sqrt()),
                    changed=int((delta != 0).sum()),
                    max_abs=float(delta.abs().max()),
                    ordered=bool((table.diff() > 0).all()),
                )
            codebooks[tag] = changes
    chosen = sel["choices"]["LUT_per_proj"]
    shifts = codebooks[chosen]
    summary = {}
    for split, allstats in curves.items():
        stats = allstats[sel["source"]]["kurtosis"]
        teacher = allstats["teacher"]["kurtosis"]
        by_type = {}
        for group in ["all"] + sorted(set(k.split(".")[-1] for k in shifts)):
            keys = [k for k in shifts if group == "all" or k.split(".")[-1] == group]
            motion = [shifts[k]["shift"] for k in keys]
            activation = [stats[k]["activation"] for k in keys]
            weight = [teacher[k]["weight"] for k in keys]
            by_type[group] = dict(
                n=len(keys),
                median_activation=median(activation),
                median_weight=median(weight),
                median_shift=median(motion),
                corr_activation=correlate(activation, motion),
                corr_weight=correlate(weight, motion),
            )
        summary[split] = by_type
    comparison = {}
    for split in curves:
        comparison[split] = {}
        for tag in sel["tags"]:
            current = curves[split][tag]["layers"]
            base = curves[split]["B3"]["layers"]
            comparison[split][tag] = {
                key: dict(
                    average=mean(v[key] for v in current),
                    wins_B3=sum(
                        v[key] < w[key] for v, w in zip(current, base, strict=True)
                    ),
                )
                for key in ["relative", "mse"]
            }
    return dict(
        centroids=codebooks,
        kurtosis=summary,
        errors=comparison,
        fixed_equivalence=rows["LUT_global_1.0"] == rows["LUT_fixed"],
        ridge_differences={
            tag: sum(v["index"] != record0[k]["index"] for k, v in grid.items())
            for record0 in [record("sweep_J_local")["grid"]]
            for tag in ["J_dc"] + SCALE["GS_local"]
            for grid in [record("sweep_" + tag)["grid"]]
        },
    )
