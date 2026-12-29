"""Read the released measurements. No training, scoring or CUDA calls."""

import json
from pathlib import Path
import statistics
import sys


def diagnose(directory):
    spectrum = json.loads((directory / "layer_spectrum.json").read_text())
    report = json.loads((directory / "summary.json").read_text())
    layer = spectrum["layers"]
    # t = teacher target, q = quantized update. In units of ||t||^2,
    # orthogonal energy = 1-c^2 and parallel error = (a/c-c)^2.
    residual = []
    for r in layer:
        local = r["local"]
        for c, a in zip(local["cosine"], local["attenuation"], strict=True):
            if 0 < abs(c) < 1:
                orthogonal = 1 - c * c
                residual.append(orthogonal / (orthogonal + (a / c - c) ** 2))
    print(
        "Median fraction of local squared error left by OLS",
        statistics.median(residual),
        "across",
        len(residual),
        "nondegenerate channels",
    )
    for k in ("attenuation_mean", "cosine_mean", "dark_fraction"):
        print(
            "Median across physical layers",
            k,
            statistics.median(r["local"][k] for r in layer),
        )
    print("Visit, physical layer, relative RMSE (raw, cascade, bias)")
    for row in spectrum["trajectory"]:
        if row["visit"] in {1, 14, 38, 62, 86, 110, 124}:
            print(
                row["visit"],
                row["layer"],
                *(row[k]["relative_rmse"] for k in ("raw", "cascade", "bias")),
            )
    for split, arms in report["quality"].items():
        for name, r in arms.items():
            changes = [
                [v - b for v, b in zip(w, base, strict=True)]
                for w, base in zip(r["windows"], arms["raw"]["windows"], strict=True)
            ]
            print(
                split,
                name,
                "KL reduction (%)",
                100 * (1 - r["kl"] / arms["raw"]["kl"]),
                "lower KL windows",
                sum(row[1] < 0 for row in changes),
                "lower NLL windows",
                sum(row[0] < 0 for row in changes),
            )
    n = json.loads((directory / "nvml.json").read_text())
    for arm in n["by_arm"]:
        print(
            arm,
            "median CUDA event tok/s",
            statistics.median(
                row["event_tps"] for row in n["timed"] if row["arm"] == arm
            ),
        )


if __name__ == "__main__":
    diagnose(
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else Path(__file__).resolve().parent / "results"
    )
