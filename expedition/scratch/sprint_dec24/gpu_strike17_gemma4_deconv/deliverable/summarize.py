"""Format tables without rounding the values used for gates."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import *


def tables():
    a = read(RES / "audit.json")
    winner = a["winner"]
    print(
        "| Arm | Validation KL | Wiki 2K | Wiki 16K | GSM8K | ARC-C | Wins / 24 | Exact GSM, ARC / 8 |"
    )
    print("|---|---:|---:|---:|---:|---:|---:|---:|")
    for name, m in a["arms"].items():
        v = a["selection"]["arms"].get(name)
        val = format(v["validation"]["kl"], ".7f") if v else "n/a"

        def cell(z):
            return f"{z['kl']:.6f} / {z['ppl']:.3f} / {z['top1_pct']:.2f}"

        print(
            "|",
            name,
            "|",
            val,
            "|",
            " | ".join(cell(m[k]) for k in ("wiki", "long", "math", "arc")),
            "|",
            m["wins24"],
            "|",
            m["math"]["exact16"],
            ",",
            m["arc"]["exact16"],
            "|",
        )
    print()
    print(
        "| Arm | tok/s | PyTorch peak MiB | NVML peak MiB | nvml_avg_power_w | energy_j_per_tok | energy_tok_per_j | energy_wh_run |"
    )
    print("|---|---:|---:|---:|---:|---:|---:|---:|")
    for arm in ("A", "winner"):
        s = a["speed"][arm]
        print(
            "|",
            winner if arm == "winner" else arm,
            "|",
            " | ".join(
                format(s[k], ".6f")
                for k in (
                    "tok_s",
                    "pytorch_peak_mib",
                    "nvml_peak_mib",
                    "nvml_avg_power_w",
                    "energy_j_per_tok",
                    "energy_tok_per_j",
                    "energy_wh_run",
                )
            ),
            "|",
        )
    print()
    print(
        (A / "FINDINGS.md")
        .read_text()
        .split("Provisional Uncontrolled")[1]
        .split("\n\n")[0]
        .join(["Provisional Uncontrolled", ""])
    )
    print()
    for k in ("wiki", "long", "math", "arc"):
        row = a["arms"][winner][k]
        print(k, row["reduction_pct"], row["wins"])
    print(a["failed"])
    print(a["model_sha256"], sha(HERE / "SHA256SUMS"))


if __name__ == "__main__":
    tables()
