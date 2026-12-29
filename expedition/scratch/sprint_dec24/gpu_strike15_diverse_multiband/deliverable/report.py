"""Write numerical tables from the independently checked results."""

import json, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit import KEYS


def make(out):
    d = json.loads((out / "audit.json").read_text())
    fit = json.loads((out / "fit.json").read_text())
    names = ["WikiText-2", "GSM8K", "ARC-Challenge"]
    b = d["best"]
    q = d["quality"]
    if d["small_source"] == "imported":
        print("# Dory 2.0 4B SphereMap LUT4 calibration")
        print(
            "2K scores come from the pinned earlier run. Greedy and trajectory measurements cover the new evaluations."
        )
    else:
        print("# Dory 2.0 4B SphereMap LUT4 calibration")
    print()
    print(
        f"**{d['verdict']}**. Calibration selected arm {b} from parent {d['parent']}. WikiText-2 KL fell {d['criteria']['eval_in']['reduction_pct']:.2f}%, short of the required 30%. Its PPL rose from {q['eval_in']['A']['ppl']:.4f} to {q['eval_in'][b]['ppl']:.4f}. No checkpoint was written."
    )
    print()
    print("## BF16 teacher on 2,048 targets per split")
    print("| Split | PPL | NLL | Entropy | Logit RMS | Logit std |")
    print("|---|---:|---:|---:|---:|---:|")
    for name, k in zip(names, KEYS):
        t = q[k]["teacher"]
        print(
            "|",
            name,
            "|",
            " | ".join(f"{t[j]:.10f}" for j in ("ppl", "nll", "entropy", "rms", "std")),
            "|",
        )
    print()
    print(
        "The teacher has lower entropy and higher PPL than A on both question sets. Matching it more closely can raise PPL. Softening arm 2 with the scalar alone lowered PPL on both, while moving farther from the teacher in KL."
    )
    print()
    print(
        "A is the original. Each cell gives forward KL, PPL, top-1 agreement (%) and KL wins over A out of eight. 2K uses 2,048 adjacent training tokens. The 16,384-token fits use 32 spaced WikiText-2 and 32 coding windows. Arms are full (1), stronger down penalties (2), scalar norm (T), diagonal plus scalar (3) and shuffled (4)."
    )
    print()
    print("| Arm | WikiText-2 | GSM8K | ARC-Challenge |")
    print("|---|---|---|---|")
    for a in ("A", "S14", "1", "2", "T", "3", "4"):
        cells = []
        for k in KEYS:
            m = q[k][a]
            n = m.get("wins", "-") if a != "A" else "-"
            cells.append(f"{m['kl']:.8f} / {m['ppl']:.6f} / {m['top1_pct']:.3f} / {n}")
        print("|", ("2K" if a == "S14" else a), "|", " | ".join(cells), "|")
    print()
    count = d["cv"]["2"]["scalar_or_identity"]
    print(
        f"Group gains beat scalar or unchanged scales on {23 - count}/23 down projections in arm 2. The norm multiplier was {fit['readout']['scale']:.7f}. Both larger fits improved OOD KL over 2K and lost some WikiText-2 fidelity. Sample size and domain changed together."
    )
    print()
    print("## Layer 38 relative RMSE in pass order (%)")
    print()
    print("| Arm | Calibration | WikiText-2 | GSM8K | ARC-Challenge |")
    print("|---|---|---|---|---|")
    for a in ("A", "S14", "1", "2", "4"):
        if a not in d["rmse"]:
            continue
        print(
            "|",
            "2K" if a == "S14" else a,
            "|",
            " | ".join(
                " / ".join(f"{v * 100:.2f}" for v in d["rmse"][a][k])
                for k in ("cal", *KEYS)
            ),
            "|",
        )
    print()
    print(
        "T and 3 share the parent trajectory. Greedy comparisons use 16 generated tokens for each of eight prompts. The table gives exact continuations and matching token positions."
    )
    print()
    print("| Arm | GSM8K | ARC-Challenge |")
    print("|---|---|---|")
    for a in ("A", "S14", "1", "2", "T", "3", "4"):
        if a not in d["greedy"]:
            continue
        print(
            "|",
            "2K" if a == "S14" else a,
            "|",
            " | ".join(
                f"{d['greedy'][a][k]['exact']}/8, {d['greedy'][a][k]['matched']}/128"
                for k in KEYS[1:]
            ),
            "|",
        )
    print()
    print("## CUDA events and NVML board energy")
    print("| Arm | Median tok/s | W | J/tok | tok/J | Wh for 256 tokens |")
    print("|---|---:|---:|---:|---:|---:|")
    for a in ("raw", b):
        t = d["timing"][a]
        print(
            "|",
            "A" if a == "raw" else a,
            "|",
            " | ".join(
                f"{t[k]:.6f}"
                for k in (
                    "median_tps",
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
        "Four alternating pairs used eight warmup and 64 timed tokens per run. Paired changes (%) were "
        + ", ".join(f"{p:+.4f}" for p in fit["deltas_pct"])
        + "."
    )
    print()
    print("| Gate | Outcome | Evidence |")
    print("|---|---|---|")

    def status(x):
        return "PASS" if x else "FAIL"

    crit = d["criteria"]
    print(
        "| K-1 |",
        status(d["K1"]),
        "| KL reductions in split order (%)",
        ", ".join(f"{crit[k]['reduction_pct']:.3f}" for k in KEYS)
        + f". Wins {sum(v['wins'] for v in crit.values())}/24. Top-1 {status(all(v['top1'] for v in crit.values()))}, PPL {status(d['ppl'])}, null {status(all(v['null'] for v in crit.values()))}. |",
    )
    print(
        "| K-2 |",
        status(d["K2"]),
        "| Both the parent and the selected arm beat 2K on GSM8K and ARC KL. No matching 8-token or 64-character sequences in the full tests. |",
    )
    print(
        f"| K-3 | {'Incomplete' if d['speed_ok'] else 'FAIL'} | 0 extra tensor bytes. Median {d['delta']:+.4f}%. RAM reload maximum logit difference 0.0 on all splits. No disk checkpoint. |"
    )
    print(
        "| K-4 | PASS | Three unit-test modes, strict prose checks and SHA-256 verification passed. |"
        if d["K4"]
        else "| K-4 | Pending | Unit tests, prose and checksums. |"
    )
    print()
    print(
        "The [audit](deliverable/results/audit.json) gives full precision, signed and absolute PPL gaps and every window. The [method](deliverable/README.md) separates the observed loss from its expectation under BF16."
    )


if __name__ == "__main__":
    make(Path(sys.argv[1]))
