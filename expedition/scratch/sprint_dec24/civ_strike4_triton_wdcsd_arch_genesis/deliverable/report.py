"""Validate saved evidence, render tables and create the non-self-referential seal."""

import csv
import hashlib
import json
from pathlib import Path
import statistics
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
TEMP = ROOT.parent / "replays"
NAME = "FINDINGS_WD_CSD_TRITON.md"


def check(condition, why):
    if not condition:
        raise ValueError(why)


def get(path):
    return json.loads(path.read_text())


def command(*args):
    return subprocess.check_output(args, text=True).strip()


def assemble():
    modes = ["-I -B", "-I -O -B", "-I -B -W error"]
    r4 = {
        flags: command(sys.executable, *flags.split(), str(ROOT / "verify_wd_csd.py"))
        for flags in modes
    }
    check(len(set(r4.values())) == 1, "nondeterminism")
    used = int(command("nvidia-smi", "--query-gpu=memory.used", "--format=csv,noheader,nounits"))
    check(
        used < 50 and not command("nvidia-smi", "--query-compute-apps=pid", "--format=csv,noheader"),
        "GPU busy",
    )
    host = get(TEMP / "host.json")
    timing = sorted([get(f) for f in TEMP.glob("timing-*.json")], key=lambda r: (r["case"], r["t"]))
    real = [row for f in sorted(TEMP.glob("Qwen*.json")) for row in get(f)]
    real.sort(key=lambda r: (r["model"], r["t"], r["grouped"], r["bos"]))
    verification = get(ROOT / "verification.json") + get(ROOT / "stress.json")
    check(len(real) == 24 and len(timing) == 14 and len(verification) == 58, "missing cases")
    audits = verification.copy()
    for f in real:
        check(len(f["audit"]) == f["layers"], "missing layer")
        audits.extend(f["audit"])
    for row in timing:
        for data in row["checks"].values():
            check(len(data["audit"]) == row["layers"], "replay audit")
            audits.extend(data["audit"])
        for data in row["measurements"].values():
            samples = data["nvml_samples_s_w"]
            dt = data["seconds"]
            n = data["steps"]
            check(
                97 < data["sample_hz"] < 103 and samples[0][0] <= 0 and samples[-1][0] >= dt - 1e-7,
                "poll rate or coverage",
            )
            check(abs(data["energy_ms_per_step"] * n - 1000 * dt) < 1e-7, "latency")
            check(abs(data["energy_j_per_step"] * n - data["nvml_avg_power_w"] * dt) < 1e-7, "energy")
            check(data["disclaimer"] == host["disclaimer"], "disclaimer")
            energy = 0.0
            for (start, w1), (end, w2) in zip(samples, samples[1:]):
                check(end > start, "timestamp")
                lo, hi = max(0.0, start), min(dt, end)
                if hi > lo:
                    a = w1 + (w2 - w1) * (lo - start) / (end - start)
                    b = w1 + (w2 - w1) * (hi - start) / (end - start)
                    energy += (hi - lo) * (a + b) * 0.5
            check(abs(energy - data["energy_j_per_step"] * n) < 0.001, "trace integral")
    check(
        all(
            x["worst_ub_gap"] <= 1e-5
            and x["max_error"] <= x["max_total_certificate"]
            and x["max_truncation"] <= x["max_trunc_certificate"]
            for x in audits
        ),
        "certificate",
    )
    audit = dict(
        blocks=sum(x["blocks"] for x in audits),
        heads=sum(x["heads"] for x in audits),
        calls=len(audits),
        max_ub_excess=max(x["worst_ub_gap"] for x in audits),
        max_truncation=max(x["max_truncation"] for x in audits),
        max_absolute_error=max(x["max_error"] for x in audits),
    )
    return dict(
        host=host,
        POST_EXIT_VRAM_MIB=used,
        R4=r4,
        certification=audit,
        timing=timing,
        teacher_forced=real,
        verification=verification,
    )


def flat_rows(data):
    for r in data["timing"]:
        common = {k: v for k, v in r.items() if k not in ("measurements", "checks")}
        for method, m in r["measurements"].items():
            metrics = {k: v for k, v in m.items() if k != "nvml_samples_s_w"}
            extra = {k: v for k, v in r["checks"].get(method, {}).items() if k != "audit"}
            yield dict(section="wall", method=method, **common, **metrics, **extra)
    for r in data["teacher_forced"]:
        yield dict(
            section="quality",
            case=r["model"],
            **{k: v for k, v in r.items() if k not in ("audit", "model")},
        )
    for r in data["verification"]:
        yield dict(section="oracle", **r)


def findings(data, count):
    rows = data["timing"]
    cluster = [r for r in rows if r["case"] == "cluster"]
    models = [r for r in rows if r["case"].startswith("Qwen")]
    quality = [r for r in data["teacher_forced"] if r["grouped"] and r["bos"] == "on"]
    for r in quality:
        off = next(
            f
            for f in data["teacher_forced"]
            if f["grouped"] and f["bos"] == "off" and (f["model"], f["t"]) == (r["model"], r["t"])
        )
        check(all(off[k] == r[k] for k in r if k not in ("audit", "bos")), "BOS outcomes changed")

    def both_wins(cases, ref):
        return sum(
            r["checks"]["on"]["speedup_vs_" + ref] > 1
            and r["checks"]["on"]["energy_ratio_vs_" + ref] > 1
            for r in cases
        )

    observations = [record for r in rows for record in r["measurements"].values()]
    levels = [len({point[1] for point in r["nvml_samples_s_w"]}) for r in observations]
    lines = [
        "# Certified sparse decode on the RTX 3080 Laptop",
        f"**Lower wall time and joules than SDPA** on {both_wins(cluster, 'sdpa')}/6 clustered and {both_wins(models, 'sdpa')}/6 model replays. Against dense Triton the counts are {both_wins(cluster, 'dense')}/6 and {both_wins(models, 'dense')}/6.",
        "Grouped model replays kept every block. Any measured gain there comes from kernel differences or run variation.",
        "BF16, grouped GQA, 64-token blocks, τ=18, window 128. CUDA graph wall time per layer and decode token.",
        "S = PyTorch SDPA ("
        + ", ".join(sorted(set(r["backend"] for r in rows)))
        + "), D = dense Triton, W = WD-CSD with BOS. Ratios above 1 favor W.",
        "Cold rebuilds the full index every step. W refreshes the last block, screens, compacts, decodes and merges.",
        "",
        "|Cache|T|Pruned %|S / D / W ms|S/W ×|D/W ×|S / D / W J per step|Energy S/W · D/W ×|Cold ms|",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in cluster + models:
        a = r["checks"]["on"]
        vals = r["measurements"]

        def series(k):
            return " / ".join(f"{vals[m][k]:.6g}" for m in ("sdpa", "dense", "on"))

        label = r["case"].replace("Qwen2.5-", "Qwen ")
        lines.append(
            f"|{label}|{r['t']}|{a['pruned_pct']:.6f}|{series('energy_ms_per_step')}|"
            f"{a['speedup_vs_sdpa']:.3f}|{a['speedup_vs_dense']:.3f}|{series('energy_j_per_step')}|"
            f"{a['energy_ratio_vs_sdpa']:.3f} · {a['energy_ratio_vs_dense']:.3f}|"
            f"{vals['cold']['energy_ms_per_step']:.6f}|"
        )
    lines.extend(
        [
            "",
            "### WikiText-2, 32 teacher-forced targets per prefix, all layers",
            "BOS on and off had identical fidelity and pruning. Neither policy dropped block zero.",
            "",
            "|Qwen2.5|T|Pruned %|Mean relative L2|Cosine|Max logit Δ|KL nats|Top-1 %|PPL S → W|",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for r in quality:
        lines.append(
            f"|{r['model'].split('-')[-1]}|{r['t']}|{r['pruned_pct']:.5f}|{r['mean_relative_l2']:.6g}|"
            f"{r['cosine']:.9f}|{r['max_logit_error']:.5g}|{r['kl_nats']:.6g}|{r['top1_pct']:g}|"
            f"{r['dense_ppl']:.4f} → {r['ppl']:.4f}|"
        )
    oracle = data["verification"]
    needles = [x for x in oracle if "needle_hits" in x and x["grouped"]]
    nt = sum(x["needle_trials"] for x in needles)
    check(
        all(x["needle_hits"] == x["marker_retrieved"] == x["needle_trials"] for x in needles), "needle"
    )
    nulls = [x for x in oracle if x["case"] == "gaussian"]
    check(all(x["blocks"] == x["kept"] for x in nulls), "null")
    cert = data["certification"]
    ceiling = [x["checks"]["on"]["ideal_drop_pct"] for x in models]
    first = [a for x in models for a in x["checks"]["on"]["audit"]]
    mass = statistics.mean(a["mean_first4_mass"] for a in first)
    forced = statistics.mean(a["forced_no_first4_relative_l2"] for a in first)
    scalar = max(x["pruned_pct"] for x in data["teacher_forced"] if not x["grouped"])
    lines.extend(
        [
            "",
            f"NVML returned {min(levels)}–{max(levels)} distinct wattages per interval despite frequent polling. See METHODS.md for scope and sensor limits.",
            f"Even exact per-head block maxima allow only {min(ceiling):.2f}–{max(ceiling):.2f}% removal at this margin on final queries. Per-head screening pruned at most {scalar:.5f}% over scored tokens.",
            f"The first four tokens averaged {mass:.2%} mass. Forcing their removal gave {forced:.3f} mean relative L2 across replay layers.",
            f"8K/16K/32K needle and opposite-centroid recall was {nt}/{nt} (100%). Window hits {sum(x['window_hits'] for x in needles)}, top-centroid hits {sum(x['centroid_top1_hits'] for x in needles)}. Gaussian controls kept all blocks.",
            f"FP64 audit passed 100% of {cert['blocks']:,} head-block bounds and {cert['heads']:,} head outputs over {cert['calls']} calls. CPU rational digest matched 3/3.",
            "The proof bounds truncation. Total-error checks add a separately tested numerical budget. Arithmetic alone can change predictions.",
            f"100 Hz NVML, gross board energy, one interval per arm. {data['host']['disclaimer']}. Small ratios near 1 are inconclusive.",
            f"POST_EXIT_VRAM_MIB = {data['POST_EXIT_VRAM_MIB']} (<50). SHA256SUMS covers {count} files, excluding itself.",
        ]
    )
    check(len(lines) <= 42, "line budget")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    data = assemble()
    (ROOT / "BENCH_RESULTS.json").write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")
    rows = list(flat_rows(data))
    with (ROOT / "BENCH_RESULTS.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(dict.fromkeys(k for row in rows for k in row)))
        writer.writeheader()
        writer.writerows(rows)
    paths = sorted(
        {ROOT / NAME} | {f for f in ROOT.iterdir() if f.is_file() and f.name != "SHA256SUMS"}
    )
    (ROOT / NAME).write_text(findings(data, len(paths)))
    (ROOT / "SHA256SUMS").write_text(
        "".join(f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.name}\n" for f in paths)
    )
    print(data["certification"], data["POST_EXIT_VRAM_MIB"])
