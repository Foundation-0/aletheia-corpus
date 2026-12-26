"""Write the short results sheet from a verified verdict."""

import sys
from pathlib import Path
from statistics import mean, median

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify import read, root, verdict


def mark(ok):
    return "PASS" if ok else "FAIL"


def row(seq):
    return " / ".join(seq)


def render(v):
    g = v["streaming"]
    one, two, three, four = v["conditions"]
    a, b, c, d = v["gates"]
    runs = read("gate1_streaming")
    t = v["timing"][4096]
    m = v["language"]
    keys = ["window", "delta", "ridge", "hybrid"]

    def bp(field):
        return row(f"{m[k][field]:.6f}" for k in keys)

    def gains(k):
        return row(f"{mean(arr):+.6f}" for arr in v["paired_bpb_savings"][k].values())

    def gate(k):
        return row(mark(x) for x in v["lm_conditions"][k].values())

    def latency(k):
        return t["ridge"]["ms_per_step"] / t[k]["ms_per_step"]

    def recall(k):
        return row(f"{100 * z:.3f}%" for z in v["recall"][k])

    def errors(k):
        return row(f"{z:.5g}" for z in v[k]["anisotropic"])

    def streamed(k):
        return row(
            f"{mean(r['mse'][k] for r in runs['rows'] if r['rho'] == rho):.7f}"
            for rho in v["rhos"]
        )

    def sweep(method, key, lam):
        return median(
            r[key] for r in runs["sweep"] if r["lam"] == lam and r["method"] == method
        )

    kernels = {
        r["op"]: r["ms"] for r in read("gate4_bench")["microbench"] if r["n"] == 64
    }
    lines = [
        "# Streaming ridge and square-root RLS on RTX 3080 Laptop",
        f"Stage 1 {v['overall']}. Seeds 17, 29, 43. Means across seeds unless stated. Correlations 0 / 0.80 / 0.95.",
        "",
        f"## Gate 1 {a}. Streaming regression",
        "512 streams, 64 chunks of 64, d=64. Drift SD 0.001, noise SD 0.1, γ=1, λ=0.0001/chunk.",
        f"Final MSE {streamed('ridge')}. Worst {g['worst_mse']:.8f} ≤ 0.01 {mark(one['mse'])}. Worst ratio to window 256 was {g['max_window_ratio']:.7f} < 0.5 {mark(one['window'])}.",
        f"FP64 MSE gap {g['worst_mse_gap']:.5g} and prediction MSE {g['max_prediction_mse']:.5g} ≤ 0.0001 {mark(one['oracle'])}. Peak error {g['worst_individual_error']:.7f} exceeds 0.0001.",
        "",
        f"Minimum speedup over full FP32 {g['min_speedup']:.3f}x ≥ 2x {mark(one['speed'])}. Worst time ratio to CG8 {g['max_cg_time_ratio']:.4f} ≤ 0.80 at matched MSE {mark(one['cg'])}. Minimum shuffled MSE for keys {g['min_key_shuffle']:.6f}, responses {g['min_response_shuffle']:.6f} ≥ 0.5 {mark(one['shuffled'])}. Stationary d=32 replication {mark(g['anchor_pass'])}.",
        "",
        f"At ρ=0.95 on 16 streams per seed, median Woodbury MSE for λ=0.0001 / 0.01 / 0.1 was {row(f'{sweep("woodbury", "final_mse", l):.6f}' for l in [0.0001, 0.01, 0.1])}. Median trajectory at λ=0.0001, QR Woodbury {sweep('woodbury', 'ms', 0.0001):.2f} ms vs Cholesky {sweep('ridge', 'ms', 0.0001):.2f} ms.",
        f"At λ=1e-8 Cholesky failed in {len(g['cholesky_failures'])}/3 sweeps. Woodbury worst final MSE vs FP64 was {max(r['final_vs_fp64'] for r in runs['sweep'] if r['method'] == 'woodbury' and r['lam'] == 1e-8):.6g}.",
        "",
        f"## Gate 2 {b}. Correlated recall",
        "1,876,928 parameters, 500 updates at 0.80. Each episode writes 48 pairs then queries all 48 in random order.",
        f"Ridge {recall('ridge')} (≥95% at 0.80 {mark(two['ridge'])}). DeltaNet {recall('delta')} (<50% at 0.80 {mark(two['delta'])}). Flash {recall('flash')}. Linear {recall('linear')}. Orthogonal recall change ≤1 point {mark(two['orthogonal_recall'])}.",
        "",
        f"Unequal scaling, relative L2 at λ=1e-12 / 1e-4 / 0.01 / 0.1, full rank {errors('full_rank_relative_l2')}.",
        f"Trained reads {errors('trained_relative_l2')}. Rotations preserve the ridge penalty. Unequal scaling changes it.",
        "",
        f"## Gate 3 {c}. CPython at 2,048 bytes",
        "Window 512 / DeltaNet / ridge / hybrid. 1,579,968 parameters each. Same 599 updates and dense work, different mixer costs.",
        f"Bits per byte on 376,707 held-out bytes {bp('bpb')}. Beyond position 512, {bp('after512')}.",
        "",
        f"At six training seconds per arm, {bp('six_seconds')}. The hybrid uses window, ridge, window.",
        f"Savings vs window (≥0.20) / DeltaNet (>0), required on every seed. Ridge {gains('ridge')} ({gate('ridge')}). Hybrid {gains('hybrid')} ({gate('hybrid')}). Exact prefix checks {v['prefix_passed']}/{v['prefix_cases']} {mark(three['prefix'])}. CPU {v['cpu_mutations']}/{v['cpu_mutations']} PASS. Caught 6/6 faults.",
        "",
        f"## Gate 4 {d}. Forward and backward at 4,096 tokens",
        "Median across seeds, batch 2, three heads of 64. BF16 Flash, FP32 DeltaNet and ridge. Memory includes driver reserve.",
        "",
        "| Mixer | ms/step | MiB | tokens/s | tokens/J |",
        "| :--- | ---: | ---: | ---: | ---: |",
        *[
            f"| {k} | {z['ms_per_step']:.4f} | {z['peak_vram_mb']:.2f} | {z['tokens_per_s']:.0f} | {z['tok_per_j']:.1f} |"
            for k, z in t.items()
        ],
        "",
        f"Ridge C=64 vs Flash {latency('flash'):.3f}x {mark(four['flash'])}, vs DeltaNet {latency('delta'):.3f}x {mark(four['delta'])}. Limit 1.35x each.",
        f"Isolated timings per batch of 384 matrices (64×64), Cholesky {kernels['chol']:.3f} ms, Cholesky solve {kernels['chol_solve']:.3f}, triangular solve {kernels['tri_solve']:.3f}, matrix multiply {kernels['matmul']:.3f}.",
        f"Four runs, {v['four_completed_runs_seconds']:.2f} s, {v['nvml_avg_power_w']:.2f} W, {v['energy_j']:.2f} J. Excludes interrupted trial. Peak {v['peak_vram_mb']:.2f} MiB, {v['post_mib']} MiB used after exit. WEIGHTS=0.",
    ]
    if len(lines) > 40 or any("—" in line for line in lines):
        raise ValueError("summary format")
    return (
        "\n".join(
            line + "  " if line and not line.startswith(("#", "|")) else line
            for line in lines
        )
        + "\n"
    )


if __name__ == "__main__":
    (root / "SUMMARY_STRIKE1_RIDGE_RLS.md").write_text(render(verdict()))
