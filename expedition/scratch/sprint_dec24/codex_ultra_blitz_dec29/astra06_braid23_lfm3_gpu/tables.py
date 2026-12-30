"""Deterministic display tables from the sealed GPU receipts."""

from pathlib import Path
import math, json, statistics as st

R = Path(__file__).resolve().parent / "receipts"


def get(name):
    return json.loads((R / (name + ".json")).read_text())["result"]


names = ["wiki", "python", "arabic"]
arms = json.loads((R.parent / "PREREGISTRATION.json").read_text())["braid2"]["arms"]
birtharms = [
    "static",
    "unpaired",
    "global_cosine",
    "reset_cosine",
    "df_eff",
    "paired",
    "shuffled",
    "dead",
]


def table(header):
    print("\n| " + " | ".join(header.split()) + " |")
    print("|" + "---|" * len(header.split()))


def row(*xs):
    print("| " + " | ".join(str(x) for x in xs) + " |")


def power(ds):
    t = sum(d["wall_s"] for d in ds)
    n = sum(d["tokens"] for d in ds)
    j = sum(d["energy_wh_run"] * 3600 for d in ds)
    return [
        f"{t:.5f}",
        f"{n / t:.3f}",
        f"{j / t:.3f}",
        f"{j / n:.8f}",
        f"{n / j:.4f}",
        f"{j / 3600:.7f}",
    ]


def kernel():
    d = get("kernel")
    print(
        "\n## A. Paired throughput and NVML receipts\n\nA is the original Gaussian kernel. B uses the fixed buffer with a matching 2 ↔ 13 swap. Each bank unit replays all 153 projections at batch one. Only the cached rows measure autoregressive tokens."
    )
    table("Scope Pair Path ms/unit s units/s W J/unit units/J Wh")
    for mode in ["cached", "bank"]:
        for i, (pair, order) in enumerate(
            zip(d["metrics"][mode]["pairs"], ["AB", "BA", "AB"])
        ):
            for k in order:
                rec = pair[k]
                row(mode, i + 1, k, f"{rec['latency_ms']:.5f}", *power([rec]))


def studies():
    w = {n: get(n + "_warm") for n in names}
    c = {n: get(n + "_cold") for n in names}
    print(
        "\n## B. Full-vocabulary LFM3 scores and energy\n\nEach lineage contributes 512 test targets. Aggregates pool tokens and joules, sum wall time and take exp of the pooled NLL. Cold is the maximum absolute logit difference over all targets and 128,000 vocabulary entries. Each time interval includes cached backbone, receiver where applicable and chunked head. It excludes calibration, disk I/O, scoring and the cold replay."
    )
    for src in ["pooled"] + names:
        print("\n### " + src.capitalize())
        table("Arm KL NLL PPL Cold s tok/s W J/tok tok/J Wh")
        for k in arms:
            ns = names if src == "pooled" else [src]
            ds = [w[n]["arms"][k] for n in ns]
            delta = max(c[n]["arms"][k]["logits"]["max_abs_diff"] for n in ns)
            a, b = [st.mean(x["test"][key] for x in ds) for key in ["kl", "nll"]]
            row(
                k,
                f"{a:.9f}",
                f"{b:.7f}",
                f"{math.exp(b):.5f}",
                delta,
                *power([x["power"] for x in ds]),
            )
    print(
        "\n### Window and covariance diagnostics\n\nR equals (reflected KL − raw KL) / |M2 KL − raw KL|. Counts are strict KL wins out of eight. The centered solve uses 3,072 calibration positions and 32 teacher output rows of the last feedforward input projection. MSE is measured on those calibration positions."
    )
    table(
        "Study ΔKL Drop_% M2<raw Ref<raw Ref<M2 Shuffle<raw Reverse<U7 R MSE_pre MSE_post Max_residual"
    )
    for n in names:
        d = w[n]["arms"]
        keys = [
            "raw_lut4",
            "m2_cov",
            "reflected_null",
            "shuffled_null",
            "reversed_null",
            "u7_observer",
        ]
        a, b, r, s, t, u = [d[k]["test"] for k in keys]

        def wins(x, y):
            return sum(i < j for i, j in zip(x["window_kl"], y["window_kl"]))

        delta = a["kl"] - b["kl"]
        cov = w[n]["covariance"]
        row(
            n,
            f"{delta:.9f}",
            f"{100 * delta / a['kl']:.4f}",
            wins(b, a),
            wins(r, a),
            wins(r, b),
            wins(s, a),
            wins(t, u),
            f"{(r['kl'] - a['kl']) / abs(delta):.5f}",
            *[f"{cov[k]:.6g}" for k in ["before", "after", "normal_error"]],
        )
    print(
        "\n### Validation and supplementary WikiText\n\nAll columns are forward KL. The two extra WikiText columns use the table-aware batched prefill path on fresh test spans. They contain 8 × 256 and 32 × 512 independent contexts respectively. The pp columns use 100 × (best control KL − arm KL) / raw KL, with the best taken across raw, EMA and blind pair."
    )
    table("Arm Wiki_val Python_val Arabic_val Wiki2K Wiki16K pp_2K pp_16K")
    d = w["wiki"]["arms"]

    def extra(k):
        return [d[k]["supplement"][s]["kl"] for s in ("256", "512")]

    best = list(map(min, zip(*(extra(k) for k in arms[:3]))))
    for k in arms:
        row(
            k,
            *[f"{w[n]['arms'][k]['val']['kl']:.8f}" for n in names],
            *[f"{v:.9f}" for v in extra(k)],
            *[
                f"{100 * (b - v) / a:.4f}"
                for b, v, a in zip(best, extra(k), extra("raw_lut4"))
            ],
        )
    print(
        "\n### Observer checks\n\nEach entry gives the maximum absolute FP64 discrepancy between serial recurrence and doubling scan. The last column is the maximum contraction factor across the three applications."
    )
    table("Study U7 Braid Reversed α_max")
    for n in names:
        scans = [
            w[n]["arms"][k]["scan"]
            for k in ["u7_observer", "braid_obs_m2", "reversed_null"]
        ]
        row(
            n,
            *[f"{s['discrepancy']:.6e}" for s in scans],
            f"{max(s['max_alpha'] for s in scans):.10f}",
        )


def births():
    d = get("birth")
    print(
        "\n## C. Paired birth and controls\n\nAll nine backbone runs use 2,048 training graphs and 1,024 held-out graphs. Each timed arm processes 16,384 supervised targets, half byte predictions and half binary queries. Timing covers the cached-feature training loop. Static only evaluates loss. Each row below pools all nine runs with equal weight per run. KL compares frozen pre-birth byte predictions to the final byte predictions. Graph calibration uses binary Brier score."
    )
    table(
        "Arm ΔL₀_mean Joint Byte_NLL Byte_PPL KL Graph_NLL Correct/9216 Brier s targets/s W J/target targets/J Wh"
    )
    for k in birtharms:
        ds = [z["arms"][k] for n in names for z in d[n].values()]

        def mean(key):
            return st.mean(x[key] for x in ds)

        row(
            k,
            f"{st.mean(x['birth']['shock'] for x in ds):.8g}",
            f"{mean('joint'):.7f}",
            f"{mean('nll'):.7f}",
            f"{math.exp(mean('nll')):.5f}",
            f"{mean('kl_base'):.8f}",
            f"{mean('graph_nll'):.6f}",
            sum(x["correct"] for x in ds),
            f"{mean('brier'):.6f}",
            *power([x["power"] for x in ds]),
        )
    print(
        "\n### First step on the paired arm\n\nThe bound is the finite-step curvature allowance before the 10⁻¹² numerical tolerance. Held errors count unequal FP64 logits at birth. The unpaired shock is the signed change in the first minibatch loss."
    )
    table(
        "Study Seed ΔL₀ Held_errors ‖Jᵀg‖² Linear Actual Remainder Bound Unpaired_ΔL₀"
    )
    for n in names:
        for seed, v in d[n].items():
            z = v["arms"]["paired"]["birth"]
            row(
                n,
                seed,
                z["shock"],
                z["held_bit_errors"],
                *[
                    f"{z[k]:.10e}"
                    for k in ["g2", "predicted", "actual", "residual", "bound"]
                ],
                f"{v['arms']['unpaired']['birth']['shock']:.7f}",
            )
    print(
        "\n### Held-out results by seed\n\nEach cell gives joint held-out loss and correct graph answers out of 1,024. Joint loss averages byte and graph cross-entropy. Each run uses the same tasks and batches across all eight arms."
    )
    table("Study Seed " + " ".join(birtharms))
    for n in names:
        for seed, v in d[n].items():
            row(
                n,
                seed,
                *[
                    f"{v['arms'][k]['joint']:.6f} · {v['arms'][k]['correct']}"
                    for k in birtharms
                ],
            )
    print(
        "\n### Paired arm against the strongest static or learning-rate control\n\nThe control minimizes joint loss across static, global cosine tail and reset cosine. A win also requires all 1,024 answers correct and the paired time within 5% of that control."
    )
    table(
        "Study Seed Byte_train Byte_test Paired_NLL Paired_s W targets/J Control Δloss_control−paired Time_ratio Pass"
    )
    for n in names:
        for seed, v in d[n].items():
            a = v["arms"]
            p = a["paired"]
            k = min(
                ["static", "global_cosine", "reset_cosine"], key=lambda x: a[x]["joint"]
            )
            b = a[k]
            delta = b["joint"] - p["joint"]
            q = p["power"]["wall_s"] / b["power"]["wall_s"]
            row(
                n,
                seed,
                v["train_bytes"],
                v["test_bytes"],
                f"{p['nll']:.7f}",
                f"{p['power']['wall_s']:.6f}",
                f"{p['power']['nvml_avg_power_w']:.3f}",
                f"{p['power']['energy_tok_per_j']:.3f}",
                k,
                f"{delta:.8f}",
                f"{q:.4f}",
                delta > 0 and abs(q - 1) <= 0.05 and p["correct"] == 1024,
            )


def device():
    print(
        "\n## D. Guard and teardown\n\nMemory is in MiB. NVML values are sampled, while allocator peaks are high-water marks. Live bytes are taken after releasing tensors and emptying the allocator. Each log records the final process-exit check."
    )
    table("Receipt Peak_allocated Peak_reserved NVML_peak Live_bytes Post_exit")
    for f in sorted(R.glob("*.json")):
        m = json.loads(f.read_text())["meta"]
        post = f.with_suffix(".log").read_text().split("post_exit_mib=")[-1].split()[0]
        row(
            f.stem,
            *[
                f"{m[k] / 2**20:.2f}"
                for k in ("peak_allocated", "peak_reserved", "peak_nvml")
            ],
            m["cleanup_bytes"],
            post,
        )


if __name__ == "__main__":
    kernel()
    studies()
    births()
    device()
