"""Independently recompute all comparisons from immutable source rows."""

from pathlib import Path
import hashlib, json, math, os, statistics
from datetime import datetime
from corpus import corpus
from horizon import audit_horizon

assert os.environ.get("CUDA_VISIBLE_DEVICES") == ""
os.chdir(Path(__file__).resolve().parent)
seeds = (17, 29, 43)
arms = ("window", "delta", "hybrid")
mixers = ("flash", "window", "delta", "ridge64", "boundary", "mixed")


def read(path):
    return json.loads(Path(path).read_text())


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def write(path, obj):
    Path(path).write_text(json.dumps(obj, indent=2, allow_nan=False) + "\n")


def close(x, y):
    assert math.isclose(x, y, rel_tol=1e-11, abs_tol=1e-11), (x, y)


def one(items):
    (item,) = items
    return item


def select(rows, **criteria):
    return [x for x in rows if all(x.get(k) == v for k, v in criteria.items())]


def validate():
    j = read("job.json")
    s = read("submission.json")
    cpu = read("cpu_checks.json")
    assert (
        s["ids"] == [j["id"]]
        and j["status"]["stage"] == "COMPLETED"
        and j["retry"] == 0
    )
    assert j["flavor"] == "l4x1" and j["timeout"] == "30m" and j["runtime_s"] <= 1800
    close(j["runtime_s"] * 0.8 / 3600, j["prorated_USD"])
    j["queue_s"] = (
        datetime.fromisoformat(j["started_at"])
        - datetime.fromisoformat(j["created_at"])
    ).total_seconds()
    rows = [
        json.loads(line[4:])
        for line in Path("job.log").read_text().splitlines()
        if line.startswith("S1B ")
    ]
    get = lambda name: one(select(rows, event=name))
    start, audit, done = map(get, ["start", "audit", "done"])
    assert not select(rows, event="error") and not done["errors"]
    assert start["source"] == s["source"] == {f: digest(f) for f in s["source"]}
    assert "L4" in start["gpu"] and not start["tf32"]
    assert done["weights"] == 0 and not done["extra_files"]
    assert (
        cpu["gradcheck"]
        and not cpu["cuda_initialized"]
        and cpu["cuda_visible_devices"] == ""
    )
    assert cpu["exact_prefix"] >= 100
    assert not [
        p
        for p in Path(".").rglob("*")
        if p.suffix in (".pt", ".pth", ".bin", ".ckpt", ".safetensors", ".onnx", ".npz")
    ]
    for r in (cpu, audit):
        assert r["reference_error"] < 1e-10 and not any(
            r["current_and_future_kv_diffs"]
        )
        assert len(r["faults"]) >= 4 and all(
            v > r["threshold"] for v in r["faults"].values()
        )
    assert set(cpu["faults"]) == set(audit["faults"])
    prior = "../strike1_ridge_rls/gate3_cpython.json"
    assert (
        digest(prior)
        == "ecb879161a8eccd0828acf84a77d463c507365d0f24883147635d2396a06e2a3"
    )
    old = read(prior)
    docs = corpus()
    for split, (_, meta) in docs.items():
        for k in ("bytes", "files", "sha256"):
            assert old["corpus"][split][k] == meta[k] == audit["corpus"][split][k]
    prefix = 0
    for r in rows:
        if r["event"] not in ["lm", "recall", "bench"]:
            continue
        assert r["seed"] in seeds
        if r["event"] == "bench":
            assert r["L"] in (4096, 8192) and r["kind"] in mixers
            assert len(r["samples"]) == 21 and min(r["samples"]) > 0
            close(statistics.median(r["samples"]), r["ms"])
            continue
        assert abs(r["parameters"] / 1579968 - 1) < 0.01
        assert (
            r["parameters"]
            == cpu["params"][r["kind"] + ("_recall" if r["event"] == "recall" else "")]
        )
        if r["kind"] == "hybrid":
            assert r["initial"] == [[0.0] * 3] * 3 and all(
                any(layer) for layer in r["gates"]
            )
        ev = r["evaluation"]
        if r["event"] == "recall":
            assert r["steps"] == 500 and r["batch"] == 2 and r["L"] == 4096
            assert ev["total"] == 512 * 48 and ev["correct"] == sum(ev["hits_by_query"])
            assert len(ev["hits_by_query"]) == 48 and abs(ev["cosine"] - 0.8) < 1e-5
            close(ev["accuracy"], ev["correct"] / ev["total"])
            if r["kind"] == "window":
                assert not ev["value_swap_max_abs"]
            continue
        n = r["L"]
        assert r["steps"] == {2048: 599, 4096: 617}[n] and r["batch"] * n == 8192
        checks = r["prefix"]
        assert len(checks["cuts"]) == len(checks["max_abs"]) and not any(
            checks["max_abs"]
        )
        prefix += len(checks["cuts"])
        for span, v in ev.items():
            lo, hi = map(int, span.split(":"))
            expected = sum(
                max(0, min(hi, len(doc) - i) - lo)
                for doc in docs["test"][0]
                for i in range(0, len(doc), n)
            )
            assert v["bytes"] == expected
            close(v["bpb"], v["bits"] / expected)
        close(ev[f"0:{n}"]["bits"], ev["0:512"]["bits"] + ev[f"512:{n}"]["bits"])
        if n == 4096:
            close(
                ev["512:4096"]["bits"], ev["512:2048"]["bits"] + ev["2048:4096"]["bits"]
            )
    assert (
        prefix >= 100
        and len(select(rows, event="bench")) == 36
        and len(select(rows, event="recall")) == 9
    )
    checks = dict(
        local_cuda_visible_devices="",
        local_cuda_initialized=False,
        cpu_exact_prefix=cpu["exact_prefix"],
        cloud_post_training_exact_prefix=prefix,
        faults_caught=len(audit["faults"]),
        cloud=audit,
        source_match=True,
        weights=0,
        job_log_sha256=digest("job.log"),
        historical_reference_sha256=digest(prior),
    )
    return j, rows, old, start, done, checks


def score(rows, old):
    result = {}
    for seed in seeds:
        subset = select(rows, seed=seed)
        hist = one(select(old["rows"], seed=seed, kind="ridge"))
        short = select(subset, event="lm", L=2048)
        assert {r["order_hash"] for r in short} == {hist["order_hash"]}
        pure = {r["kind"]: r["evaluation"]["0:2048"]["bpb"] for r in short}
        assert len(short) == len(pure)
        ref = hist["evaluation"]["bpb"]
        value = pure["repaired"]
        g1 = {
            "pass": value <= 2.77 and 3.171 - value >= 0.40,
            "historical_seed_bpb": ref,
            "bpb": pure,
            "gain_vs_3.171": 3.171 - value,
            "gain_vs_historical_seed": ref - value,
        }
        long = select(subset, event="lm", L=4096)
        assert len(long) == 3 and len({r["order_hash"] for r in long}) == 1
        bpb = {
            r["kind"]: {k: v["bpb"] for k, v in r["evaluation"].items()} for r in long
        }
        gain = {k: v - bpb["hybrid"][k] for k, v in bpb["window"].items()}
        g2 = {
            "pass": gain["0:4096"] > 0 and gain["512:4096"] >= 0.05,
            "bpb": bpb,
            "window_minus_hybrid_bpb": gain,
        }
        recall = {
            k: one(select(subset, event="recall", kind=k))["evaluation"] for k in arms
        }
        acc = {k: v["accuracy"] for k, v in recall.items()}
        g3 = {
            "pass": acc["hybrid"] >= 0.90
            and acc["window"] < 0.05
            and acc["delta"] < 0.25,
            "accuracy": acc,
            "correct": {k: v["correct"] for k, v in recall.items()},
            "total_per_arm": 24576,
            "shuffled_accuracy": {k: v["shuffled_accuracy"] for k, v in recall.items()},
        }
        timing = {}
        for n, limit in [(4096, 2.5), (8192, 1.35)]:
            ms = {
                k: one(select(subset, event="bench", L=n, kind=k))["ms"] for k in mixers
            }
            ratios = {k: v / ms["flash"] for k, v in ms.items()}
            timing[n] = {
                "pass": ratios["boundary"] <= limit,
                "limit": limit,
                "median_ms": ms,
                "relative_to_flash": ratios,
                "mixed_relative_l2": one(
                    select(subset, event="bench", kind="mixed", L=n)
                )["mixed_relative_l2"],
            }
        g4 = {"pass": all(v["pass"] for v in timing.values()), "lengths": timing}
        result[seed] = dict(
            zip(["G1b-1", "G1b-2", "G1b-3", "G1b-4"], [g1, g2, g3, g4], strict=True)
        )
    return result


def receipt(v):
    j = v["job"]
    c = v["verification"]
    by = v["seeds"]

    def triple(fn, precision=5):
        return " / ".join(f"{fn(by[s]):.{precision}f}" for s in seeds)

    def mean_gain(span):
        return statistics.mean(
            r["G1b-2"]["window_minus_hybrid_bpb"][span] for r in by.values()
        )

    def label(key):
        return key + " " + ("PASS" if v["gates"][key] else "FAIL")

    lines = [
        "# Strike 1b · "
        + v["verdict"]
        + f" · {sum(v['gates'].values())}/4 gates passed",
        "Seeds in order 17 / 29 / 43. A gate requires all three seeds. Positive LM gains mean lower BPB.",
        "The hybrid recovered distant bindings reliably. Its CPython advantage varied by seed and the boundary mixer missed both speed targets.",
        f"[HF job {j['id']}]({j['url']}) · one NVIDIA L4 · {j['queue_s']:.3f} s queued · {j['runtime_s']:.3f} s running · ${j['prorated_USD']:.6f} prorated at $0.80/h.",
        f"## {label('G1b-1')} · Pure ridge at 2,048 · target ≤2.770 BPB",
        "Repaired "
        + triple(lambda r: r["G1b-1"]["bpb"]["repaired"])
        + " BPB. Gain vs historical 3.171 is "
        + triple(lambda r: r["G1b-1"]["gain_vs_3.171"])
        + " BPB.",
    ]
    for arm, name in [("gamma", "Decay only"), ("nope", "NoPE only")]:
        data = [by[s]["G1b-1"]["bpb"].get(arm) for s in seeds]
        lines.append(
            name
            + " · "
            + " / ".join("unrun" if x is None else f"{x:.5f}" for x in data)
            + " BPB."
        )
    lines += [
        "Keeping RoPE with multi-scale decay beat the combined repair on every seed. Only seeds 17 and 43 cleared 2.770 in that isolated arm.",
        f"## {label('G1b-2')} · 376,707 held-out CPython bytes at 4,096 · 617 updates per arm",
        "| BPB | Window-512 | DeltaNet | Hybrid | Window − hybrid |",
        "|---|---|---|---|---|",
    ]
    for span in ["0:4096", "0:512", "512:2048", "2048:4096", "512:4096"]:
        cells = [triple(lambda r: r["G1b-2"]["bpb"][a][span]) for a in arms]
        cells.append(triple(lambda r: r["G1b-2"]["window_minus_hybrid_bpb"][span]))
        lines.append(
            "| [" + span.replace(":", ", ") + ") | " + " | ".join(cells) + " |"
        )
    lines += [
        "",
        f"{sum(r['G1b-2']['pass'] for r in by.values())}/3 seeds met both targets. Mean gain was {mean_gain('0:4096'):+.5f} BPB overall and {mean_gain('512:4096'):+.5f} after position 512 (target ≥0.05).",
        "Of 5,280 earlier-tile identifier repeats in the original audit, 1,353 now share a tile and 3,927 still cross resets.",
        f"## {label('G1b-3')} · 48 identifiers at cosine 0.80 · 24,576 queries per seed",
        " · ".join(
            n + " " + triple(lambda r: 100 * r["G1b-3"]["accuracy"][a], 3) + "%"
            for a, n in zip(arms, ["Window", "DeltaNet", "Hybrid"], strict=True)
        )
        + ".",
        "After shuffling definition values, hybrid accuracy fell to "
        + triple(lambda r: 100 * r["G1b-3"]["shuffled_accuracy"]["hybrid"], 3)
        + "% on 1,536 queries per seed.",
        "Targets are <5%, <25%, ≥90%, respectively. Code bytes actively write to memory. Queries span 2,049–4,095.",
        f"## {label('G1b-4')} · Synchronized mixer forward + backward · median of 21 steps",
        "| L / seed | BF16 Flash ms | Window ms | DeltaNet ms | Ridge64 ms | Boundary128 ms | Mixed ms | FP32 boundary / Flash |",
        "|---|---|---|---|---|---|---|---|",
    ]
    for n in (4096, 8192):
        for seed in seeds:
            timing = by[seed]["G1b-4"]["lengths"][n]
            cells = [f"{timing['median_ms'][a]:.3f}" for a in mixers]
            cells.append(f"{timing['relative_to_flash']['boundary']:.3f}×")
            lines.append(f"| {n} / {seed} | " + " | ".join(cells) + " |")
    lines += [
        "",
        "Limits are 2.50× and 1.35×. Mixed uses BF16 KᵀV and QW, FP32 Gram and solves.",
        "",
        "LM parameters 1,579,968 single / 1,580,265 hybrid. Fixed per-chunk decays give 64 / 249 / 2,173 token half-lives at C=128.",
        f"Exact prefixes {c['cloud_post_training_exact_prefix']} on L4 and {c['cpu_exact_prefix']} on CPU. Caught {c['faults_caught']}/6 planted faults. Local CUDA hidden and uninitialized. WEIGHTS=0.",
        "See [verdict](STAGE1B_VERDICT.json) for unrounded comparisons and [protocol](protocol.md) for controls. Verify with `sha256sum -c SHA256SUMS`.",
    ]
    assert len(lines) <= 40, len(lines)
    Path("SUMMARY_STRIKE1B_RIDGE_REPAIR.md").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    j, rows, old, start, done, checks = validate()
    by = score(rows, old)
    gates = {k: all(v[k]["pass"] for v in by.values()) for k in by[17]}
    means = {
        "pure_bpb": {
            k: statistics.mean(r["G1b-1"]["bpb"][k] for r in by.values())
            for k in ("gamma", "nope", "repaired")
            if all(k in r["G1b-1"]["bpb"] for r in by.values())
        },
        "lm_bpb": {
            a: {
                span: statistics.mean(r["G1b-2"]["bpb"][a][span] for r in by.values())
                for span in by[17]["G1b-2"]["bpb"][a]
            }
            for a in arms
        },
        "window_minus_hybrid_bpb": {
            span: statistics.mean(
                r["G1b-2"]["window_minus_hybrid_bpb"][span] for r in by.values()
            )
            for span in by[17]["G1b-2"]["window_minus_hybrid_bpb"]
        },
        "recall": {
            a: statistics.mean(r["G1b-3"]["accuracy"][a] for r in by.values())
            for a in arms
        },
    }
    verdict = dict(
        means=means,
        verdict="PASS" if all(gates.values()) else "FAIL",
        gates=gates,
        seeds=by,
        job=j,
        verification=checks,
        requirements={
            "G1b-1": "repaired <=2.77 and gain vs 3.171 >=0.40 BPB",
            "G1b-2": "Window minus hybrid BPB >0 overall and >=0.05 from 512",
            "G1b-3": "hybrid >=0.90, window <0.05, delta <0.25 at cosine 0.80",
            "G1b-4": "FP32 boundary / BF16 Flash <=2.5 at 4096 and <=1.35 at 8192",
        },
        repeat_audit=audit_horizon(),
        gamma=[0.25, 0.70, 0.96],
        weights=0,
        protocol="protocol.md",
        environment=start,
        run=done,
        counts={
            k: v["bytes"]
            for k, v in select(rows, event="lm", L=4096)[0]["evaluation"].items()
        },
        parameters=read("cpu_checks.json")["params"],
    )
    for event in ("lm", "recall", "bench"):
        write(event + ".json", select(rows, event=event))
    receipt(verdict)
    write("STAGE1B_VERDICT.json", verdict)
    print(gates)
