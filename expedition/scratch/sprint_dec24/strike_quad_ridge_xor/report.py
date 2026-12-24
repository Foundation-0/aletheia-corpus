"""Validate the numerical record and generate the verdict, receipt, and manifest.

Pure standard-library postprocessing. Never imports the training code.
"""

import hashlib
import json
import math
import os
import statistics
from pathlib import Path

os.chdir(Path(__file__).resolve().parent)
assert os.environ.get("CUDA_VISIBLE_DEVICES") == ""
seeds = (17, 29, 43)
arms = ("window", "delta", "lin", "quad")
lengths = (2048, 4096)
eps = 0.05


def digest(name):
    return hashlib.sha256(Path(name).read_bytes()).hexdigest()


def read(name):
    return json.loads(Path(name).read_text())


def put(name, body):
    assert "/home/" not in body
    Path(name).write_text(body.rstrip() + "\n")


rows = [json.loads(line) for line in Path("events.jsonl").read_text().splitlines()]


def of(kind):
    return [e for e in rows if e["event"] == kind]


def single(kind):
    (e,) = of(kind)
    return e


meta = read("job.json")
assert meta["stage"] == "COMPLETED" and meta["flavor"] == "l4x1" and meta["retry"] == 0
start, done = single("start"), single("done")
assert start["source"] == read("submission.json")["source"] == digest("strike.py")
assert (
    start["gpu"] == "NVIDIA L4"
    and done["weights"] == 0
    and not done["extra_files"]
    and not done["errors"]
    and not of("error")
)
corpus = single("corpus")["meta"]
assert (
    corpus["test"]["bytes"] == 376707
    and corpus["test"]["sha256"]
    == "f119becbb5de0f350bc964691bfc2e65f43a5ed0e78f4aa95e39bbb3a3360ad1"
)
assert (
    corpus["train"]["bytes"] == 4749444
    and corpus["train"]["sha256"]
    == "377f643c8c1eed09591a6991ce0017b7e73a6accd5c33c3b6827bbbeeaf9ec1b"
)
xor = of("xor")
cells = {(e["d"], e["n"], e["seed"]): e for e in xor}
assert len(xor) == len(cells) == 12 and set(cells) == {
    (d, n, s) for d in (32, 64) for n in (2, 8) for s in seeds
}


def accurate(e, arm, control="live"):
    return e[control][arm]["accuracy"]


for e in xor:
    assert e["episodes"] == 256 and set(e["live"]) == set(arms)
    assert e["query_positions"][0] == 2049 and e["query_positions"][-1] == 4095
    assert set(e["perturbations"]) == {"gain3", "variable_gain", "mirror"}
    assert set(e["decoys"]) == {"shuffle", "deranged", "cross_episode"}
    assert e["decoys"]["deranged"]["unchanged"] == 0
    for r in [
        *e["live"].values(),
        *e["fixed"].values(),
        *e["perturbations"].values(),
        *(d[k] for d in e["decoys"].values() for k in ["live", "fixed"]),
    ]:
        assert (
            r["total"] == 256 * e["n"] ** 2 and r["hits"] / r["total"] == r["accuracy"]
        )
    e["conditions"] = {
        a: accurate(e, a) < limit for a, limit in zip(arms, (0.05, 0.15, 0.15))
    }
    e["conditions"].update(
        quad=accurate(e, "quad") >= 0.9,
        shuffle=e["decoys"]["shuffle"]["live"]["accuracy"] < 0.05,
    )
    e["pass"] = all(e["conditions"].values())
decoy_ok = all(e["conditions"]["shuffle"] for e in xor)
g1 = all(e["pass"] for e in xor)
pert = [p for e in xor for p in e["perturbations"].values()]
gauge = dict(
    max_drop_pp=max(p["drop_pp"] for p in pert),
    max_fixed_drop_pp=max(p["fixed_drop_pp"] for p in pert),
    max_score_change=max(p["max_score_change"] for p in pert),
    max_fixed_score_change=max(p["fixed_score_change"] for p in pert),
    disagreements=sum(p["prediction_disagreements"] for p in pert),
    queries=sum(p["total"] for p in pert),
    max_det_error=max(abs(e["det"] + 1) for e in xor),
    max_orthogonality_error=max(e["orthogonality_error"] for e in xor),
)
g2 = (
    max(gauge["max_drop_pp"], gauge["max_fixed_drop_pp"]) <= 1
    and max(gauge["max_det_error"], gauge["max_orthogonality_error"]) < 1e-10
)

runs = of("lm")
lm = {(e["L"], e["seed"], e["kind"]): e for e in runs}
assert len(lm) == len(runs) == 27


def kinds(L):
    return arms + (("hybrid",) if L == 4096 else ())


def metric(L, s, a, lo=0, hi=None):
    return lm[L, s, a]["evaluation"][f"{lo}:{hi or L}"]["bpb"]


def vector(L, a, lo=0):
    return [metric(L, s, a, lo) for s in seeds]


reference = read("strike1b_reference.json")
assert len(reference) == 6 and {(r["seed"], r["L"]) for r in reference} == {
    (seed, L) for seed in seeds for L in lengths
}
replication = []
for r in reference:
    length, seed = r["L"], r["seed"]
    assert all(
        lm[length, seed, a]["order_hash"] == r["order_hash"] for a in kinds(length)
    )
    replication.append(
        dict(
            seed=seed,
            L=length,
            order_match=True,
            full_bpb_change={
                a: metric(length, seed, a) - v
                for a, v in r["reference_full_bpb"].items()
            },
        )
    )
comparisons = []
prefix = []
for L in lengths:
    counts = set()
    for s in seeds:
        block = [lm[L, s, a] for a in kinds(L)]
        assert len({e["order_hash"] for e in block}) == 1
        for e in block:
            assert abs(e["parameters"] / 1579968 - 1) < 0.001
            assert e["steps"] == {2048: 599, 4096: 617}[L] and e["batch"] * L == 8192
            evaluation = e["evaluation"]
            full, first, tail = [evaluation[k] for k in [f"0:{L}", "0:512", f"512:{L}"]]
            assert full["bytes"] == first["bytes"] + tail["bytes"] == 376707
            counts.add(tail["bytes"])
            assert math.isclose(
                full["bits"], first["bits"] + tail["bits"], rel_tol=1e-12
            )
            assert all(
                math.isfinite(v["bpb"]) and v["bpb"] == v["bits"] / v["bytes"]
                for v in evaluation.values()
            )
            cuts = e["prefix"]["cuts"]
            assert len(set(cuts)) == len(cuts) == len(e["prefix"]["max_abs"])
            prefix.extend(e["prefix"]["max_abs"])
        for lo in (0, 512):
            q = metric(L, s, "quad", lo)
            lin, delta = [metric(L, s, a, lo) - q for a in ("lin", "delta")]
            comp = dict(
                L=L,
                seed=s,
                start=lo,
                lin_minus_quad=lin,
                delta_minus_quad=delta,
                quad_pass=lin >= 0 and delta > 0,
            )
            if L == 4096:
                margin = metric(L, s, "window", lo) - metric(L, s, "hybrid", lo)
                comp.update(window_minus_hybrid=margin, hybrid_better=margin > 0)
            comparisons.append(comp)
    assert len(counts) == 1

g3 = all(
    c["quad_pass"] and (c["start"] == 0 or c.get("hybrid_better", True))
    for c in comparisons
)
audit = single("audit")
tol = audit["tolerance"]
assert tol == 1e-8 and {r["n"] for r in audit["exact_cpu"]} == {2, 8}
algebra = all(
    r["linear_alt_rank"] == 0
    and r["lift_alt_rank"] == 1
    and r["linear_rank"] == 2 * r["n"] - 1
    and r["target_alternating_sum"] == 4
    for r in audit["exact_cpu"]
)
rejected = sum(x > tol for x in audit["faults"].values())
errors = sum(x != 0 for x in prefix)
scan = [e["scan_error"] for e in xor if e["scan_error"] is not None]
g4 = (
    algebra
    and rejected == len(audit["faults"]) >= 6
    and len(prefix) >= 200
    and errors == 0
    and len(scan) == 4
    and max(scan + [audit["reference_max_abs"]]) <= tol
)
audit.update(
    prefix_checks=len(prefix),
    prefix_errors=errors,
    prefix_max_abs=max(prefix),
    rejected=rejected,
    max_scan_error=max(scan),
    normalized_alt_proof="See MATH.md. Equal norms before lift and independent constituent vectors imply nonzero alternating sum survives final normalization.",
)


def mean(xs):
    return statistics.fmean(xs)


def smooth(values):
    assert all(x >= 0 and math.isfinite(x) for x in values)
    return math.exp(mean(math.log(x + eps) for x in values)) - eps


def scale(values, floor, ceiling):
    return max(0.0, min(1.0, (smooth(values) - floor) / (ceiling - floor)))


def byte_score(a, ls):
    vals = [
        8 - metric(L, s, a, start, stop)
        for L in ls
        for s in seeds
        for start, stop in ((0, 512), (512, L))
    ]
    return scale(vals, 0, 8)


scores = {}
for a in arms:
    raw = scale([accurate(e, a) for e in xor], 1 / 256, 1)
    b = byte_score(a, lengths)
    hard = a == "quad" and not (decoy_ok and g2)
    joint = scale([raw, b], 0, 1)
    scores[a] = dict(
        xor_raw=raw,
        xor=0.0 if hard else raw,
        lm=b,
        lm4096=byte_score(a, [4096]),
        joint_raw=joint,
        joint=0.0 if hard else joint,
        hard_zero=hard,
    )
scores["hybrid"] = dict(lm4096=byte_score("hybrid", [4096]))
gates = dict(G1=g1, G2=g2, G3=g3, G4=g4)


def status(flag):
    return "PASS" if flag else "FAIL"


verdict = dict(
    verdict=status(all(gates.values())),
    passed=sum(gates.values()),
    gates={k: status(v) for k, v in gates.items()},
    seeds=seeds,
    WEIGHTS=0,
    cloud=meta,
    environment=start,
    completion=done,
    corpus=corpus,
    evidence_sha256=digest("events.jsonl"),
    protocol_sha256=digest("PROTOCOL.md"),
    G1=dict(
        decoy_pass=decoy_ok,
        hard_zero=not decoy_ok,
        criteria="Every live cell. Window <.05, Delta and Lin <.15, Quad >=.90, Quad shuffle <.05.",
        cells=xor,
    ),
    G2=dict(allowed_drop_pp=1, **gauge),
    G3=dict(
        comparisons=comparisons,
        historical_2048=2.7470,
        strike1b_replication=replication,
        mean_quad_2048=mean(vector(2048, "quad")),
        mean_lin_2048=mean(vector(2048, "lin")),
        runs=runs,
    ),
    G4=audit,
    smoothed=dict(
        epsilon=eps, xor_anchors=[1 / 256, 1], saved_bits_anchors=[0, 8], scores=scores
    ),
)
put("STAGE1_VERDICT.json", json.dumps(verdict, indent=2, allow_nan=False))


def triple(v, precision=4, signed=False):
    sign = "+" if signed else ""
    return " / ".join(f"{x:{sign}.{precision}f}" for x in v)


def win_count(name):
    return sum(c[name] for c in comparisons if c["L"] == 4096 and c["start"] == 512)


def pct(d, n, a):
    subset = [cells[d, n, s] for s in seeds]
    if a in arms:
        xs = [accurate(e, a) for e in subset]
    elif a == "fixed":
        xs = [accurate(e, "quad", "fixed") for e in subset]
    else:
        xs = [e["decoys"][a]["live"]["accuracy"] for e in subset]
    return f"{100 * mean(xs):.2f}"


def lmline(L, lo):
    return (
        "| "
        + f"{L} · [{lo},{L}) | "
        + " | ".join(triple(vector(L, a, lo)) for a in kinds(L))
        + (" | —" if L == 2048 else "")
        + " |"
    )


def diff(L, a, b, lo):
    return [metric(L, s, a, lo) - metric(L, s, b, lo) for s in seeds]


q = scores["quad"]


def passed(key):
    return sum(e["conditions"][key] for e in xor)


def fixed_pct(a, n):
    return 100 * mean(accurate(cells[64, n, s], a, "fixed") for s in seeds)


def ranks():
    return " and ".join(
        f"{r['linear_rank']}→{r['lift_rank']}" for r in audit["exact_cpu"]
    )


def parameters(a):
    (count,) = {e["parameters"] for e in runs if e["kind"] == a}
    return count


assert parameters("lin") == parameters("window") == parameters("delta")

lines = [
    f"# Quad-Ridge XOR · {verdict['verdict']} · {sum(gates.values())}/4 gates passed",
    f"One HF NVIDIA L4 · {meta['queue_seconds']:.1f} s queued · {meta['runtime_seconds']:.1f} s running · estimated ${meta['estimated_USD']:.4f} at $0.80/h · WEIGHTS=0.",
    "## G1 " + status(g1) + " · Additive XOR binding",
    "Mean top-1 accuracy (%) across seeds 17 / 29 / 43, 256 tables per seed per row. Each seed must pass separately.",
    "| Input d · grid | Window | Delta | Lin | Quad | Quad shuffled | Quad deranged | Quad cross-episode | Quad fixed state |",
    "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    *[
        f"| {d} · {n}×{n} | "
        + " | ".join(
            pct(d, n, a)
            for a in (*arms, "shuffle", "deranged", "cross_episode", "fixed")
        )
        + " |"
        for d in (32, 64)
        for n in (2, 8)
    ],
    "Live queries span 2049–4095 with RoPE and decay. The fixed control reads immediately after all writes at one phase.",
    "The synthetic test uses the four memory rules directly, with no trained decoder. The LM trains the matched networks.",
    f"At d=64 and fixed state, Lin scored {fixed_pct('lin', 2):.2f}% / {fixed_pct('lin', 8):.2f}% on 2×2 / 8×8. The linear obstruction concerns exact fits.",
    f"Across 12 live cells, Window <5% in {passed('window')}, Delta <15% in {passed('delta')}, Lin <15% in {passed('lin')}, Quad ≥90% in {passed('quad')} and shuffled Quad <5% in {passed('shuffle')}.",
    "Uniform shuffling preserves 1/n labels on average. "
    + ("The failed shuffle hard-zeroed G1." if not decoy_ok else "The shuffle passed."),
    f"## G2 {status(g2)} · Synthetic gauge tests",
    f"3× gain, independent 2–3× vector gains and matched reflections gave at most {gauge['max_drop_pp']:.3f} pp loss live and {gauge['max_fixed_drop_pp']:.3f} pp fixed (limit 1 pp).",
    f"{gauge['disagreements']:,}/{gauge['queries']:,} live predictions changed. Largest absolute live score shift was {gauge['max_score_change']:.2e}.",
    f"## G3 {status(g3)} · CPython held-out BPB · lower wins",
    "376,707 bytes, matching both Strike 1b hashes. Each cell lists seeds 17 / 29 / 43 in order.",
    "| L · target positions | Window-512 | DeltaNet | Lin-Ridge-Gamma | Quad-Ridge-Gamma | Window + Quad |",
    "|---|---|---|---|---|---|",
    *[lmline(L, lo) for L in lengths for lo in (0, 512)],
    f"At 2048, Quad averaged {mean(vector(2048, 'quad')):.5f} BPB and Lin {mean(vector(2048, 'lin')):.5f} (historical 2.7470).",
    f"Quad matched or beat Lin on {sum(c['lin_minus_quad'] >= 0 for c in comparisons)}/12 paired slices and beat Delta on {sum(c['delta_minus_quad'] > 0 for c in comparisons)}/12.",
    f"Both hybrid branches used RoPE. Window − hybrid after 512 at 4096 was {triple(diff(4096, 'window', 'hybrid', 512), 5, True)} BPB (mean {mean(diff(4096, 'window', 'hybrid', 512)):+.5f}, {win_count('hybrid_better')}/3 wins).",
    f"Parameters total {parameters('lin'):,} per baseline, {parameters('quad'):,} for Quad and {parameters('hybrid'):,} for hybrid. Quad lifts 32→64 and widens the FFN.",
    f"## G4 {status(g4)} · Verification and scoring",
    f"Alternating rank 0→1 on both grids. Modular table ranks {ranks()}. See [proof and limitations](MATH.md).",
    f"{len(prefix)} exact prefix checks, {errors} errors. Rejected {rejected}/{len(audit['faults'])} faults. Maximum serial error {audit['reference_max_abs']:.2e}.",
    f"Smoothed scores (ε=0.05), with XOR anchored at 1/256→1 and LM at 8→0 BPB. Quad XOR {q['xor_raw']:.5f}→{q['xor']:.5f}, LM {q['lm']:.5f}, joint {q['joint_raw']:.5f}→{q['joint']:.5f} after hard zero.",
    "See [verdict and seed-level measurements](STAGE1_VERDICT.json) and [protocol](PROTOCOL.md). Verify with `sha256sum -c SHA256SUMS`.",
]
# Delimit both Markdown tables so the following paragraph cannot become a row.
lines = [
    row
    for i, line in enumerate(lines)
    for row in (
        ["", line]
        if i and lines[i - 1].startswith("|") != line.startswith("|")
        else [line]
    )
]
assert len(lines) <= 40
put("SUMMARY_QUAD_RIDGE_XOR.md", "\n".join(lines))
files = sorted(
    f.name for f in Path(".").iterdir() if f.is_file() and f.name != "SHA256SUMS"
)
assert all(f.endswith((".py", ".json", ".jsonl", ".md")) for f in files)
put("SHA256SUMS", "\n".join(f"{digest(name)}  {name}" for name in files))
