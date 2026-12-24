"""Offline receipt builder. Validate denominators, mode coverage and release records."""

import ast, hashlib, json
from pathlib import Path


def load(name):
    return json.loads(Path(name + ".json").read_text())


def check(ok):
    if not ok:
        raise ValueError("inconsistent evidence")


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def triple(vals):
    vals = list(vals)
    check(len(vals) == 3)
    return "/".join(map(str, vals))


def grade(ok):
    return "PASS" if ok else "FAIL"


names = ["scan", "hard", "depth", "chart", "precision", "full"]
runs = {key: load(key) for key in names}
results = {key: r["results"] for key, r in runs.items()}
rel = {k: load(k + ".release") for k in names}
for k, r in runs.items():
    check(r["weights"] == 0 and rel[k]["released_MiB"] < 50 and len(r["samples_ns_mW_bytes"]) > 1)
    for src, digest in r["results"].get("prior_sha256", {}).items():
        check(sha("../strike3_orthogonal_primitives/" + src) == digest)
proof = load("proof")
check(proof["proof"]["SO4_image_bound"] == 2 and len(proof["faults"]) == 5)
tree = ast.parse(Path("verify_chirality_obstruction.py").read_text())
check(
    not any(
        isinstance(n, ast.Assert)
        or isinstance(n, ast.Constant)
        and isinstance(n.value, float)
        or isinstance(n, ast.Name)
        and n.id == "float"
        for n in ast.walk(tree)
    )
)
lines = [
    "# Strike 3b | Exact obstruction PASS · Cold learning FAIL · Strict signed-path gains FAIL",
    "Every S₅→SO(4) homomorphism kills A₅, including in fixed block products. Both faithful 4D irreps reverse orientation on odd tokens. SO(4) image size ≤2.",
    "PASS A₅→SO(4) 60/60, S₅→O(4) 120/120 (60 each sign), both SO(5) constructions 120/120. Exact mode parity PASS and 5/5 faults caught.",
    "Seeds 17/29/43. Each entry gives correct of 2,048 at L16 → L64 after 1,600 steps. PASS requires >95% for every seed at both lengths. ★ means 2048/2048/2048 → 2048/2048/2048.",
    "One head, 64 words/update, 26 parameters/class. SO(5) reads its 4×4 block except exploratory “full” rows with 35 parameters/class. S₅ SO(4) uses an invalid parity-stripped control.",
]
verdict = {}
for name, header, plan in [
    ("scan", "Primary | Cold prefix | Cold final | Curriculum | Oracle", "prereg"),
    ("full", "", "full_plan"),
    ("chart", "Exploratory squared Cayley | Cold σ=.12 | Cold σ=.50 | Oracle + noise | Oracle", "followup"),
]:
    if header:
        lines.append("")
    res = results[name]
    check(res["prereg_sha256"] == sha(plan + ".json"))
    if header:
        lines.extend(["| " + header + " |", "|---|---|---|---|---|"])
    verdict[name] = {}
    for row in res["cells"]:
        label = (
            ("A₅" if row["v"] == 60 else "S₅") + " " + row["arm"].replace("4", "(4)").replace("5", "(5)")
        )
        if name == "full":
            label += " full"
        verdict[name][label] = {}
        check([h["step"] for h in row["history"]] == [0, 400, 1600])
        valid = label != "S₅ SO(4)"
        for h in row["history"]:
            check(max(h["orth_max"], h["det_abs_err"]) < 1e-4)
        if valid:
            check(all(row["history"][1][L][3] == [2048] * 3 for L in ("16", "64")))
            check(all(row["history"][0]["oracle_template_" + L] == [2048] * 3 for L in ("16", "64")))
        entries = []
        for j, variant in enumerate(row["variants"]):
            a, b = [row["history"][-1][L][j] for L in ("16", "64")]
            check(min(a + b) >= 0 and max(a + b) <= 2048)
            passed = min(a + b) * 100 > 95 * 2048
            verdict[name][label][variant] = grade(passed)
            entries.append(
                grade(passed) + " " + ("★" if min(a + b) == 2048 else triple(a) + " → " + triple(b))
            )
        lines.append("| " + " | ".join([label] + entries) + " |")
    check(len(verdict[name]) == (2 if name == "full" else 6))
depth = results["depth"]["rows"]
primary = results["scan"]["cells"]
check([row["arm"] for row in primary[3:]] == ["SO4", "O4", "SO5"])
check(all(min(row["trace"][0]["code_grad_norm"][0]) > 0 for row in primary))
parity = triple(primary[4]["history"][-1]["parity_errors"][0])
law = primary[5]["history"][-1]["law_rms"]
cold, oracle = [triple(f"{x:.3f}" for x in law[j]) for j in (0, 3)]
verdict["depth"] = {
    step: grade(min(r[L] for r in depth if r["step"] == step for L in ("32", "128")) > 2048 * 0.95)
    for step in (400, 1600)
}


def depth_counts(step):
    rows = [r for r in depth if r["step"] == step]
    check([r["seed"] for r in rows] == [17, 29, 43])
    return " → ".join(triple(r[L] for r in rows) for L in ("32", "128"))


lines.extend(
    [
        "",
        f"Four-layer SO(4) S₅ replay FAIL. L32 → L128 per 2,048 at 400 steps was {depth_counts(400)}, after a 1,200-step restart {depth_counts(1600)}.",
        f"Cold S₅ O(4) got {parity} token signs wrong. S₅ SO(5) group-law RMS was {cold} cold vs {oracle} oracle. Initial code gradients were nonzero.",
        "Valid oracle starts passed by step 400. Only seed 43 solved cold A₅ SO(4) with squared Cayley. Optimization also limits learning. The theorem alone cannot explain the original collapse.",
        "",
        "## Equilibrium · 512 formulas per seed · K = 8, 16, 32, 64",
    ]
)


def eqrows(mode, kind, n):
    rows = [r for r in results[mode]["rows"] if r["kind"] == kind and r["n"] == n]
    check([r["seed"] for r in rows] == [17, 29, 43] and all(r["batch"] == 512 for r in rows))
    return [r["results"] for r in rows]


def eqcounts(mode, kind, n, alpha):
    rows = eqrows(mode, kind, n)
    if alpha == "direct":
        return triple(r["direct"]["correct"] for r in rows)
    return " → ".join(triple(s["correct"] for s in ss) for ss in zip(*(r[alpha]["steps"] for r in rows)))


for mode in ["hard", "precision"]:
    verdict[mode] = {}
    for kind in ("path", "cycle", "general"):
        for n in (64, 128):
            for a in ("0.01", "0.05", "1.0"):
                rs = eqrows(mode, kind, n)
                for r in rs:
                    counts = [s["correct"] for s in r[a]["steps"]]
                    check(r[a]["strict"] == all(x < y for x, y in zip(counts, counts[1:])))
                verdict[mode][f"{kind}_{n}_{a}"] = grade(all(r[a]["strict"] for r in rs))


def gen(mode, a):
    return " and ".join("N" + str(n) + " " + eqcounts(mode, "general", n, a) for n in (64, 128))


for name in ("hard", "precision"):
    check(all(v == "FAIL" for k, v in verdict[name].items() if not k.startswith("general")))
check(
    verdict["precision"]["general_64_0.05"] == "PASS" and verdict["precision"]["general_128_0.05"] == "FAIL"
)
check(all(verdict["hard"][f"general_{n}_0.05"] == "PASS" for n in (64, 128)))
check(
    all(
        s["correct"] == 512
        for r in results["hard"]["rows"]
        if r["kind"] != "general"
        for s in r["results"]["1.0"]["steps"]
    )
)
prof = results["hard"]["profiler"]
check(prof["cuda_events"] > 0 and not prof["ncu"] and not prof["nsys"])
double_min = min(
    s["correct"]
    for row in results["precision"]["rows"]
    if row["kind"] != "general"
    for a in ("0.01", "0.05", "1.0")
    for s in row["results"][a]["steps"]
)
lines.extend(
    [
        "FP32 signed paths and cycles N64/128 at α=1 solved every case at every K. No signed setting passed all three strict increases.",
        "Path N64 at α=.05 scored "
        + eqcounts("hard", "path", 64, "0.05")
        + ". Many early logits rounded to zero. FP64 signed minimum across all K, α, N and seeds was "
        + str(double_min)
        + "/512.",
        "Planted cyclic 2-CNF, 3N clauses, separate ridge relaxation. Strict PASS at α=.05 for "
        + gen("hard", "0.05")
        + ".",
        "Path-trained Eq transfer at α=.05 passed N64 and failed N128. "
        + gen("precision", "0.05")
        + ". Direct ridge solved "
        + gen("hard", "direct")
        + ". Direct Eq solved "
        + gen("precision", "direct")
        + ".",
        "PyTorch profiler recorded CUDA events. ncu and nsys absent. Driver counters admin-only. No DRAM claim.",
        "## Local RTX 3080 Laptop · K-06 · WEIGHTS=0",
    ]
)
guard_ns = sum(r["guard_to_release_ns"] for r in rel.values())
span = max(r["start_ns"] + r["guard_to_release_ns"] for r in rel.values()) - min(
    r["start_ns"] for r in rel.values()
)
lines.extend(
    [
        "Guarded seconds in scan / hard / depth / chart / precision / full order were "
        + ", ".join(f"{rel[k]['guard_to_release_ns'] / 1e9:.3f}" for k in names)
        + ".",
        "NVML energy J "
        + ", ".join(str(r["nvml_counter_J"]) for r in runs.values())
        + " and mean W "
        + ", ".join(f"{r['mean_W']:.2f}" for r in runs.values())
        + ".",
        f"Sampled peak {max(r['peak_used_bytes'] for r in runs.values()) / 2**20:.2f} MiB. Last release {rel['full']['released_MiB']} MiB. Guarded total {guard_ns / 1e9:.3f} s. See METHODS.md and raw JSON for all steps.",
    ]
)
print("Receipt lines", len(lines))
check(len(lines) <= 40)
Path("SUMMARY_STRIKE3B_CHIRALITY.md").write_text("\n".join(lines) + "\n")
Path("verdict.json").write_text(
    json.dumps(
        dict(
            verdict=verdict,
            guard_total_ns=guard_ns,
            total_counter_J=sum(r["nvml_counter_J"] for r in runs.values()),
            peak_used_bytes=max(r["peak_used_bytes"] for r in runs.values()),
            peak_alloc_bytes=max(r["peak_alloc_bytes"] for r in runs.values()),
            first_guard_to_last_release_ns=span,
            r4_modes=["-I -B", "-I -O -B", "-I -B -W error", "-I -OO -B", "-B", "-B -O"],
            proof_sha256=sha("proof.json"),
        ),
        indent=2,
    )
    + "\n"
)
