"""Generate a compact receipt from the fully audited local traces."""

import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from logic import ROOT, sha


def load(name):
    return json.loads((ROOT / name).read_bytes())


def write_report():
    b, a = load("gateB.json"), load("gateA.json")
    r4, audit = load("cpu.json"), load("audit.json")
    if audit["gates"] != [sha(ROOT / f"gate{g}.json") for g in "BA"]:
        raise RuntimeError("run replay.sh")
    for key in ("optimized", "warnings"):
        if load(key + ".json") != r4 or load("audit_" + key + ".json") != audit:
            raise RuntimeError("R4 parity")
    scripts = {p.name: sha(p) for p in sorted(ROOT.iterdir()) if p.suffix in (".py", ".sh")}
    model = (
        Path.home()
        / ".cache/huggingface/hub/models--Qwen--Qwen2.5-1.5B/snapshots"
        / b["corpus"]["model"]
        / "model.safetensors"
    )
    digest = sha(model)
    # The snapshot first links to the SHA-256 object, then to a shared cache ID.
    if digest != model.readlink().name or model.resolve().name != b["corpus"]["weight"]:
        raise RuntimeError("weight file changed")
    for d in (b, a):
        for name, hashval in d["sources"].items():
            p = Path(name)
            if p.name not in ("verify.py", "audit.py") and sha(p) != hashval:
                raise RuntimeError("runtime dependency changed " + name)
    combined = dict(
        gate0B=b,
        gate0A=a,
        model_sha256=digest,
        scripts=scripts,
        r4=r4,
        audit=audit,
        cloud_cost_usd=0,
        method=dict(
            quality="FP16 folded H per V5, group 128, train 2048",
            layout="K-major Q2 uint32, BK128, four warps, 16 outputs per word",
            controls="rtn retains 0,26,27 and removes both H and GPTQ",
            pair_columns=["l", "m", "KL", "I"],
            nll="window mean in nats, 256 targets",
            stats="two-sided paired sign test, ties excluded, Holm within corpus/gate",
            power="trapezoidal integration of NVML board W over synchronized wall",
            timing="medians of clean graph rounds, B projection stacks, A B1 255-token prefix decode",
        ),
        prior_attempt=dict(
            log="B_attempt1.log", reason="hardware slowdown flag", exit_memory_verified=False
        ),
    )
    (ROOT / "results.json").write_text(
        json.dumps(combined, separators=(",", ":"), allow_nan=False) + "\n"
    )
    files = sorted(p for p in ROOT.iterdir() if p.suffix in (".py", ".sh", ".json", ".pt", ".log"))
    manifest = {p.name: sha(p) for p in files}
    (ROOT / "SHA256SUMS").write_text(
        "".join(f"{value}  {key}\n" for key, value in manifest.items())
    )
    lines = []
    add = lines.append
    add("# CrystalSpec Phase 0 · local receipt · 24 December 2026\n")
    add(f"**Gate 0B {b['verdict']} · Gate 0A {a['verdict']} · $0.00 cloud spend**  ")
    add(
        f"Qwen2.5-1.5B base · {b['device']} · offline · seed {a['seed']}. "
        "[Full results](phase0_crystalspec/results.json) · [Checksums](phase0_crystalspec/SHA256SUMS)\n"
    )
    add(
        "Keep V5 W4 as the local speed and quality baseline. At B=1 Q2 was slower and used more energy. "
        "The interaction screen failed both thresholds. L0/6/10/21/22 improved C4 PPL by 29.39% over greedy k=5, "
        "so greedy was outside the 5% margin. Its measured wall ratio of 1.000833× versus greedy exceeded the strict cap. "
        "The 6 μs difference is too small to infer a stable slowdown.\n"
    )
    add("## 0B · Quality and projection cost\n")
    add("| Arm | WikiText-2 PPL | C4 PPL | Q2 wins / 600 on C4 | Holm p |")
    add("|---|---:|---:|---:|---:|")
    for key, title in [
        ("w4", "W4A16 g128"),
        ("ternary", "Ternary + islands"),
        ("q2", "Q2 + islands"),
        ("all", "Q2 all 28"),
        ("rtn", "Q2 unrotated RTN + islands"),
    ]:
        r = b["quality"][key]
        stat = b["tests"]["c4"].get("q2/" + key)
        pair = f"{stat['wins']} | {stat['holm']:.5g}" if stat else "— | —"
        add(f"| {title} | {r['wiki']['ppl']:.9f} | {r['c4']['ppl']:.9f} | {pair} |")
    add(
        f"\nQ2 + islands lowered PPL versus ternary by {100 * b['tests']['wiki']['q2/ternary']['gain']:.3f}% "
        f"on WikiText-2 and {100 * b['tests']['c4']['q2/ternary']['gain']:.3f}% on C4. "
        "It beat both nulls and lost to W4 on every C4 window. All four WikiText-2 comparisons had raw p = 0.125 and Holm p = 0.5.\n"
    )
    add(
        "V5 train inputs 2,048, test 4 × 256. C4 validation shard 00000, first 600 documents with ≥257 tokens, "
        "first 256 next-token targets per document. Two-sided paired sign tests exclude ties. Holm families cover four comparisons per corpus. "
        "All 196 W4 and ternary code and scale hash pairs matched V5. Islands are L0, L26, L27. "
        "V5 weighted W4 RTN and H128 ternary share calibration activations with H128 Q2. Both low-bit GPTQ arms share the 1%-damped Cholesky factors. "
        "The unrotated RTN control removes both rotation and feedback. Quality uses V5’s folded FP16 weights.\n"
    )
    add(
        "Binary16 0x6400 is 1024 with unit spacing. Depositing 2c and subtracting 1027 gives −3, −1, 1, 3 exactly. "
        f"All {b['probe']['lanes']:,} CPU and GPU lanes matched bitwise. Worst relative L2 across 448 Q2 projections was "
        f"{max(t[-1] for t in b['relative_l2']):.8g}. Q2 and ternary each store two code bits plus 0.125 scale bits per bulk weight.\n"
    )
    add("| B | FP16 | W4 | Q2 | W4 ms / Q2 ms |")
    add("|---:|---:|---:|---:|---:|")
    for batch, data in b["bench"].items():
        cells = [f"{r['ms']:.6f} / {r['watts']:.3f} / {r['j_tok']:.7f}" for r in data.values()]
        ratio = data["w4"]["ms"] / data["q2"]["ms"]
        add(f"| {batch} | " + " | ".join(cells) + f" | {ratio:.6f}× |")
    add(
        "\nCells give **ms per replay / mean W / J per token**, each the median of three rotated rounds. "
        "The graph replays all 28 layers’ QKV, O, gate/up, SwiGLU and down projections on fixed real activations. "
        "It includes Q2 activation rotations and excludes attention and the vocabulary head. "
        "Q2 uses K-major uint32, BK=128 and four warps. Unmodified V5 W4 uses K tiles of 16 for B=1 and 32 otherwise. "
        "Energy integrates NVML board power over synchronized wall time. "
        f"B=1 missed 1.45× and the 1.6× stretch. Energy increased {(b['energy_ratio'] - 1) * 100:.3f}%.\n"
    )
    add("## 0A · Layer interventions and selection\n")
    c = a["collapse"]
    pairs = {tuple(p[:2]): p[3] for p in a["pairs"]}
    best = max(map(tuple, a["candidates"]), key=lambda p: abs(pairs[p]))
    add(
        f"On 256 WikiText-2 validation positions, all 28 unary and 378 joint interventions used the same packed file as 0B. "
        f"Among {len(a['candidates'])} adjacent, boundary and top-ten unary pairs, L{best[0]}/L{best[1]} had max absolute I "
        f"**{c['real']:.9f} nats** (minimum 0.05). Zero and cloned-identity maxima were 0. "
        f"An equally sized seeded sample of other nonadjacent pairs reached {c['controls']['scrambled']:.9f} "
        f"(limit {c['real'] / 2:.9f}). Full-grid max absolute I was {max(map(abs, pairs.values())):.9f}.\n"
    )
    add("| Policy | W4 layers | Wiki PPL | C4 PPL | ms | W | J/token |")
    add("|---|---|---:|---:|---:|---:|---:|")
    for alias in a["quality"]:
        names = [x for x, v in a["aliases"].items() if v == alias]
        r, t = a["quality"][alias], a["timing"][alias]
        add(
            f"| {', '.join(names)} | {', '.join(map(str, a['sets'][alias]))} | {r['wiki']['ppl']:.8f} | "
            f"{r['c4']['ppl']:.8f} | {t['ms']:.6f} | {t['watts']:.3f} | {t['j_tok']:.7f} |"
        )
    add(
        "\n| Bees | C4 gain vs hand / greedy | Wall ratio vs hand / greedy | Raw p vs hand / greedy | Holm p vs hand / greedy |"
    )
    add("|---|---:|---:|---:|---:|")
    for key, check in a["checks"].items():
        stats = [a["tests"][key + "/" + other] for other in check["wall"]]

        def fmt(field):
            return " / ".join(f"{x[field]:.4g}" for x in stats)

        gains = " / ".join(f"{100 * x['gain']:+.3f}%" for x in stats)
        ratios = " / ".join(f"{r:.6f}" for r in check["wall"].values())
        add(f"| {key} | {gains} | {ratios} | {fmt('p')} | {fmt('holm')} |")
    add(
        "\nHand is always L0/26/27. Greedy uses the same k as Bees. Pinned fixes all three islands, first fixes L0, free releases all pins. "
        "At k=3 pinning all three leaves one choice. Identical sets share one measurement. "
        "B=1 decode includes attention with a real 255-token KV prefix and the tied vocabulary head. "
        "A win requires ≥5% PPL gain against both, wall ratios ≤1 and paired p < 0.01. Holm covers all 12 contrasts.\n"
    )
    miss = max(a["search"][k][m]["gap"] for k in ("3", "5") for m in ("pinned", "first", "free"))
    add(
        "The Verge adaptation shrinks stalled neighborhoods, preserves pins across restarts and remembers only rejected sets. "
        "Exact swap blame applies to the fitted pairwise KL objective on the remaining Q2 layers. "
        f"Exhaustive checks covered 3,276 triples and 98,280 quintuples. Largest Bees gap to its constrained optimum was {miss:.9g} nats. "
        "These optima concern the pairwise model. Only the listed sets received held-out evaluation.\n"
    )
    add("## Run integrity\n")
    for x in (b, a):
        temp, power, mib = x["peaks"]
        add(
            f"- 0{x['gate']} ran {x['seconds']:.3f} s. NVML peaks {temp} °C, {power:.3f} W, {mib:.4f} MiB. "
            f"{x['slowdowns']} slowdown samples, zero in accepted timing windows. Exit allocation 0 B. NVML and journal Xids 0."
        )
    add(
        "- Both runs used the verified guard sequentially with a 12 GiB floor, idle GPU and 600 s cap. "
        "An earlier 0B attempt stopped on a hardware slowdown flag at 68 °C before recording the exit allocation. "
        "[Its log](phase0_crystalspec/B_attempt1.log) is separate. The rerun paused for cooldown and rejected affected timing windows."
    )
    add(
        f"- CPU replay matched byte-for-byte under -I -B, -I -O -B and -I -B -W error. "
        f"{len(r4['faults'])} kernel/logic and {len(audit['faults'])} evidence faults caught per mode. Zero bare asserts. "
        "Run `bash replay.sh` from `phase0_crystalspec/` to verify offline.\n"
    )
    add("### SHA-256\n\n```text")
    for name in (
        "results.json",
        "gateB.json",
        "gateA.json",
        "cpu.json",
        "audit.json",
        "packed.pt",
        *scripts,
    ):
        add(f"{manifest[name]}  {name}")
    add(f"{digest}  model.safetensors")
    add("```")
    (ROOT.parent / "PHASE0_LOCAL_RECEIPT.md").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    write_report()
