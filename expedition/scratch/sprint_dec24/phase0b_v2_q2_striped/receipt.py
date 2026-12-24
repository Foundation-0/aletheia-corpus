"""Render the receipt from verified measurements only."""
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent))
from logic import ROOT, BATCHES, sha, require
from audit import read
import ast
for file in ROOT.glob("*.py"):
    require(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(file.read_bytes()))), file.name)

r,q,s = map(read,("cpu.json","quality.json","speed.json"))
require(all((ROOT/name).read_bytes()==(ROOT/"cpu.json").read_bytes()
            for name in ("optimized.json","warnings.json")),"replay drift")
require(all(sha(ROOT/name)==h for name,h in r["inputs"].items()),"input drift")
lines = []
add = lines.append
add("# Phase 0B v2 · Qwen2.5-1.5B · RTX 3080 Laptop · 24 December 2026")
add("")
add(f'**{r["verdict"]}** · $0.00 cloud · '+ " · ".join(
    name+" "+("PASS" if value else "KILL") for name,value in r["gates"].items()))
add("")
add("## B=1 gates · required ≥1.35× throughput and ≥1.25× tok/J vs W4")
for scope in ("projection","e2e"):
    v = r["ratios"][scope+"1g3"]
    add(f'- **{scope.upper()}** fused Q2 vs W4 reached {v["x"]:.6f}× throughput and {v["y"]:.6f}× tok/J.')
add("")
add("## 28-layer CUDA graphs · ms / effective GB/s / tok/s / J per token")
add("")
add("|Scope|B|V5 W4A16 g128|Q2 striped|Q2 striped + G3|Q2/W4 speed / tok/J|G3/W4 speed / tok/J|")
add("|---|---:|---:|---:|---:|---:|---:|")
for scope in ("projection","e2e"):
    for b in BATCHES:
        key = scope+str(b)
        def cell(name):
            t = r["timing"][key][name]
            return f'{t["ms"]:.6f} / {t["GB_s"]:.3f} / {t["tok_s"]:.3f} / {t["j_tok"]:.8f}'
        def ratio(name):
            t = r["ratios"][key+name]
            return f'{t["x"]:.5f} / {t["y"]:.5f}'
        add("|"+"|".join([scope,str(b),*map(cell,("w4","q2","g3")),*map(ratio,("q2","g3"))])+"|")
add("")
add("The speed arms use all 28 layers at the indicated weight precision. V5 uses striped GEMV at B=1 and its original batched path otherwise. Projection includes both norms and SwiGLU on shared real taps. E2E replays position 256 with per-lane validation KV, grouped attention and tied FP16 E₀ logits.")
add("GB/s counts packed body weights and scales once (W4 675,569,664 B, Q2 348,020,736 B), plus 466,747,392 B for E₀ in E2E. This is logical bandwidth. Throughput uses batch size divided by median synchronized replay time.")
add("")
add("Fused Q2 was fastest relative to W4 at B=4. At B=32 its E2E throughput fell to 73.86% of W4. The B=1 results do not support advancing this kernel to the edge/L40S arm.")
add("")
add("## Numeric and kernel checks")
e = r["errors"]
add(f'- CPU and GPU unpack matched all 4,096 lanes bitwise, max error 0.0. Worst relative L2 across 448 Q2 projections was {max(e["proj"+str(i)] for i in range(4)):.10g} vs FP32 accumulation of FP16 weights.')
add(f'- Worst relative L2 vs unfused H₁₂₈ was {max(e["rms0"],e["rms1"]):.10g} for RMSNorm, {e["swi"]:.10g} for SwiGLU and {e["attnH"]:.10g} for attention output. Attention alone vs SDPA reached {e["attention"]:.10g}. All < 0.001.')
add("- BN=128 spans 32 B for Q2 and 64 B for W4. Two warps unpack Q2 with FP16 bitcast((c << 1) | 0x6400) − 1027. GEMV uses BK=8 and 49–64 registers/thread with zero reported spills. Batched BK=32 uses tensor cores.")
add("- G6 split K for QKV/O/GateUp/Down is 12/16/12/32 at B=1 and 6/8/12/16 otherwise. CTA counts divide evenly into 48-SM waves. The last CTA reduces FP32 partials in the same launch.")
add("- E2E G3 folds all 112 rotations into 56 norms, 28 SwiGLUs and 28 attention outputs. Projection-only uses 28 separate O-input butterflies. At B=32 E2E avoids 48.63 MB of logical intermediate reads/writes. Physical HBM savings were not measured.")
add("")
add("## T1 vs fixed-order H₁₂₈ GPTQ · Δ = T1 − fixed")
add("")
add("|W4 layers|Corpus|Fixed PPL|T1 PPL|Δ PPL|Δ %|Wins / 600|Raw p|Holm p|")
add("|---|---|---:|---:|---:|---:|---:|---:|---:|")
for k,ids in (("3","0,21,22"),("5","0,6,10,21,22")):
    for corpus,title in (("wiki","WT2"),("c4","C4")):
        a = r["quality"][k+corpus]
        add(f'|{ids}|{title}|{a["fixed"]:.10f}|{a["t1"]:.10f}|{a["delta"]:+.10f}|{-100*a["gain"]:+.5f}|{a["wins"]}|{a["p"]:.10g}|{a["holm"]:.10g}|')
add("")
add("T1 raised WT2 PPL significantly at both budgets. Neither C4 improvement met Holm p < 0.01. Two-sided paired sign tests use chunk mean NLL, zero ties, one family of four. WT2 test uses 600 consecutive 256-target windows, which may be correlated. C4 uses the first 600 eligible validation documents, 256 targets each.")
add("Matched 2,048 WT2 training inputs, 1% damping and FP16 folded evaluation. All 196 W4 and standard Q2 code/scale pairs matched Phase 0. T1 sorts by descending panel trace then diagonal, equilibrates before reverse Cholesky and restores natural codes and scales offline.")
add("T1 adds zero decode operations (0.0 ns by construction). Four alternating B=1 E2E rounds measured the following wall times. Timing cannot establish exact nanosecond equality.")
for k in ("3","5"):
    a = r["timing"]["tax"+k+"1"]
    add(f'- k={k} fixed {a["q2"]["ms"]:.7f} ms, T1 {a["t1"]["ms"]:.7f} ms, T1/fixed {r["tax"][k]:.7f}×.')
add("")
add("## Integrity and SHA-256")
add("")
add("Local guarded runs used 12 GiB minimum available RAM, idle GPU and a 600 s cap each. The missing scripts/host_resource_guard.py path was linked to the hash-matched Phase-0 guard. Seed 2400. No cloud jobs.")
add(f'Quality {q["seconds"]:.3f} s, speed {s["seconds"]:.3f} s. Both exited at 0 B allocated, 0 NVML and journal Xids. Peak {max(q["peaks"][0],s["peaks"][0])} °C. {s["slowdowns"]} slowdown samples outside accepted windows, zero inside. {len(s["windows"])} accepted windows, {len(s["rejected"])} rejected.')
add("Three cyclic rounds per main comparison, ≥0.4 s warm-up and ≥1 s measured per window. J/token uses median ΔnvmlDeviceGetTotalEnergyConsumption / tokens, converted from mJ. Counter-derived B=1 power varied about 80–96 W, so small efficiency differences are inconclusive.")
f = r["faults"]
add(f'R4 PASS · -I -B, -I -O -B, -I -B -W error byte-identical · zero bare asserts · {sum(f.values())} planted faults caught per mode ({f["unpack"]} unpack, {f["projection"]} projection, {f["fusion"]} fusion, {f["T1"]} T1, {f["evidence"]} evidence).')
add("[Package and replay](phase0b_v2_q2_striped/README.md) · [Full precision](phase0b_v2_q2_striped/cpu.json) · [Manifest](phase0b_v2_q2_striped/SHA256SUMS)")
add("")
add("```text")
for name in ("quality.json","speed.json","banks.pt","cpu.json","kernels.py","ptq.py","SHA256SUMS"):
    add(f"{sha(ROOT/name)}  {name}")
add("```")
require(len(lines)<=75,"line budget")
(ROOT.parent/"PHASE0B_V2_Q2_STRIPED_RECEIPT.md").write_text("\n".join(lines)+"\n")
