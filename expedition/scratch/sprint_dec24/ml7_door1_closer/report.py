"""Render the terminal handoff directly from the merged receipt."""
import json
from pathlib import Path
from hashlib import sha256
from statistics import mean
root=Path(__file__).resolve().parent

def sha(name):
    return sha256((root/name).read_bytes()).hexdigest()

d=json.loads((root/"results_door1_ml7.json").read_text())
a=d["cycle1"]["arms"]
b=d["cycle2"]["arms"]|d["output_run"]["arms"]
w=d["supplement"]["arms"]
z=a|b
g=d["gemma"]
gain=d["relative_kl_reduction"]
kv=d["kv_q4_over_q8"]
idle=d["idle"]["used_MiB"]
runs=["cycle1","cycle2","output_run","gemma","supplement"]
peak=max(d[k]["peak_reserved"] for k in runs)/2**30
alloc=max(d[k]["peak_allocated"] for k in runs)/2**30
names=["BF16_REF","W4_RTN","ML7B_TRACE_W4W6","TRACE_0625","ML7A_INPUT_GAUGE","ML7AB_BRAID"]
c2=["C2_DIAG","C2_PULLBACK","C2_O","C2_DIAG_O"]
nulls=["NULL_RAND","NULL_MAG","NULL_FREQ_OR_SCRAMBLED"]

def table(keys):
    lines=["| Arm | NLL | KL | Top-1 | Exact | KL reduction vs W4 |",
           "|---|---:|---:|---:|---:|---:|"]
    for k in keys:
        v=z[k]
        acc=str(v["correct"])+"/6" if "correct" in v else "—"
        delta=f'{gain[k]:+.3%}' if k!="BF16_REF" and not k.startswith("KV_") else "—"
        lines.append(f'| `{k}` | {v["nll"]:.9f} | {v["kl"]:.9f} | {v["top1"]:.4%} | {acc} | {delta} |')
    return "\n".join(lines)

def comparisons(keys):
    lines=["| Candidate | Null | ΔKL | Wins | Holm p | ΔNLL | Wins | Holm p |","|---|---|---:|---:|---:|---:|---:|---:|"]
    for k in keys:
        for null in nulls:
            text=f"| {k} | {null} |"
            for metric in ("kl","nll"):
                r=d["tests"][k][metric][null]
                text+=f' {r["delta"]:+.8f} | {r["wins"]}/{len(r["margins"])} | {r["holm"]:.6f} |'
            lines.append(text)
    return "\n".join(lines)

def generations():
    lines=["| Arm | Direct answers in task order | Direct exact | Worked exact | Worked EOS |",
           "|---|---|---:|---:|---:|"]
    for k in names+["KV_Q8","KV_Q4"]+c2:
        row=z[k]
        opt=f'{w[k]["correct"]}/6 | {sum(w[k]["eos"])}/6' if k in w else "— | —"
        lines.append(f'| {k} | {", ".join(row["answers"])} | {row["correct"]}/6 | {opt} |')
    return "\n".join(lines)

report=f"""# Door 1 · ML-7A × ML-7B on Dory 2.0-4B

**CLOSED_ARTIFACT** covers the runnable offline benchmark. **KG-D1B failed.** No Cycle 1 operator improved KL over uniform W4. The equal-budget Cycle 2 output-row allocation brought KL down by {gain["C2_O"]:.3%} and NLL down by {a["W4_RTN"]["nll"]-b["C2_O"]["nll"]:.6f} nats. It narrowly missed 20%. Adding activation-weighted clipping reached {gain["C2_DIAG_O"]:.3%} KL reduction while raising NLL by {b["C2_DIAG_O"]["nll"]-a["W4_RTN"]["nll"]:.6f}. These results support neither deployment nor a general impossibility claim.

## Cycle 1 · held-out tokens

The frozen split contains eight calibration prompts (575 tokens, range 67–80), six direct-answer tasks and six independent NLL blocks. The latter give 1,168 scored next tokens. Every block starts with BOS and resets state. The tasks and blocks share a padded batch with separate attention, convolution and GDP states. Only calibration enters the row rankings or diagonal statistics. Token IDs, answer keys and split are bound by SHA-256 `{d["cycle1"]["data_sha256"]}`. The source embeds the actual texts.

{table(names)}

Scores are token means in nats and full-vocabulary KL(BF16 ∥ arm). Top-1 compares the argmax with BF16 at each teacher-forced position. Dory uses four loops, 52 unique layers, 124 layer visits, three GDP updates per token and per-loop GQA caches. The installed Dory class implements an earlier architecture. This runner implements the Dory 2 equations using the local Apache-2.0 NVIDIA AutoModel layer, model and GDP references. It uses the exact BF16 checkpoint without quantization for the reference, FP32 reductions and GDP state, and BF16 projections. A separate seven-step recurrence check measured max state error {d["cycle1"]["gdp_check"]["state_max"]:.3g} and BF16 readout versus FP32 error {d["cycle1"]["gdp_check"]["readout_vs_fp32_max"]:.3g}. No independent full-model parity run was available.

### Operator and KG-D1A

* Symmetric group RTN uses 128 consecutive input weights per row, max absolute value divided by 7 or 31, nearest-even rounding and saturation. All GQA and GDP Q/K/V and output projections, GDP a/b/z gates, and MLP up/down matrices use W4 unless explicitly upgraded or restored. The embeddings, head, convolution, normalizers, loop conditioning with its adapters, seam and state update stay BF16. All low-bit arms simulate dequantized BF16 execution. Reported bpw is incremental code payload, excluding row indices, common group scales and runtime workspaces.
* For preactivation z, define a = ReLU(z)². The local pullback uses the squared norm of each down-projection column after applying the post-mixer gate. The score sums 4a² times this norm divided by the residual mean square plus 1e-5 over valid calibration tokens and visits. This is activation energy times squared local derivative sensitivity, with an isotropic downstream metric. It approximates the downstream loss. The top 1,536 of 12,288 rows in each of 23 up projections receive W6 (+0.25 bpw on those matrices). The half-budget test uses 768 rows (+0.125 bpw).
* For ML-7A, R is normalized H₁₀₂₄ ⊗ (I₃ − 2·11ᵀ/3) followed by layer-specific signed permutations within 64-channel blocks. The runner materializes R, rotates activations online and quantizes WRᵀ. The identity (WRᵀ)(Rx) = Wx holds before rounding. No residual gate is crossed. ML-7AB uses exactly the ML-7B row masks.
* **KG-D1A passed.** On each calibration MLP visit, four actual input vectors and every 64th weight row gave maximum FP64 output discrepancy {a["CAL"]["fp64"]:.4g} and peak absolute BF16 weight round-trip error {a["CAL"]["bf16_peak"]:.9f}. The mixed-precision diagonal label matrix commuted with the live ReLU derivative support with error {a["ML7B_TRACE_W4W6"]["gate_error"]:.3f}. The post-mixer residual gate sees the identity. This establishes a structural commutator only. Quantizing weights can still change the sign of a preactivation and the final output.

### Matched controls and KG-D1B

{table([k for k in a if k.startswith("NULL_")])}

Random routing and Gaussian-input routing each use seeds 319, 577, 1231, 2459 and 4903. The Gaussian score uses independent normal inputs, fourth powers of positive responses and down-column norms. Magnitude routing uses the deterministic L2 row ranking once. All controls use 1,536 upgrades per MLP. The table below uses null minus candidate, so positive differences favor the candidate. For seeded controls the margin is the mean across five seeds and wins count seeds. For magnitude the margin is token-weighted and wins count the six paired blocks.

{comparisons(["ML7B_TRACE_W4W6","ML7A_INPUT_GAUGE","ML7AB_BRAID"])}

One-sided exact sign tests drop ties. Holm adjusts the three controls separately per candidate and metric. The most favorable exact raw p with five non-tied seeds is 1/32 = 0.03125. For six independent blocks it is 1/64 = 0.015625. Neither can attain 0.01 under this test even before adjustment. Repeating deterministic masks would create pseudo-replicates. Selection of the best arm by observed KL is descriptive. The conclusion also follows from the point estimates alone. Every primary candidate lost to W4 and every matched control on pooled KL.

## Cycle 2 · projection restoration and inversion

**Obstruction.** Local activation-weighted row error does not order the live KL after the recurrent stack. In particular, KL(W4 with O restored) < KL(W4 with W_in restored).

{table([k for k in b if k.startswith("RESTORE_")])}

Each diagnostic restores one projection family to BF16 while holding the rest at W4. These leave-one-family-out effects include interactions and cannot be added. O groups GQA o_proj and GDP out_proj. QKV also spans both attention types. GDP_gate covers a, b and z. The largest improvement comes from O. The unchanged BF16 embedding, head and loop parameters contribute no direct quantization perturbation.

{table(c2)}

1. **C2_DIAG** minimizes Σᵢ Hᵢᵢ(wᵢ − qᵢ)² inside each weight group over 11 scale multipliers from 1.00 down to 0.70. H is proportional to the sum of squared calibration inputs at that projection, accumulated over recurrent visits. This changes the W4 scale without extra code bits. **C2_PULLBACK** also upgrades the original input rows using the same scale search at W6.
2. **C2_O** moves exactly 35,328 row upgrades of width 3,072 to the output projections. Global ranking uses estimated saved squared error Σᵢ Hᵢᵢ[(wᵢ − q4ᵢ)² − (wᵢ − q6ᵢ)²]. The 217,055,232 extra bits match ML-7B. **C2_DIAG_O** uses those same rows and applies the diagonal scale search throughout. The raw receipts preserve the layer counts and mask digests.
3. The restoration results informed this second step on the same held-out blocks. All Cycle 2 outcomes are exploratory. The original controls have the same incremental budget as the W6 arms, but do not isolate output-row selection or clipping. A fresh split and new matched controls would be needed to validate either intervention.

{comparisons(c2)}

## Greedy accuracy and KG-D1C

The exact answer key is **43, 40, 3, 6, 96, 47**. Direct generation uses the checkpoint’s thinking-disabled chat format with an empty system message, argmax decoding, a 16-token limit, and EOS 2 or 11. Only a complete, whitespace-trimmed integer matching the key counts. All primary direct generations ended at EOS. The literal reference-match condition holds at 0/6. That floor prevents a useful preservation claim. No direct answer loop was observed.

{generations()}

After observing the floor, a separate prompt requested one brief calculation and a final line containing only the integer. This supplemental test uses the same questions, 48 tokens, EOS and strict final-line equality. The EOS column counts completed generations, so truncated calculations count as misses. Its results do not replace the original scores. Raw continuations and token IDs are in the JSON. A dash indicates an unrun comparison.

## Issue #12 · KG-D1D

{table(["BF16_REF","KV_Q8","KV_Q4"])}

The BF16 arm is also KV_BF16. Only cached keys and values change in the other arms, using symmetric groups of 32 within each 128-wide head, including prefill. The experiment applies quantization on write and stores the reconstructed BF16 values. Across {a["KV_Q4"]["key_count"]:,} valid prefill key elements per arm in 15 GQA visits, pooled key reconstruction error variance was {a["KV_Q8"]["key_error_variance"]:.10f} at Q8 and {a["KV_Q4"]["key_error_variance"]:.10f} at Q4, a **{kv["key_error_variance"]:.2f}×** ratio. Each error is measured against its own live pre-quantization key.

The 289× heuristic uses (255/15)². These symmetric caps imply (127/7)² ≈ 329.16. The measured variance amplification did not propagate proportionally. Q4 KL was {kv["kl"]:.2f}× Q8, with a small absolute gap and identical direct answers. NLL decreased slightly. This short-context test cannot establish dramatic accuracy collapse or exact behavior of a packed q4_0 backend.

## Gemma 4 E2B · ML-7D

**NULL for the claimed benefit.** The cached official {g["shape"][0]} × {g["shape"][1]} projection had RMS {g["projection_rms"]:.9f}. On {g["1"]["tokens"]} scored positions from the same six blocks, its output after the model’s dimension scale had RMS {g["1"]["pre_rms"]:.9f}. The actual learned RMSNorm produced RMS {g["1"]["eps_rms"]:.9f} at ε = 1e−6 and {g["1"]["zero_rms"]:.9f} at ε = 0, ratio **{g["1"]["ratio"]:.8f}**. A 64× weight multiplier reduces the effective epsilon by 4,096 and brought the observed ratio to {g["64"]["ratio"]:.7f}. BF16 NLL moved from {g["1"]["nll"]:.9f} to {g["64"]["nll"]:.9f}, KL was {g["64"]["kl"]:.9f} and top-1 agreement was {g["64"]["top1"]:.4%}. The effect was measurable and slightly adverse.

The concept check took {g["seconds"]:.2f} seconds inside the guarded process. It used the installed Transformers Gemma 4 text implementation, the tied head with logit softcap, and official safetensors only. The loader verified and dropped exactly the 60 redundant K/V tensors for the 20 shared-KV layers before a strict state load. No remote model code or third-party adaptation was loaded.

## Cycle 3 · reproducibility

Run `bash reproduce.sh` from a copy of this directory on the specified local host. It enforces offline mode, the K-06 guard and the isolated GPU interpreter, and regenerates raw and merged receipts. `verify.py` checks the CPU core in all three requested modes. The Dory snapshot is `{d["cycle1"]["snapshot"]}` and the Gemma snapshot is `{g["snapshot"]}`. The GPU was {d["cycle1"]["device"]}, with PyTorch {d["cycle1"]["torch"]}. Streaming keeps the recurrent layers resident and transfers the outer layers on demand. Dory scores 96 positions per logit chunk and Gemma scores 48. The largest FP32 logit chunk is 48 MiB.

R4 passed 3/3 with zero bare asserts and empty stderr. The CPU tests cover FP64 identity, BF16 inverse, diagonal commutation, signed W4/W6 rounding, zero groups and Holm math. The GPU build separately emitted a C header macro redefinition warning while compiling Triton’s driver. Early development runs caught a CPU index placement error and redundant Gemma KV keys. Completed receipts below are from corrected runs.

| Run | Allocated peak GiB | Reserved peak GiB | Exit bytes |
|---|---:|---:|---:|
"""
for k in runs:
    r=d[k]
    report+=f'| {k} | {r["peak_allocated"]/2**30:.6f} | {r["peak_reserved"]/2**30:.6f} | {r["allocated_exit"]} |\n'
report+=f"""
All completed GPU processes reported zero live allocated bytes after cache release. The final guarded nvidia-smi reading was {idle} MiB of 8,192. Peak figures are PyTorch allocator counters, not a continuous board-wide sample.

`results_door1_ml7.json` contains the per-block scores, generated tokens, seed-level comparisons, raw GPU measurements and terminal checks. `source_history.json` encodes the earlier script revisions as reverse line edits against the final file. The collector reconstructs them in memory and checks their SHA-256 values against the original receipts. `SHA256SUMS` covers the deliverables and raw receipts.
"""
(root/"DOOR1_ML7_REPORT.md").write_text(report)
lines=["# Door 1 · Dory 2.0-4B · CLOSED_ARTIFACT",
       "The benchmark is verified. KG-D1B failed. Scores use 1,168 held-out targets and six exact-answer tasks.",
       "| Cycle / arm | NLL | KL | Top-1 | Exact |","|---|---:|---:|---:|---:|"]
for k in names+c2+["KV_Q8","KV_Q4"]:
    v=z[k]
    lines.append(f'| {2 if k in c2 else 1} / {k} | {v["nll"]:.9f} | {v["kl"]:.9f} | {v["top1"]:.4%} | {v["correct"]}/6 |')
lines+= [
    "",
    "KG-D1A passed. (WRᵀ)(Rx) FP64 max 3.73e−14, BF16 weight inverse peak 0.0002594, [D_scale,D_gate] error 0.000.",
    "ML7B null-minus-arm ΔKL / ΔNLL was −0.004464 / −0.008432 random, −0.005501 / −0.015730 magnitude, −0.004441 / −0.014580 Gaussian.",
    "ML7B lost both metrics on 5/5 seeds of each stochastic null. Holm p = 1 for all three. Five exact signs give raw p ≥ 1/32.",
    "KG-D1C matched BF16 at the 0/6 floor. All direct answers terminated. Short calculations were often truncated.",
    f"Restoring O reduced KL most ({b['RESTORE_O']['kl']:.9f}). C2_O routes 35,328 W6 rows by saved diagonal loss and cuts KL {gain['C2_O']:.3%}.",
    f"C2_DIAG_O cuts KL {gain['C2_DIAG_O']:.3%} with higher NLL. Each W6 arm except TRACE_0625 adds 0.25 bpw relative to W_in.",
    f"KG-D1D measured Q4/Q8 key noise {kv['key_error_variance']:.2f}× and KL {kv['kl']:.2f}×. Direct answers were identical to BF16.",
    f"Gemma PLE NULL. Projection RMS {g['projection_rms']:.8f}, attenuation {g['1']['ratio']:.8f}, ×64 NLL {g['1']['nll']:.8f} → {g['64']['nll']:.8f}, KL {g['64']['kl']:.8f}.",
    f"R4 3/3, 0 warnings, 0 bare asserts. GPU allocated/reserved peaks {alloc:.4f}/{peak:.4f} GiB, exit 0 bytes, idle {idle} MiB.",
    "SHA-256 values follow. See SHA256SUMS for all receipts."
]
for name in ("door1_ml7_closer.py","results_door1_ml7.json","DOOR1_ML7_REPORT.md"):
    lines.append(f"- `{name}` `{sha(name)}`")
if len(lines)>30:
    raise RuntimeError("handoff limit")
(root/"FINDINGS.md").write_text("\n".join(lines)+"\n")
files=["FINDINGS.md","door1_ml7_closer.py","DOOR1_ML7_REPORT.md","results_door1_ml7.json",
       "verify.py","collect.py","report.py","reproduce.sh","source_history.json","idle.json","r4.json"]
files.extend(f"{n}.{suffix}" for n in ("cycle1","cycle2","gemma","output","worked") for suffix in ("log","json"))
(root/"SHA256SUMS").write_text("".join(f"{sha(n)}  {n}\n" for n in files))
