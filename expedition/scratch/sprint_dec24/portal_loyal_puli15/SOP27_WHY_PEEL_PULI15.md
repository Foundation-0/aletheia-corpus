# SOP-27 Why-Peel — Loyal Puli 1.5 (`glimmer-ternary-v1`)

**SOP-25 × SOP-27 · Laws 1–5 · zero-skim**
Verifier: `verify_puli15_bitbudget.py` — 92 checks, zero shared code, exact `Fraction`/`int` only.
3× R4 parity: `python3 -I -B` / `-I -O -B` / `-I -B -W error` → all exit 0, zero stderr, 9006-byte stdout, identical SHA-256:
`a7540e71f9c063a20e147119ff0ca7c919e66d915ed52080feb5c29b1c7becfb`

---

## 1. Stage A → B: Bare Operator Decomposition

All product branding stripped. Five load-bearing mechanisms extracted from published source and independently verified by exact rational arithmetic.

### OP-1 — Blocked base-3 ternary codec with sub-block gain LUT and log₂ scale
- **Trit packing:** 128-weight blocks; base-3 digits (trit+1 ∈ {0,1,2}) packed **5 per byte** (`y₀+3y₁+9y₂+27y₃+81y₄`; 3⁵=243≤256). Exact rate: **8/5 = 1.6 b/w** (verified: `16016999/10010624 = 1.60000006` including per-matrix tail padding of 936 slots model-wide = 187.2 bytes waste).
- **Per-block log₂ scale:** 1 unsigned byte per 128 weights, `sc = 2^((b−128)/24) × r_row`. Exponent range [−16/3, 127/24] octaves at 1/24-octave resolution, bias 128. Cost: **1/16 b/w**.
- **Sub-block gain LUT:** 8× 2-bit gain indices per 128-block, each covering 16 consecutive weights. LUT = {0.62, 0.86, 1.12, 1.48} = exact Fractions {31/50, 43/50, 28/25, 37/25}. Step ratios 43/31, 56/43, 37/28 (near-geometric, ~1.30–1.39). Cost: **1/8 b/w**.
- **Block-local rate:** 8/5 + 1/16 + 1/8 = **143/80 = 1.7875 b/w** (exact). All-in ternary rate including 2-byte per-row `.r` and 2-byte per-column `.d` auxiliaries: **1.791234 b/w** (rounds to card-quoted 1.79).
- **Verified correction:** the excavation report's claim "1.7875 b/w reproduces 5.59 GB" is **FALSE**. Block-local actual = 5,582,925,192 B = **5.58 GB** (2dp). The card's 5.59 GB is only reached when 2-byte `.r`/`.d` auxiliaries are included (ternary total = 5,594,586,504 B → 5.59 GB interval).

### OP-2 — Activation-side 512×512 FWHT + learned per-channel diagonal
- Normalized 512×512 Hadamard (9 doubling iterations, 1/√512; H@H=I, self-inverse). Weights stored in rotated basis; at inference the **activation** is transformed: `z = H(x ∘ d)` where `.d` is a learned per-column diagonal (2,635,776 elements, 2 bytes each = FP16/BF16).
- Purpose: isometry + diagonal preconditioner spreads activation outliers uniformly before ternarization, converting heavy-tailed error into uniform error.
- Metal fuses sign/scale flip + FWHT-512 + reorder + cast into one kernel pass (constant `0.044194173824159216 = 1/√512`).

### OP-3 — Low-rank additive residual `W_eff = W_tern + B @ A`
- After dequantization: `w += B @ A` (LoRA-style low-rank float residual). Separates the top-r singular subspace from the ternary bulk.
- **Verified:** `puli_mlx.py` asserts **no `.A`/`.B` tensors in shipped layers** — the residual exists in the format/codec but is **empty in the published weights**. This is a critical discovery: the low-rank residual pathway is architecturally supported but not populated in the release.

### OP-4 — Sensitivity-stratified mixed-precision allocation
- **Ternary (1.79 b/w all-in):** Q, O, attention-gate, 3× MLP projections — 312 matrices, 24,986,517,504 weights (verified exact).
- **4-bit:** K/V projections (per-64 scale, zero-point 7.5, nibble-packed; exact rate **69/16 = 4.3125 b/w**) and lm_head (exact rate **4.250079 b/w**).
- **3-bit:** token embeddings (8 values per 3 bytes, zero-point 3.5; exact rate **3.250079 b/w**).
- **BF16:** all norms (2,782,208 B).
- **Verified byte budget** under unique best-fit hypothesis (`.r`=2B, `.d`=2B, 4-bit scale=2B, 3-bit scale=2B): grand total = **6,953,701,768 B** vs `pack.json` `weights_bytes` = 6,953,901,944 → residual **+200,176 B** (0.0029%, consistent with safetensors container headers; binaries not downloaded, unverified).
- **16-bit/packed ratio:** 55,709,561,856 / 6,953,901,944 = **8.0113×** → card's "8.0× smaller" holds.

### OP-5 — IEEE-754 FP16 bit-slip (`0xC000C000` mask)
- 2-bit trit codes recoded into the **sign + top-exponent bits** of half-floats. Mask `0xC000` (per halfword) / `0xC000C000` (per 32-bit word) clears all mantissa bits.
- **Verified over all 4 input codes** (exact rational FP16 decode):

| Code (trit) | Pattern | Halfword | FP16 value | ×½ (kernel) |
|---|---|---|---|---|
| 00 (−1) | 11 | `0xC000` | −2.0 | **−1.0** |
| 01 (0) | 00 | `0x0000` | +0.0 | **0.0** |
| 10 (+1) | 01 | `0x4000` | +2.0 | **+1.0** |
| 11 (invalid) | 00 | `0x0000` | +0.0 | **0.0** (silent alias) |

- **Quirks verified:** (a) raw masked magnitude is **2.0 not 1.0** — the kernel's ×0.5 factor is load-bearing; (b) pattern 10 produces **−0.0** (negative zero); (c) invalid code 11 silently aliases to +0.0 (same as trit 0); (d) **no NaN/Inf reachable** — mask confines values to {+0.0, −0.0, +2.0, −2.0}.
- **Runtime residency:** 32 bits per 16 weights recode word = exactly **2 b/w** ("2 bits in memory"). Total runtime ternary: 2 (recode) + 1/8 (gains) + 1/8 (FP16 scales) = **9/4 = 2.25 b/w** = 7,050,780,672 B = 7.05 GB.

### OP-6 — FP16 vs FP32 LUT divergence (cross-kernel non-determinism)
- **Verified:** Metal FP16 LUT = {635/1024, 1761/2048, 1147/1024, 379/256} ≠ Triton FP32 LUT ≠ nominal decimals. All four constants have nonzero rounding in both precisions, and **FP16 ≠ FP32** for all four.
- Relative errors (FP16): +0.000189, −0.000159, +0.000105, +0.000317.
- **Implication:** Metal and Triton packed paths are **not bit-identical**. Cross-platform parity cannot be assumed.

---

## 2. T1–T4 False-Bedrock Sieve

### Surprise A: "90% retention at 1.79 b/w" with undisclosed QAT + unpacked Terminal-Bench

| Layer | Tag | Analysis |
|---|---|---|
| **T1** — Is the 90% claim even correctly computed? | **T1 PASS** | Verified: unweighted mean of 7 kept-ratios = **90.1204%** → rounds to 90. Also 631/7 = 90.14 → 90. The arithmetic is internally consistent. |
| **T2** — What representation swap explains retention? | **T2 PARTIAL** | OP-1/OP-2/OP-4 provide a structurally sound codec: rotation spreads outliers, sub-block gains give ~5+ bits effective amplitude resolution per 16-weight group, mixed precision protects sensitive tensors. This is consistent with known ~2-bit QAT behavior **when** error compensation is applied. **But:** OP-3 low-rank residual is **empty** in shipped weights (verified: no `.A`/`.B` tensors). The error-compensation stack is weaker than the format suggests. |
| **T3** — Is the eval measuring the packed path? | **FALSE_BEDROCK_SUSPECT** | Terminal-Bench 2.1 ran **all models unpacked at 16-bit on vLLM** (n=27, single try, 12 vs 14 solved, σ≈2.6, 6–9 startup failures counted as losses). This validates **weights only**, not packed kernels. The entire packed-path correctness evidence is "two prompts matched token-for-token." **Open boundary:** zero statistically meaningful packed-vs-unpacked parity evidence exists in the public record. |
| **T4** — What is the true bedrock? | **FALSE_BEDROCK_SUSPECT** | The 90% headline is **not reproducible from public artifacts**. No training recipe (QAT objective, data, curriculum, hyperparameters) is disclosed anywhere. Build stage `sustain_0006` implies a long private iterated pipeline. The dominant confound is **undisclosed QAT/distillation** — the codec alone (OP-1/2/4) cannot explain 90% retention at 1.79 b/w without it. **Open boundary:** the training recipe is the single largest missing variable. |

### Surprise B: MuSR 83% drop vs Underdog Tool Bench 99% retention

| Layer | Tag | Analysis |
|---|---|---|
| **T1** — Are the numbers correctly computed? | **T1 BORDERLINE** | MuSR: computable kept = **82.4937%** (rounds to **82**), published **83%**. Feasible interval under 1dp score rounding: [82.3789, 82.6087]% — straddles 82.5, so 83% is achievable **only at the extreme corner** of rounding intervals. Not a hard falsification but a yellow flag. Tool Bench 91/92 = 98.91% → 99% is clean. |
| **T2** — What representation difference explains the gap? | **T2 PASS** | MuSR tests multi-step logical chain reasoning over long stories (756 questions, 3 sections). Each reasoning step compounds ternarization error; errors cascade multiplicatively across chain length. Underdog Tool Bench tests shallow schema/tool-call routing (100 multi-call cases) — a single forward-pass classification per call, minimal compounding. **4-bit K/V protection** (OP-4) preserves attention fidelity for tool-call retrieval but cannot prevent reasoning-chain error accumulation in the ternary MLP/Q/O bulk. |
| **T3** — Is the benchmark comparison fair? | **FALSE_BEDROCK_SUSPECT** | Underdog Tool Bench is **Loyal's own test built from BFCL tasks** (100 cases: 62 parallel + 38 parallel-multiple). The first Puli scored **149% of its own 16-bit base** on this bench (64.0 vs 43.0) — a red flag for base weakness or eval quirks. "99% kept" is measured on a self-built, self-scored instrument. MuSR is a public, standardized benchmark. **Open boundary:** the 99% vs 83% gap may partly reflect eval-instrument differences, not just capability differences. |
| **T4** — What is the true bedrock? | **T4 PARTIAL** | Rate–distortion theory certifies the codec is near-optimal **entropy coding** (see §3 below). The differential degradation pattern (reasoning ≫ tool-use) is **consistent with known ternary quantization behavior**: chain-of-thought reasoning is disproportionately sensitive to weight precision. However, without the training recipe, we cannot certify whether the 83% MuSR reflects optimal PTQ+QAT tradeoff or suboptimal recipe. **Open boundary:** training recipe again. |

---

## 3. T4 Certified Bedrock: Rate–Distortion Analysis

- **Entropy bound:** log₂3 = 1.585 b/w is the theoretical minimum for ternary weights. Base-3 packing at 8/5 = 1.6 b/w achieves **>99% efficiency** (verified: efficiency > 105/106 = 0.990566, best bound at k=53). 
- **Verified correction:** the published claim "95% of the log₂3 bound" is **arithmetically wrong**. True efficiency is **>99%** (waste <1%). The codec is near-optimal entropy coding.
- **Structured VQ interpretation:** the full system (base-3 packing + near-geometric gain LUT + 1/24-octave log-scale + Hadamard rotation + mixed precision) is a **log-uniform structured vector quantizer with outlier spreading**. Nothing violates information theory.
- **What rate-distortion does NOT certify:** the 90% retention figure. R-D theory bounds the *codec*; it says nothing about the *training recipe* that produces weights amenable to ternarization. That remains the open variable.

---

## 4. Concrete Engineering Transfers

### (a) M1 Max Apple Silicon — `Moissanite-Labs/kernels#52`

| # | Transfer | Specification | Parity Gate |
|---|---|---|---|
| 1 | **Metal FP16 bit-slip kernel** | Recode 2-bit trit codes into sign+exponent bits of half-floats (mask `0xC000C000`). Values {+0.0, −0.0, +2.0, −2.0}, kernel ×0.5 → {0, −0.0, +1.0, −1.0}. Handle code-11→+0.0 alias and −0.0 quirk explicitly. | Unit test: all 4 input codes × all 16 weight positions per 32-bit word → exact FP16 bit patterns. |
| 2 | **Base-3 5-trits/byte decoder** | `div/mod` by {1,3,9,27,81} inline in Metal. Handle invalid bytes 243–255 (silent aliasing to digits 0–2 — no error detection in published codec). | Round-trip test: all 243 valid byte values → exact digit recovery. |
| 3 | **FWHT-512 + diagonal fusion** | Single-kernel: sign/scale flip + 512-point Hadamard + reorder + cast. Constant `1/√512 = 0.044194173824159216`. | Compare fused vs 5-separate-passes output: bit-exact match required. |
| 4 | **MANDATORY packed-vs-unpacked parity gate** | **Loyal omitted this.** Run identical prompts through packed Metal path and unpacked FP16 path. Require token-for-token match on ≥100 prompts (not 2). Log any divergence with full tensor state dump. | Pass criterion: 100% token match on 100+ prompts across diverse task types (reasoning, tool-call, long-context). |
| 5 | **FP16 LUT literal audit** | Use exact FP16 LUT {635/1024, 1761/2048, 1147/1024, 379/256}, not nominal decimals {0.62, 0.86, 1.12, 1.48}. Document that Metal FP16 ≠ Triton FP32. | Assert LUT constants match verified FP16 rationals bit-exactly. |

### (b) RTX 3080 / SphereMap-v2 / SiliQuant pipeline

**Falsifiable Stage-1 kill gate** for `8×2b` sub-block gain LUT + `B@A` low-rank residual under **pure PTQ** (no private QAT):

| Hypothesis | Test | Kill criterion |
|---|---|---|
| **H1:** 8×2b gain LUT (+0.125 b/w) improves PTQ ternarization MSE vs scalar ternary at matched bitrate | Implement gain-LUT ternarization on `Spark-X2.6-4B` (RTX 3080, 10 GB). Measure per-tensor MSE with/without gain LUT at matched total bits. | **KILL if:** gain-LUT MSE reduction <10% vs scalar ternary at matched b/w. The +0.125 b/w overhead is not justified. |
| **H2:** `B@A` low-rank residual (rank r=8..64) recovers tool-use benchmark scores under pure PTQ | Train low-rank residual on frozen ternary 4B via LoRA-ES (zero-backprop, track S175d). Measure on BFCL-derived tool-use subset. | **KILL if:** <5% relative recovery on tool-use benchmark vs ternary-only baseline. The residual pathway (empty in Puli 1.5 release) adds inference cost without benefit under PTQ. |
| **H3:** Hadamard-512 rotation reduces ternarization MSE on our checkpoints | Port fused rot-512 CUDA kernel into SiliKernels. Measure ternarization MSE with/without rotation+diagonal on `Nemotron-3.5-Decision-8B`. | **KILL if:** MSE reduction <20% vs unrotated baseline. Rotation overhead (extra kernel pass) not justified on our architecture. |

**Stage-1 go/no-go:** All three hypotheses must pass their kill criteria to proceed to Stage-2 (full model eval). If any fails, redirect effort to alternative quantization lines.

---

## 5. Verified Numbers Summary (from 92-check exact rational verifier)

| Quantity | Value | Source |
|---|---|---|
| Total parameters | 27,854,780,928 | S1 census |
| Ternary parameters | 24,986,517,504 | S1 census |
| BF16 expansion | 55,709,561,856 B | S1 — **EXACT** match to `unpack.py` assert |
| Tensor count | 627 | S1 — **EXACT** match to `unpack.py` assert |
| Trit bytes | 4,997,303,688 | S2 |
| Block-local rate | 143/80 = 1.7875 b/w | S2 — exact Fraction |
| Ternary all-in rate | 1.791234 b/w | S3 — rounds to card's 1.79 |
| Best-fit aux dtypes | (`.r`=2B, `.d`=2B, s4=2B, s3=2B) | S3 — unique minimum residual |
| Grand total bytes | 6,953,701,768 B | S3 |
| Residual vs `pack.json` | +200,176 B (0.0029%) | S3 — open, container headers suspected |
| 16-bit/packed ratio | 8.0113× | S3 — card's "8.0×" holds |
| Mean kept ratio | 90.1204% | S4 — card's "90%" holds |
| MuSR computable kept | 82.4937% (rounds to 82) | S4 — **BORDERLINE** vs published 83% |
| FP16 LUT | {635/1024, 1761/2048, 1147/1024, 379/256} | S6 — exact |
| Packing efficiency | >99% (bound: 105/106 at k=53) | S7 — published "95%" is **wrong** |
| Runtime ternary residency | 9/4 = 2.25 b/w = 7.05 GB | S8 |
| FP16 bit-slip values | {+0.0, −0.0, +2.0, −2.0} → ×½ → {0, −0.0, +1, −1} | S5 — exact over all 4 codes |
| Low-rank residual in release | **EMPTY** (no `.A`/`.B` tensors) | S5/puli_mlx.py assert |

---

## 6. Open Boundaries (honest gaps)

1. **Training recipe undisclosed** — the dominant confound for the 90% claim. `sustain_0006` implies private iterated pipeline. Not reproducible from public artifacts.
2. **Pack.json residual +200,176 B** — consistent with safetensors headers but binaries not downloaded; unverified.
3. **Packed-path parity evidence is 2 prompts** — statistically meaningless. No packed-vs-unpacked parity gate exists in the public record.
4. **MuSR 83% is borderline** — computable point estimate 82.49% rounds to 82; 83% only achievable at extreme corner of 1dp rounding intervals.
5. **Underdog Bench is self-built** — first Puli scored 149% of its own base on it; instrument validity questioned.
6. **FP16 ≠ FP32 LUT** — Metal and Triton packed paths are not bit-identical; cross-platform parity cannot be assumed.
7. **Low-rank residual is empty in release** — OP-3 pathway exists in format but no `.A`/`.B` tensors ship in the published weights.
