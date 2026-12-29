# SOP-27 Why-Peel — GPU Strike 21 (LFM3-1.7B), SOP-22 horizon for Strike 23
**Verdict carried forward: `KEEP_M2_V2`** ([ASTRA_GPU_STRIKE21_REPORT.md:1](ASTRA_GPU_STRIKE21_REPORT.md), [decision.json](deliverable/results/decision.json)). Two
premises in the brief need correction before peeling: (i) `LUT_per_proj` **is already the joint arm** — it starts from `GS_S1 γ=0.90`, adds per-projection centroids,
then re-runs the scale step ([ASTRA_GPU_STRIKE21_REPORT.md:48](ASTRA_GPU_STRIKE21_REPORT.md), [lut_per_proj.json](deliverable/results/lut_per_proj.json)
`source=GS_S1`); (ii) its PPL is lower than `M2` on all 4 splits but **not** lower than `LUT_fixed` on all 4 (math `+0.00229`, arc `+0.00261`,
[decision.json](deliverable/results/decision.json) matched `LUT_per_proj−LUT_fixed`). All splits below: Wiki 2K / Wiki 16K / GSM8K / ARC-C
([ASTRA_GPU_STRIKE21_REPORT.md:8](ASTRA_GPU_STRIKE21_REPORT.md)).
## Peel 1 — Why `γ=0.90` rescues Gauss-Seidel, and why damped Jacobi also wins
**Bare operator.** Jacobi fits every projection's scale group-ridge against the *frozen* S1 activations, then commits all deltas at once. Gauss-Seidel
(`deliverable/sequential.py:42,85-106,134-135`) copies each layer's committed scales back (`p.scales.copy_(new)`) before the next layer's probe runs, so downstream
projections are refit on already-corrected inputs. `γ` multiplies the ridge delta before the FP16 fold (`delta * gamma`, clamp ±0.25; `sequential.py:82-84,36-40`).
**Undamped GS overshoots in hyper-validation, not everywhere.** `GS γ1 − M2`: hyper `+0.000382`, selection `+0.000235`, GSM8K `+0.000251`, but Wiki 2K `−0.000366`,
Wiki 16K `−0.000035`, ARC-C `−0.000079` ([ASTRA_GPU_STRIKE21_REPORT.md:33](ASTRA_GPU_STRIKE21_REPORT.md)). It still wins 31/56 test windows over M2 ([ASTRA_GPU_STRIKE21_REPORT.md:42](ASTRA_GPU_STRIKE21_REPORT.md)). So the failure is a *selection-split* failure (+0.0004 nats), not a collapse: sequential refitting
double-counts part of each upstream correction when the same residual reappears, already shrunk, in the next layer's input — the full step then over-shrinks
downstream scales. Evidence for the mechanism, not just the story: full-step GS changed exactly **1 of 153** penalty choices vs Jacobi (layer-19 `feed_forward.w2`,
index 3→6) and its per-layer drift was smaller in 22/24 layers ([ASTRA_GPU_STRIKE21_REPORT.md:42](ASTRA_GPU_STRIKE21_REPORT.md)) — i.e. at `γ=1` GS ≈ Jacobi with a
noisier tail choice. **Damping is the active ingredient; order is second-order.** At `γ=0.9` **all 153 choices agree** between GS and Jacobi
([ASTRA_GPU_STRIKE21_REPORT.md:42](ASTRA_GPU_STRIKE21_REPORT.md)), yet both beat M2 on test KL on all 4 splits (`GS_S1 γ.9`: 35/56,
`−0.00043/−0.00049/−0.00029/−0.00042`; `M2_damp`: 38/56, `−0.00069/−0.00037/−0.00025/−0.00044`; [ASTRA_GPU_STRIKE21_REPORT.md:34-36](ASTRA_GPU_STRIKE21_REPORT.md)).
Head-to-head `GS_S1 γ.9 − M2_damp` is mixed (hyper `+0.000211` for Jacobi, selection `−0.000274` for GS, tests 2–2;
[ASTRA_GPU_STRIKE21_REPORT.md:35](ASTRA_GPU_STRIKE21_REPORT.md)): **neither order consistently wins**. The shared cause is shrinkage: hyper KL is minimized at
`γ=0.9` for pass 2 (1.0/0.8/0.9 → 0.078735/0.078321/0.078238) in *both* orders ([ASTRA_GPU_STRIKE21_REPORT.md:44](ASTRA_GPU_STRIKE21_REPORT.md)). Ridge deltas fit on
48 windows carry estimation noise; a 10% shrink toward S1 trades a little bias for variance reduction in every downstream layer the delta propagates through. GS
propagates the *same* shrunken delta further (committed activations), which is why GS.9 wins selection while Jacobi-damp wins hyper — different splits, same effect.
**`R` falls, but `R` is not the cause.** `R` (reflected-KL ratio, [ASTRA_GPU_STRIKE21_REPORT.md:26](ASTRA_GPU_STRIKE21_REPORT.md);
[audit.json](deliverable/results/audit.json) `reflection`): M2 `3.30/3.26/3.42/3.52` → scale-step arms `≈3.17–3.25`. But `GS γ1` already has low `R`
(`3.20/3.21/3.41/3.40`) while *losing* hyper/GSM8K — so low `R` does not entail low KL. All `η_naive = 2(R−1)/(R+1) ∈ [1.04,1.12] > 1`
([audit.json](deliverable/results/audit.json) `eta_naive`): the fitted direction, reflected about A, is worse than the forward step — consistent with a partially
overshooting but not divergent step. The report itself warns neither statistic establishes convergence
([ASTRA_GPU_STRIKE21_REPORT.md:26](ASTRA_GPU_STRIKE21_REPORT.md)). Scale L2 tells the same story: M2 3.0362 > M2_damp 3.0121 > GS γ1 2.9899 > GS.9 2.9784
([ASTRA_GPU_STRIKE21_REPORT.md:15-19](ASTRA_GPU_STRIKE21_REPORT.md)) — damping and sequential refit both end closer to S1, and closer wins. **One damped pass is the
sweet spot.** Pass 3 (from M2, either order, either γ) *loses* hyper KL (`+0.00030…+0.00041`) and 127/153 projections choose zero gain
([ASTRA_GPU_STRIKE21_REPORT.md:44](ASTRA_GPU_STRIKE21_REPORT.md); [third.json](deliverable/results/third.json)): after one correction the residual is mostly
fit-window noise. Damped pass-2 arms still fail selection alone (`M2_damp` selection `+0.000042` vs M2) — they only qualify jointly with the selection-split
evidence.
## Peel 2 — Why per-projection LUTs beat global, and what the joint arm actually is
**The joint arm already ran.** `LUT_per_proj` = `GS_S1 γ=0.9` source + per-projection 16-centroid refit + one more Jacobi scale step
([ASTRA_GPU_STRIKE21_REPORT.md:48-50](ASTRA_GPU_STRIKE21_REPORT.md)). Vs M2 it wins **43/56**, KL lower and PPL lower on 4/4
([ASTRA_GPU_STRIKE21_REPORT.md:71](ASTRA_GPU_STRIKE21_REPORT.md)); gains over v1 `+6.23/+4.60/+4.83/+6.77 pp` ([audit.json](deliverable/results/audit.json)
`arms.LUT_per_proj`). But vs its own source `GS_S1` it is **not** a clean 4/4 sweep: 31/56 wins, Wiki 16K KL `+0.000089` (regresses), others `−0.00026…−0.00035` ([decision.json](deliverable/results/decision.json) matched `LUT_per_proj−GS_S1`). The centroid step's marginal value over damped GS is real but small (~0.0003 nats)
and split-dependent — exactly why it was ineligible for promotion: only the pre-registered BEST (`GS_S1`, frozen before test,
[ASTRA_GPU_STRIKE21_REPORT.md:6-8](ASTRA_GPU_STRIKE21_REPORT.md)) could ship, and it failed the strict per-split PPL gate on ARC-C by `+0.000256`
([ASTRA_GPU_STRIKE21_REPORT.md:3,88](ASTRA_GPU_STRIKE21_REPORT.md)). **Why per-projection wins: the shared table is shrinkage-limited, not information-limited.**
Global chose `λ=1.0` (14/16 entries changed, max shift 0.00195); per-projection chose `λ=0.01` (2220/2448 entries changed,
[ASTRA_GPU_STRIKE21_REPORT.md:48](ASTRA_GPU_STRIKE21_REPORT.md); [lut_global.json](deliverable/results/lut_global.json),
[lut_per_proj.json](deliverable/results/lut_per_proj.json)). One table for 153 projections must compromise across incompatible optima, so hyper-validation forces
heavy penalty; freeing each projection lets `λ` drop 100×. Cost: `153 × 16 × FP16 = 4,896 B = 4.78125 KiB = 0.00037544%`
([ASTRA_GPU_STRIKE21_REPORT.md:52](ASTRA_GPU_STRIKE21_REPORT.md)), zero extra FLOPs (lookup replaces a constant). **Per-type centroid shifts are systematic** (from
[lut_per_proj.json](deliverable/results/lut_per_proj.json) selected trial, 153 projections; layer-type means from [drift.json](deliverable/results/drift.json)
`centroid_l2`, attention layers 0.0644 vs conv layers 0.0458):
  | Projection type | n | entries changed /16 (mean) | max-shift mean (max) |
  |---|---:|---:|---:|
  | attn.g_proj | 11 | 15.0 | 0.0249 (0.0508) |
  | attn.v_proj | 11 | 15.7 | 0.0163 (0.0234) |
  | conv.out_proj | 13 | 13.5 | 0.0171 (0.0332) |
  | attn.k_proj | 11 | 15.5 | 0.0123 (0.0215) |
  | ff.w2 (down) | 24 | 11.5 | 0.0137 (0.0195) |
  | attn.o_proj | 11 | 12.5 | 0.0101 (0.0156) |
  | attn.q_proj | 11 | 15.8 | 0.0103 (0.0156) |
  | ff.w1 / ff.w3 (gate/up) | 24 | 15.4 / 15.9 | 0.0097 / 0.0093 |
  | conv.in_proj | 13 | 15.2 | 0.0093 (0.0137) |
Gate/value/output-of-conv centroids move farthest; the down-projection (`w2`) and attention output (`o_proj`) move least and change fewest entries — their codebooks
are already near-optimal under the fixed table. **Caveat (sieve T4):** no JSON records kurtosis/asymmetry per projection; "different optimal codebooks" is inferred
from shift size + chosen `λ`, not measured tail statistics. The `reg` field tracks code counts (w1/w3 ≫ o_proj), not tail shape. **How much SSE was recovered? Almost
none — and that is the point.** On common hyper inputs ([ablation.json](deliverable/results/ablation.json) `hyper_sse`; [ABLATION.md:5-7](deliverable/ABLATION.md)):
`GS_S1` 427281.7 → `LUT_fixed` 426374.9 (−0.212%) → `LUT_global` 426365.6 (−0.0022% vs fixed control) → `LUT_per_proj` 426090.3 (**−0.0668% vs fixed control**,
−0.279% vs source). Per-projection centroids recover only ~285 SSE units beyond the extra scale step, yet buy `−0.000531` hyper KL vs fixed
([ASTRA_GPU_STRIKE21_REPORT.md:40](ASTRA_GPU_STRIKE21_REPORT.md)) — SSE on fit windows is a weak proxy for end-to-end KL, consistent with Peel 1's `R` lesson. The
brief's "95.6% non-scale SSE" denominator appears in **no** Strike-21 JSON; treat it as unverified. Global's weakness is split-specific: it beats fixed on Wiki/GSM KL but **loses ARC-C KL** (`+0.000081`, [ASTRA_GPU_STRIKE21_REPORT.md:39](ASTRA_GPU_STRIKE21_REPORT.md)) and its GSM8K PPL rises vs M2 (`+0.00285`,
[ASTRA_GPU_STRIKE21_REPORT.md:88](ASTRA_GPU_STRIKE21_REPORT.md)) — one compromised table helps where projections agree, hurts where they don't. **Is joint `GS.9 +
LUT_per_proj` a bigger breakthrough?** It is the `LUT_per_proj` arm itself: best hyper KL (0.078038,
[ASTRA_GPU_STRIKE21_REPORT.md:24](ASTRA_GPU_STRIKE21_REPORT.md)), 43/56 vs M2, but only +31/56 over its GS.9 source and both Wiki gains over M2 fall below the 2 pp
target ([ASTRA_GPU_STRIKE21_REPORT.md:50](ASTRA_GPU_STRIKE21_REPORT.md)). Verdict: a real zero-FLOP improvement, **not yet a promotion** — it must be pre-registered
as BEST *before* test access (Strike 23, Peel 4).
## Peel 3 — Why `M2+R` wins PPL everywhere and loses selection everywhere
`M2+R` = M2 scales + refit of `model.embedding_norm.weight` (γ=0, step 1.5, penalty 0.02; 2046 BF16 entries changed,
[ASTRA_GPU_STRIKE21_REPORT.md:46](ASTRA_GPU_STRIKE21_REPORT.md); [selection.json](deliverable/results/selection.json)). Trade-off vs M2: **ΔPPL
−0.300/−0.087/−0.026/−0.063** (4/4 wins) vs **ΔKL +0.000249/+0.000012/+0.000072/+0.000065** (4/4 losses)
([ASTRA_GPU_STRIKE21_REPORT.md:63](ASTRA_GPU_STRIKE21_REPORT.md); [decision.json](deliverable/results/decision.json)). On selection: ΔKL `+0.000343`, ΔNLL `−0.00493`
→ `KL + 0.05·NLL` worsens by `+0.000096` ([selection.json](deliverable/results/selection.json) `metrics.M2+R` vs `M2`). The norm refit sharpens logits toward the
*realized* calibration tokens: realized-token likelihood (PPL/NLL) improves while divergence from the teacher's full distribution (KL) worsens — the two metrics
genuinely conflict, and the registered objective prices KL first. **Tied vs untied.** LFM3's head is tied: `lm_head.weight is embed_tokens.weight` is asserted in
code on a misleadingly labelled check ([lut4.py:252](deliverable/lut4.py); [score.py:1](deliverable/score.py)), and the fitted vector is
`model.embedding_norm.weight`, the last norm before that tied head ([lut4.py:150](deliverable/lut4.py)). Sharpening it rotates/scales hidden states into a *shared*
embedding geometry — it cannot act as a pure temperature on logits. Retention of M2's KL reduction: 99.298/99.961/99.534/99.630% per split, 99.847% pooled — Wiki 2K
alone breaches the 99.3% gate before rounding ([ASTRA_GPU_STRIKE21_REPORT.md:46](ASTRA_GPU_STRIKE21_REPORT.md)). On Gemma-4-E4B-IT the head is untied and the final
norm is a separate BF16 vector ([ASTRA_GPU_STRIKE17_REPORT.md:42](../gpu_strike17_gemma4_deconv/ASTRA_GPU_STRIKE17_GEMMA4_REPORT.md)): a norm refit there is a freer
logit-scale lever (Strike 17's norm-only null moved PPL −11.5% at +82.8% KL — prior peel), so expect the *same sign* of trade-off, larger in magnitude. Falsifiable
in Strike 23 (below): if untied `M+R` improves selection `KL+0.05NLL`, the tied-geometry explanation is wrong.
## Peel 4 — Pre-registered spec: `GPU_STRIKE23` (Gemma-4-E4B-IT v2)
Baseline to beat is Strike-17 **B3** (not A): hyper KL 0.0441123, test KL 0.050713/0.050229/0.025491/0.040634
([ASTRA_GPU_STRIKE17_REPORT.md:17](../gpu_strike17_gemma4_deconv/ASTRA_GPU_STRIKE17_GEMMA4_REPORT.md)). Architecture facts: 95 LUT4 + 248 W8 projections, FP16 scales
per 64 columns ([ASTRA_GPU_STRIKE17_REPORT.md:42](../gpu_strike17_gemma4_deconv/ASTRA_GPU_STRIKE17_GEMMA4_REPORT.md)); layers 24–41 reuse layer-22 sliding KV (15) /
layer-23 full KV (3) with only 7 active projections each ([ASTRA_GPU_STRIKE17_REPORT.md:42](../gpu_strike17_gemma4_deconv/ASTRA_GPU_STRIKE17_GEMMA4_REPORT.md)); PLE
embedding tables exist and stay frozen (model_card: unchanged codes/embeddings); untied final `norm.weight` is a fitted slot.
| Element | Strike 23 pre-registration |
|---|---|
| Arms | A, B3 (replay), `M2_damp` (Jacobi γ∈{1.0,0.9,0.8}), `GS γ∈{1.0,0.9,0.8}` (one sequential sweep), `LUT_per_proj` (on GS.9; λ∈{0.01,1.0}), `LUT_fixed` control, `B3+GS.9` (GS from B3 scales), `+R` norm variant of the selection winner |
| GS march under KV sharing | Commit layers 0–23 in order; layers 22/23 K/V committed **once**; layers 24–41 refit only their 7 active projections (q/o/MLP/PLE-gate) against activations produced with the shared KV — never refit k/v slots for 24–41 |
| LUT scope | Per-projection centroids **only on the 95 LUT4** projections (W8 has no 16-point codebook); sidecar `95×32 B = 3,040 B` (`0.000047%` of 6,476,741,268 B); global-table arm included as the Peel-2 control |
| Frozen | All codes, both embedding tables incl. PLE, loader/header byte-identical; only scales (343 slots), optional 95 codebooks, optional final norm may change |
| Selection | Hyper (8 windows) picks γ and λ; selection (8 windows) picks BEST by KL and by `KL+0.05·NLL` **before** any test access; freeze SHA-256 recorded; no arm substitution after testing (Strike-21 failure mode) |
| Kill gates (any failure ⇒ `KEEP_B3`, no staging) | (1) BEST hyper KL ≥ B3 hyper KL; (2) BEST loses to B3 on any test split KL by >0; (3) BEST PPL worse than B3 on any split (the Strike-21 ARC `+0.000256` failure); (4) <54/56 wins vs A or <48/56 vs B3 (Strike-17 windows: 24 short + 32 long); (5) reflected null wins >0 windows; (6) `+R` arm: per-split retention of scale-step KL reduction <99% or pooled <99.3% |
| Falsifiable predictions | P1: `γ=0.9` hyper-beats `γ=1.0` in *both* orders (damping, not order, is active); if γ=1.0 wins hyper, Peel 1 is falsified for Gemma. P2: `LUT_per_proj` beats `LUT_fixed` KL ≥3/4 splits and hyper by ≥0.0002. P3: untied `+R` still loses `KL+0.05NLL` selection while winning PPL (metric-geometry, not tied-head artefact). P4: GS gain concentrates in layers 0–23 + shared-KV layers 22/23; layers 24–41 drift ≈ Jacobi (no k/v to refit) |
| Byte/FLOP budget | Scales: 0 B. Codebooks: +3,040 B sidecar (global arm: 0 B). Norm variant: 0 B. Inference FLOPs: +0 in all arms |
## T1–T4 false-bedrock sieve
| Test | Claim tested | Result |
|---|---|---|
| T1 Confound | "GS/order caused the win" | **FALSE BEDROCK** — `γ=0.9` Jacobi matches/beats GS.9 test KL (38 vs 35 wins); order effect is split-dependent noise ([ASTRA_GPU_STRIKE21_REPORT.md:35,42](ASTRA_GPU_STRIKE21_REPORT.md)) |
| T1 Confound | "`LUT_per_proj` gain is the centroid step" | **SURVIVES, weakened** — `LUT_fixed` control isolates it: −0.0668% SSE, 37/56 KL wins vs fixed, but Wiki 16K regresses vs source ([ABLATION.md](deliverable/ABLATION.md); [decision.json](deliverable/results/decision.json)) |
| T2 Metric substitution | "Lower PPL ⇒ better model" (`M2+R`) | **FALSE BEDROCK** — PPL 4/4 wins with KL 4/4 losses; `ΔNLL=−0.0049` buys `ΔKL=+0.00034` on selection ([selection.json](deliverable/results/selection.json)) |
| T2 Metric substitution | "Lower `R`/higher η ⇒ converged/better" | **FALSE BEDROCK** — `GS γ1` has low `R` yet loses hyper/GSM8K; η>1 everywhere ([audit.json](deliverable/results/audit.json)) |
| T3 Leakage/selection | Post-hoc BEST substitution | **SURVIVES as guard** — freeze preceded tests ([ASTRA_GPU_STRIKE21_REPORT.md:6](ASTRA_GPU_STRIKE21_REPORT.md)); LUT arms correctly ineligible despite 43/56. Residual risk: ±0.0003-nat margins on 8-window splits are within split noise — hence Strike-23 kill gates require per-split sweeps, not means |
| T4 Transfer | "Per-type codebooks differ (kurtosis)" | **UNPROVEN** — shift-size pattern is systematic (g_proj ≫ w2/o_proj) but no tail statistic is recorded in any JSON; Strike 23 must log per-projection kurtosis before asserting mechanism |
## SOP-22 unlock horizon (what Strike 23 unlocks if predictions hold)
1. **Pre-registered joint arm eligibility.** If P2 holds under kill gates, `GS.9 + LUT_per_proj` becomes shippable at +3,040 B / +0 FLOPs on Gemma — the first
promotion path for the centroid step, blocked in Strike 21 only by registration order. 2. **Damping as a universal hyperparameter.** P1 across two architectures
(hybrid-conv LFM3, pure-softmax Gemma, shared KV) would promote `γ=0.9` from fit-window artefact to a transferable default for scale deconvolution. 3. **Norm-refit
pricing.** P3 prices the untied norm lever explicitly (ΔKL vs ΔPPL per split), ending PPL-based promotion claims; the `+R` arm ships only if it wins the registered
`KL+0.05·NLL` objective outright.
