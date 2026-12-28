# SOP-27 Retrodictive Future-Back Inversion & Recursive "Why?" Peel
## `GPU_STRIKE5` — Three Surprises, T1–T4 False-Bedrock Sieve (blinded audit replay)

Audit context: independent CPU-only re-verification of `GPU_STRIKE5_RECEIPT.md` and
`deliverable/` (7-gate audit, this document is Gate 7). All numbers below were
re-parsed from `deliverable/results/*.json` / `*.csv.gz` / `*.nvml.json` by the
auditor's own zero-shared-code scripts, not copied from the receipt.

Sieve semantics (per SOP-26/27 usage in this repo):
`T1` isolate the claimed limitation · `T2` change representation and strip labels ·
`T3` invert the failure (run the mechanism backward, derive falsifiable predictions) ·
`T4` demand an obstruction on the stated class (certify TRUE_BEDROCK or flag
FALSE_BEDROCK_SUSPECT and name the missing test).

---

## Surprise 1 — Quantized Gemma-4-E2B beats its own BF16 teacher on raw PPL (`172.39` / `175.36` vs `185.37`), while `v4` beats `NF4` on KL / Top-1 / Top-5; same split on Qwen2.5-1.5B-Instruct (`protected` vs `nf4`)

### Observed (re-verified from `results/gemma.json`, `results/qwen.json`)

| Model | Arm | PPL | KL (nats) | Top-1 % | Top-5 % |
| --- | --- | --- | --- | --- | --- |
| Gemma | bf16 (teacher) | 185.371271 | 0 | 100 | 100 |
| Gemma | nf4 | **172.391048** | 0.3145299 | 78.5889 | 77.7087 |
| Gemma | v3 | 175.935474 | 0.3565081 | 76.7273 | 76.3965 |
| Gemma | v4 | 175.357036 | **0.3030865** | **78.7292** | **78.1348** |
| Qwen | fp16 (teacher) | 8.206991 | 0 | 100 | 100 |
| Qwen | nf4 | 8.643149 | 0.0735265 | 87.6465 | 85.3271 |
| Qwen | protected | 8.728708 | **0.0675683** | **87.9395** | **86.1035** |

Two distinct inversions are bundled here and must be peeled separately:
(a) on Gemma, *quantized < teacher* on raw-text PPL (impossible if PPL measured
fidelity to the teacher); (b) on both models, the arm with *better teacher fidelity*
(KL/Top-1/Top-5) has *worse raw PPL* (Gemma v4 vs nf4; Qwen protected vs nf4).

### T1 — Isolate the claimed limitation

PPL here is cross-entropy against the **raw WikiText-2 token stream**
(`H(P_true, P_model)`), while KL/Top-1/Top-5 measure fidelity to the **teacher
distribution** (`KL(P_teacher \|\| P_quant)`). They are different functionals of
different reference measures; no identity forces them to rank arms the same way.
The Gemma evaluation is 32 windows × 512 targets = 16,384 tokens of *raw* text
scored by an *instruction-tuned* model (`gemma-4-E2B-it`, with final logit cap) —
an out-of-distribution pairing for the teacher. Scope: one model family, one text
domain, one seed-less deterministic eval; Gemma decode unmeasured.

### T2 — Strip labels: the exact decomposition

For any candidate `Q` and teacher `T`, with `CE(Q) = H(P_true, Q)`:

```
CE(Q) − CE(T) = E_{P_true}[log(T/Q)]
              = KL(T || Q)  +  (E_{P_true} − E_{T})[log(T/Q)]
              \___ fidelity ___/   \__ shift-covariance __/
```

The first term is ≥ 0 always (that is why KL/Top-1/Top-5 can only degrade under
quantization). The second term is a covariance between (i) how much the teacher
*over*-allocates probability relative to the true stream and (ii) where
quantization *removes* logit mass. It can be negative and larger in magnitude
than `KL(T||Q)`, which is exactly the observed `CE(Q) < CE(T)` on Gemma.

Mechanism candidate (instruction-tuned overconfidence / logit-variance damping):
instruction tuning sharpens the teacher's predictive distribution; on raw text the
teacher is systematically overconfident (too-peaked). Quantization noise acts like
a learned, input-dependent temperature > 1 / label smoothing: it damps logit
variance, which *reduces* cross-entropy whenever the teacher is overconfident and
the noise is roughly zero-mean in log-probability space. NF4's absmax group
scaling and v4's signed-Hadamard rotation both inject such damping; NF4's coarser,
outlier-dominated scaling damps more aggressively, consistent with nf4 (172.39)
beating v4 (175.36) on raw PPL while v4's per-matrix 16-level histogram-fitted
scales track the teacher more faithfully (lower KL, higher Top-1/Top-5).

### T3 — Invert the failure: falsifiable predictions of the damping hypothesis

1. The PPL gain should shrink or reverse on *in-distribution* (instruction-style)
   text, where the teacher is calibrated. **Not tested by this package** — Gemma
   was evaluated on raw WikiText only.
2. The per-window gain should correlate with teacher overconfidence (negative
   entropy / large margin). Partially testable from `results/windows.csv`:
   v4 wins only 13/32 windows vs NF4 with worst-case +0.387 nats — the gain is
   heterogeneous across windows, consistent with a window-dependent covariance
   term rather than a uniform regularizer.
3. A pure temperature-scaled teacher (`T^(1/τ)`) should capture most of the PPL
   gain without any weight quantization. **Not tested** — this is the cheapest
   discriminating experiment between "damping helps" and "NF4's specific noise
   shape helps".
4. On Qwen (also instruction-tuned) the same split appears for `protected` vs
   `nf4` (better KL/Top-1/Top-5, worse PPL) — but no Qwen arm beats fp16 on PPL
   (8.643 > 8.207), i.e. the damping gain did not overcome the fidelity loss there.
   Consistent with the covariance term being model/domain-dependent in sign and
   size, not a universal law.

### T4 — Obstruction on the stated class / bedrock verdict

- **TRUE_BEDROCK:** the decomposition identity in T2 is exact arithmetic; given
  the measured KL > 0 and measured CE(Q) < CE(T) on Gemma, the shift-covariance
  term *must* be negative and dominant on those windows. There is no escape
  hatch: any explanation that denies the covariance term contradicts the
  recorded numbers.
- **FALSE_BEDROCK_SUSPECT:** the causal story "quantization regularizes
  overconfident instruction models" is a hypothesis, not established by this
  package. Missing tests: (1) above (in-distribution eval), (3) (temperature
  control), and a confidence-correlation analysis. Any prose claiming
  "4-bit quantization improves the model" as a general statement would be false
  bedrock; the honest statement is the measured one: on these 32 raw-text
  windows, with this instruction-tuned teacher, NF4/v4 scored lower raw PPL than
  BF16 while degrading on every teacher-fidelity metric — and BENCHMARK.md says
  exactly that, no more.

---

## Surprise 2 — `ridge256` jumps Dory-2.0-4B Loop-3 agreement `5.27% → 67.77%` while orthogonal `O(d)` Procrustes only reaches `21.88%`

### Observed (re-verified from `results/dory.json`, 512 test positions)

| Map | Top-1 @ pass 3 | KL @ pass 3 | PPL @ pass 3 | Oracle % |
| --- | --- | --- | --- | --- |
| identity | 5.273% | 6.346 | 8094.334 | 1.758 |
| orthogonal | 21.875% | 3.836 | 595.390 | 13.818 |
| ridge64 | 64.648% | 0.620 | 20.033 | 43.604 |
| ridge256 | **67.773%** | **0.425** | **16.349** | 48.730 |

Full 4-pass model PPL is 11.178, so ridge256 recovers most of the gap.

### T1 — Isolate the claimed limitation

The map is fitted on 2,048 validation state pairs (seam after pass k → seam after
pass k+1, 3,072-dim states) and scored on 512 test positions through the frozen
output stack (layers 38–51 + final norm + head). The estimate excludes prefix
feedback and repeated output layers (stated in both receipt and BENCHMARK.md);
the test window was held out of the fits but is a familiar sample from the
earlier evaluation. The orthogonal fit is centre + full SVD Procrustes + one
scale + translation; with 2,048 rows in 3,072 dimensions the rotation is
underdetermined on the whole space (BENCHMARK.md states this) — the solver
supplies one completion.

### T2 — Strip labels: `O(d)` vs `GL(d)` and subspace transport

Strip the model names. We have pairs `(x_i, y_i)` of consecutive loop states and
want a map `M` with `M x_i ≈ y_i` that preserves the *downstream readout*
(a fixed nonlinear head). Three hypothesis classes:

- `identity`: `M = I` — 5.27%.
- `O(d) + scale + shift` (Procrustes): can only rotate/reflect/rescale
  isotropically. If the true inter-loop transport has singular values far from
  1 (anisotropic contraction/expansion) or moves mass *between* subspaces across
  loops, no orthogonal map can represent it — capacity is wasted on the
  underdetermined null space.
- ridge-regularized least squares in `GL(d)` with a rank-`r` constraint on the
  leading directions of the regularized cross-covariance: represents anisotropic
  scaling *and* subspace transport, and spends its capacity only on the
  well-determined leading singular subspace (2,048 samples determine the top
  ~hundreds of directions of a 3,072-dim cross-covariance far better than they
  determine a full rotation).

The jump `21.88% → 64.65% (r=64) → 67.77% (r=256)` is the signature of exactly
this: a heavy-headed singular spectrum where the top ~64–256 directions carry
most of the transportable signal, and the orthogonal constraint — not sample
size — is the binding limitation at 21.88%.

### T3 — Invert the failure: falsifiable predictions

1. The fitted ridge map's singular values should be strongly non-unit (anisotropy
   directly measurable from `results/dory.json` fit residuals / seam hashes).
   **Not directly reported** — a gap in the package; the fit block stores only
   `scale` and `ridge` per split.
2. Monotone diminishing returns in rank: ridge64 → ridge256 gains only +3.1 pp
   (64.65 → 67.77) while identity → ridge64 gains +59 pp — consistent with a
   heavy head and a long tail. **Confirmed by the recorded numbers.**
3. If anisotropy were irrelevant, a rank-256 *orthogonal-constrained* fit on the
   top-256 subspace should match ridge256. **Not tested** — this is the clean
   discriminating experiment between "subspace transport" and "anisotropic
   scaling" as the dominant term.
4. KL and PPL should improve jointly with Top-1 if the map truly transports
   state (not just argmax): 6.346 → 0.425 nats and 8094 → 16.35 PPL. **Confirmed.**

### T4 — Obstruction on the stated class / bedrock verdict

- **TRUE_BEDROCK:** `O(d) ⊊ GL(d)`; an orthogonal Procrustes fit cannot represent
  anisotropic inter-loop transport, and the recorded 21.88% vs 67.77% gap is
  direct evidence the loop-to-loop map is not near-orthogonal on the
  readout-relevant subspace. The rank-monotonicity (prediction 2) and the joint
  KL/PPL/Top-1 improvement (prediction 4) both hold in the raw data.
- **FALSE_BEDROCK_SUSPECT:** "the loops perform subspace transport" as a
  *dynamical* claim about Dory's recurrence. The package fits a static map per
  seam and explicitly excludes prefix feedback and repeated output layers; a
  live mixed-exit implementation could behave differently. Also untested:
  prediction 3 (orthogonal-on-subspace control) and the singular spectrum
  (prediction 1). Any claim that the 67.77% transfers to closed-loop generation
  would be false bedrock on the stated evidence.

---

## Surprise 3 — Equilibrium Arm B certifies `30.81%` step savings with zero `K=8` blowup (vs `499.9` PPL in Arm A) yet *slows* decode `-4.09%` at pass 2, while Spherical Arm C *speeds up* `+3.66%` at pass 3

### Observed (re-verified from `results/loops-{A,B,C}.json`)

| Arm | test4 / test8 PPL | Certified (flips / mean loops / saved) | Decode median fixed → adaptive | Exit fraction |
| --- | --- | --- | --- | --- |
| A | 146.669 / **499.919** | 0 / 4.0000 / 0.000% | n/a | n/a |
| B | 151.516 / 151.511 | 0 / 2.7676 / **30.811%** | 2392.56 → 2294.74 tok/s (**−4.09%**) | 386/1024 after pass 2 |
| C | 153.453 / 153.454 | 0 / 2.9062 / **27.344%** | 2137.42 → 2215.63 tok/s (**+3.66%**, pass-3 check) | 844/1024 after pass 3 |

All 1,024 generated tokens matched the fixed-depth reference in every adaptive
run (identical output SHA-256 across fixed/adaptive pairs). Arm A already
contracted on average (mean ratios 0.64/0.75/0.79 < 1) yet blew up at pass 8;
B and C enforce per-step ratio ≤ 0.1 and eliminate the blowup (test8 ≈ test4).

### T1 — Isolate the claimed limitation

"Certified 30.811%" counts recurrent *steps saved on 512-position exit traces*
under a zero-flip bound — a per-position analysis. The decode columns measure
*autoregressive generation* where each early check costs a vocabulary-head
(`lm_head`) logit evaluation **plus a host decision** on *every* token, and the
adaptive graph conditionally launches the remaining passes. The certificate and
the wall-clock measurement are different objects; the receipt states both
without conflating them ("B saves certified steps but slows decode by 4.09%").

### T2 — Strip labels: the cost-accounting identity

For a check placed after pass `k` with exit fraction `e` and per-check overhead
`c` (in pass-equivalents, including `lm_head` + host round-trip):

```
net passes saved per token = e × (4 − k) − c
```

- Arm B, check after pass 2: `e = 386/1024 = 0.377`, so gross saving
  `0.377 × 2 = 0.754` passes/token. Measured net is **negative** (−4.09%), so
  the data imply `c > 0.754` pass-equivalents for the pass-2 check path.
- Arm C, check after pass 3: `e = 844/1024 = 0.824`, gross saving
  `0.824 × 1 = 0.824` passes/token. Measured net is **positive** (+3.66%), so
  `c < 0.824` for the pass-3 check path.

The two bounds are mutually consistent for a check cost `c ≈ 0.75–0.82`
pass-equivalents — i.e. the `lm_head` projection (384 × 8,192 ≈ 3.1M MACs vs
~8.1M parameters per recurrent block) plus the host decision/conditional-launch
round-trip costs roughly as much as the recurrent work it saves at these exit
fractions. The sign of the intervention is decided by `e × (4−k)` vs `c`, not by
the certified percentage. Later checks settle more (larger margin relative to
the remaining-movement bound `d × Σ 0.1^j`), which is why `e` jumps 0.377 →
0.824 between pass 2 and pass 3.

### T3 — Invert the failure: falsifiable predictions

1. Moving the check later raises the exit fraction. **Confirmed**: 386/1024
   (pass 2) → 844/1024 (pass 3) on the same Arm C weights.
2. The slowdown should scale with check overhead, not with certified savings:
   Arm B has *higher* certified savings (30.81% vs 27.34%) and *worse* decode.
   **Confirmed** — the two orderings are inverted, exactly as the identity
   predicts when `c` dominates.
3. Removing the `lm_head` from the check (a hidden-state-only contraction
   certificate) should flip Arm B's sign. **Not tested** — this is the
   motivating buildable unlock.
4. Token identity must be preserved (the certificate is only useful if exits are
   exact). **Confirmed**: 1024/1024 match in every adaptive run.

### T4 — Obstruction on the stated class / bedrock verdict

- **TRUE_BEDROCK:** the accounting identity `net = e × (4−k) − c` plus the
  measured exit fractions and medians; the inversion "higher certified savings →
  slower decode" is arithmetically forced once `c ≳ 0.75` pass-equivalents, and
  the package's own numbers pin `c` into a narrow consistent interval.
- **FALSE_BEDROCK_SUSPECT:** any reading of "30.81% certified savings" as a
  wall-clock or energy saving. The receipt and BENCHMARK.md both refuse this
  reading explicitly. Also suspect: generalizing the sign of the decode effect
  beyond this 8.1M-parameter toy (width 384, 6 heads, 8,192-token BPE) — the
  `lm_head`-to-block cost ratio is architecture-dependent, so `c` must be
  re-measured per target model. Single seed, bundled interventions (stated).

### Future-back inversion & concrete unlocks (all three surprises)

1. **Kill obvious bad default:** never report certified step-savings % as
   decode speedup; always co-report the check-cost accounting
   (`e × (4−k) − c`) with measured exit fractions.
2. **Buildable unlock 1 (zero-`lm_head` certificates):** derive exit bounds from
   hidden-state geometry alone (row-norm / margin proxies in state space)
   so the per-token check costs `O(d)` instead of `O(d·V)` plus host sync —
   directly targets the `c ≈ 0.8` pass-equivalent overhead isolated in
   Surprise 3.
3. **Buildable unlock 2 (temperature control):** run the τ-scaled-teacher
   control from Surprise 1 T3.3 to separate "damping helps overconfident
   teachers" from "NF4's noise shape helps" before any regularization claim.
4. **Buildable unlock 3 (orthogonal-on-subspace control):** run Surprise 2 T3.3
   to decompose the ridge256 gain into subspace transport vs anisotropic
   scaling, and publish the fitted singular spectrum.
5. **Buildable unlock 4:** evaluate Gemma quant arms on instruction-style
   (in-distribution) text to bound the domain-dependence of the PPL inversion.

---

## Sieve summary

| Surprise | T1 | T2 | T3 | T4 verdict |
| --- | --- | --- | --- | --- |
| 1. Quantized < teacher on raw PPL; fidelity/PPL split | Different functionals, OOD raw-text eval of an instruct model | Exact identity: `CE(Q)−CE(T) = KL(T\|\|Q) + shift-covariance`; overconfidence damping candidate | 2 of 4 predictions confirmed in-package; temperature + in-distribution controls missing | Identity TRUE_BEDROCK; causal "regularization" claim FALSE_BEDROCK_SUSPECT |
| 2. ridge256 67.77% vs orthogonal 21.88% | Static per-seam map, prefix effects excluded, underdetermined full rotation | `O(d) ⊊ GL(d)`; heavy-headed cross-covariance spectrum + subspace transport | Rank monotonicity and joint KL/PPL/Top-1 gains confirmed; spectrum and orthogonal-subspace control missing | Non-orthogonality of inter-loop map TRUE_BEDROCK; dynamical "subspace transport" claim FALSE_BEDROCK_SUSPECT |
| 3. Certified savings vs decode sign inversion | Steps-saved certificate ≠ wall-clock decode | `net = e × (4−k) − c`; data pin `c ≈ 0.75–0.82` pass-equivalents | Exit-fraction rise 386→844 and savings/speed ordering inversion both confirmed | Accounting identity TRUE_BEDROCK; "certified % = speedup" FALSE_BEDROCK (refuted in-package) |
