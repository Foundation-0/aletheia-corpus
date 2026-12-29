# SOP-27 Why-Peel — GPU Strike 22 (Dory-2.0-4B, KEEP_V1)

Verdict under peel: [decision.json](deliverable/results/decision.json) `BEST=J85, verdict=KEEP_V1`; J85 vs v1 KL-change pp `-2.10410/-6.28220/-2.19748`, wins `7/24`. The identical local pass-2 that won `+5.6062/+4.1693/+4.4760/+6.0311pp, 51/56` on LFM3 ([strike20 report](../gpu_strike20_gauss_seidel_deconv/ASTRA_GPU_STRIKE20_REPORT.md)) lost on every Dory split.

## Peel 1 — Local MSE ↓, accumulated drift ↑: the compensation term was deleted

**Exact equations.** Pass-1 (Dory v1, strike16) solves, per non-output projection, `min_d ||Z_s·d − (W_f·X_t − ŷ_s)||` where `Z_s` is built on **student** inputs `X_s` but the target uses **teacher** inputs `X_t`: `x,tx = inputs(False), inputs(True)` then `target = F.linear(tx, w)` ([sweep.py:50-55](../gpu_strike16_balanced_release/deliverable/sweep.py)). For the output projection the target is stronger still — full layer-level cancellation, `target = teacher_out − X_s^in` ([sweep.py:72-76](../gpu_strike16_balanced_release/deliverable/sweep.py)), i.e. `W_q·X_s + X_s^in ≈ Y_t^layer`. The v1 arm used in strike22 descends from this fit ([cascade.py:362-375](../gpu_strike16_balanced_release/deliverable/cascade.py), `M+NormFold`).

Split the pass-1 normal equations: `(Z_sᵀZ_s+λ)d = Z_sᵀ(W_f·X_s − ŷ_s) + Z_sᵀ·W_f·(X_t − X_s)`. Term 2 is **drift compensation**: scales are rotated to cancel upstream error `δX = X_t − X_s`. Strike22 pass-2 kept the Gram `Z_sᵀZ_s` but replaced the target with the sole local one, `W_f·X_s` ([PROTOCOL.md:19](deliverable/PROTOCOL.md)), so `d₂` solves only term 1 against a residual `e = W_f·X_s − ŷ_v1` that already contains `−compensation`, and therefore **actively subtracts it**. Accumulated error is `ŷ − W_f·X_t = [ŷ − W_f·X_s] + W_f·(X_s − X_t)`; local fitting minimizes bracket 1 and leaves bracket 2 uncancelled.

**Numbers** ([drift.json](deliverable/results/drift.json) summary; [report:74-78](ASTRA_GPU_STRIKE22_REPORT.md)): J85 local SSE gain vs v1 — MLP `24.74/22.29/22.28%`, full-attn `18.17/16.59/15.68%`, GDP `10.98/10.24/9.95%`, all physical layers won (`23/23, 6/6, 23/23`) — yet accumulated drift rose in **every** family, e.g. Wiki full-attn `11.32→12.18%`, MLP `11.67→12.20%`, GDP `11.07→11.44%` (GSM: `12.75→13.97%, 12.92→13.79%, 12.39→13.11%`). The report itself names this candidate cause ([report:84](ASTRA_GPU_STRIKE22_REPORT.md)) but does not isolate it; the code above does.

**Why LFM3 differed — target form alone is not sufficient.** LFM3 v1 was *also* drift-canceling in form: teacher targets captured on a purely teacher-marched state ([factorial.py:18,28-37](../gpu_strike18_lfm3_deconv/deliverable/factorial.py)) fitted on student inputs ([factorial.py:70-72](../gpu_strike18_lfm3_deconv/deliverable/factorial.py)), and its strike20/21 pass-2 also switched to local `y = F.linear(x_student, W_f)` ([sequential.py:110-116](../gpu_strike20_gauss_seidel_deconv/deliverable/sequential.py)). So "Dory v1 already canceled drift" is true but cannot alone explain the sign flip. Two magnitude confounds separate the strikes: (a) Dory carries `11–19%` RMS drift (shared-GDP v1 drift `14.91/17.39/14.82%` vs outer-GDP `7.55/7.82/7.22%`), so `‖W_f·δX‖` is large and structured; LFM3 is single-pass per layer. (b) Strike22 starts from **v1 incl. fitted norm** (`retaining its norm`, [PROTOCOL.md:28](deliverable/PROTOCOL.md)); LFM3 pass-2 started from **S1 (scales only, norm at A)**, whose KL was worse than v1 (`0.10323 vs 0.10119` Wiki2K, strike21 table) — local scales had norm-error headroom to absorb. GDP recurrence (4 visits to layers 14–37, [sweep.py:118-132](../gpu_strike16_balanced_release/deliverable/sweep.py)) amplifies δX persistence but is **not** the sole cause: full-attention (no recurrence) drift rose *most* (`+0.86/+1.22/+1.00pp`).

## Peel 2 — PPL ↓ on 3/3 while KL ↑ on 3/3: realized-token gain ≠ teacher gain

Identity: `ΔCE(data,q) = ΔKL(p_t‖q) − E_{data−t}[log(q₂/q₁)]`. J85−v1 ([decision.json](deliverable/results/decision.json), [parity.json](deliverable/results/parity.json), [arms.json](deliverable/results/arms.json)):

| Split | ΔNLL (nats) | ΔKL | residual `ΔNLL−ΔKL` | Δentropy | ΔTop-1pp |
|---|---|---|---|---|---|
| Wiki2K | −0.018068 | +0.001093 | −0.019161 | +0.03325 (2.4554→2.4886) | −0.49 |
| GSM8K | −0.006681 | +0.002477 | −0.009158 | +0.01437 (1.2132→1.2275) | +0.15 |
| ARC-C | −0.001624 | +0.000699 | −0.002323 | +0.02843 (1.7908→1.8193) | +0.10 |

J85 **flattens** the distribution further from BF16 (entropy BF16 `2.3664/1.1701/1.7277` < v1 < J85; logit RMS/stdev fall on Wiki/ARC), which mechanically raises `KL(p_t‖q)` against the sharper teacher. But realized data tokens are not teacher samples: on both OOD splits the teacher itself has *worse* CE than the quantizer (BF16 PPL `5.2102 > A 5.1309` GSM; `9.3638 > 9.3441` ARC; only Wiki reverses, `20.5191 < 21.0163`). Flattening shifts mass onto tokens the teacher underweights but data realizes, so `E_data[log q]` gains `0.0023–0.0192` nats more than `E_t[log q]` — hence PPL `20.95→20.58, 5.13→5.10, 9.25→9.24` and Top-1 gains on GSM/ARC despite KL regression. `R` falling (`4.05/3.48/5.28 → 3.04/3.06/3.92`) is not evidence of fidelity: `R` prices distance from A along the fitted direction ([report:32](ASTRA_GPU_STRIKE22_REPORT.md)), and M2's `R` actually rose on GSM/ARC (`3.97, 5.52`).

## Peel 3 — T1–T4 false-bedrock sieve

| Test | Claim from LFM3 strikes 20/21 | Strike-22 result |
|---|---|---|
| T1 Transfer | "Local student-covariance pass-2 is universal" | **FALSE BEDROCK** — same arms (`J85/J90/M2/G90/G100`) regress KL on 3/3 splits, 7/24 wins |
| T1 Confound | "GS order is the active ingredient" | **FALSE** — Jacobi beat GS at matched γ on Dory ([report:84](ASTRA_GPU_STRIKE22_REPORT.md)); order was already split-noise on LFM3 |
| T2 Metric | "Local SSE ↓ ⇒ KL ↓" | **FALSE BEDROCK** — SSE gains `10–25%` in every family with drift ↑ in every family |
| T2 Metric | "PPL ↓ ⇒ better model; R ↓ ⇒ better" | **FALSE BEDROCK** — PPL 3/3 wins with KL 3/3 losses; R ↓ while KL ↑ |
| T3 Selection | "γ=0.85–0.90 damping rescues pass-2" | **FALSE BEDROCK** — damage monotonic in γ (`M2` pp `−5.66/−12.02/−7.91` < `J90` < `J85`); γ→0 only recovers v1 |
| T4 Mechanism | "Recurrence amplification alone explains it" | **FALSIFIED as sole cause** — non-recurrent full-attention drift rose most |
| T4 Survives | "Pass-1 target form (teacher vs local) controls pass-2 sign" | **SURVIVES, unisolated** — consistent with all code/numbers above; needs the Peel-4 arm |

## Peel 4 — Architectural law, Gemma-4 prediction, 1-arm fix

**Law (falsifiable).** Sign of local pass-2 `ΔKL` = sign(`local deconvolution gain − ‖compensation removed‖²`), where compensation `= (Z_sᵀZ_s)⁻¹Z_sᵀW_f(X_t−X_s)` is large iff pass-1 used a drift-canceling/residual target **and** accumulated drift is large/structured **and** the start point is already norm-optimal. LFM3: moderate single-pass drift + S1 (no-norm) start ⇒ gain wins. Dory: `11–19%` drift + residual-target output fit + norm-fitted v1 + 4-visit loop ⇒ compensation wins. **Gemma-4 (strike23):** pure softmax attention, no recurrence ⇒ predict local pass-2 behaves like LFM3 (modest win, γ≈0.9) **except** layers 24–41 sharing layer-22/23 KV (18× reuse ≈ Dory's loop): predict their drift rises under local refit while layers 0–23 improve; if shared-KV layers improve equally, the reuse clause is falsified.

**Exact 1-arm fix for Dory (pre-register this, nothing else):** `DC1` — Jacobi γ=1.0 from v1 (norm retained), same 12-penalty grid and 25% clip, but target `W_f·X_t` with `X_t` captured on the teacher march (strike16 method, [sweep.py:41-55](../gpu_strike16_balanced_release/deliverable/sweep.py)) and, for output projections, residual target `teacher_out − X_s^in` ([sweep.py:72-76](../gpu_strike16_balanced_release/deliverable/sweep.py)); inputs remain student `X_s`. Predictions: KL beats v1 by ≥2pp on ≥2 splits, drift falls in all families, local-SSE gain < J85's. Kill criteria: if DC1 also regresses KL while local SSE falls, the compensation law is falsified and the norm-start/GDP-state confounds own the effect. `γ<0.5` shrinkage is **rejected** as the test arm: γ-monotonicity predicts it interpolates to v1, testing nothing.
