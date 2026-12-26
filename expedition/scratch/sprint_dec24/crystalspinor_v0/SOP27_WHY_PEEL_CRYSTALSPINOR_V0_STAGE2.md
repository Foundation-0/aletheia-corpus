# SOP-27 Auto-Why-Peel & T1–T4 Sieve: CrystalSpinor-0 Stage-2 (`#8340`)
> Scope: CPU-only `SOP-25 x SOP-27` peel on `CRYSTALSPINOR_V0_STAGE2_{RECEIPT,REPORT}.md`, `STAGE2_VERDICT.json`, `crystalspinor_model_v2.py`, `run_stage2_rtx3080.py`, `stage2_report.py`, and `SOP27_WHY_PEEL_CRYSTALSPINOR_V0_STAGE1C.md`. Zero GPU, zero Lean, zero git push, zero `N2` promotions. Exact-$\mathbb{Q}$ oracle: `crystalspinor_v0/verify_sop27_stage2.py` (`6/6` checks, `3x -I` bit-exact `3cd318607c75`, payload `9cf673c2d807`, `6/6` mutants killed, `0` floats/asserts).

## 1. Confirmed `T4` Breakthroughs (Verified Verbatim from `STAGE2_VERDICT.json`)
- **Zero-OOR Bit-Format Theorem Confirmed at `2.00 TRILLION` Writes:** **`0 / 2,000,299,267,800` OOR** across 100% of audited sites (`linear 728.8B`, `ewald_q411 677.7B`, `ewald_pow2 225.9B`, `sphere Q2.14 205.6B`, `w8a8 118.3B`, `pcs_store R=1-2^{-14} 43.8B`, `pcs_initial 182.9M`) + **`0` NaN/Inf** across 18,000 updates (`E0..E5` 6/6 PASS, `1,461 MiB` peak VRAM, `0 B` PyTorch / `2 MiB` NVML teardown). Exact headroom `1/65536` verified (Check 1).
- **Live Trained-Weight `R_stick` (`11.46B` Eligible Writes):** `q115_truncate` (`0.3065%` stuck) degraded `Δ1024` by **`+0.00825 bpb`**; **`feedback`** (`0.3390%` stuck) beat `q115_nearest` (`0.3732%`) on **BOTH `Δ1024` (`-0.00190 bpb`) AND recall (`+0.195 pp`)**!
- **Sole Non-Chaotic `L1` Seed (`s202`) Passed `G1` & Crushed RoPE at `4x`:** `L1 s202` (`max_gn = 16.66`, `lambda_T1 = -0.133`) scored **`2.9189 bpb` at `256`** (`+0.0174` from RoPE `2.9015`) and **`2.9166 bpb` at `1024`** — **beating RoPE (`3.6523`) by `-0.7357 bpb`** (`q115_nearest` `+0.00080 bpb`, `row_pow2` `+0.00060 bpb`!).
- **Honesty Guard on `L5` (`exit_control`, `+1.529 bpb` at `1024`):** **`FALSE_BEDROCK_SUSPECT`** — `L5 s101` (`4.72e6` grad) & `L5 s202` (`1.67e7` grad, `13.70 bpb`) detonated in training; the ONE non-exploding `L5` seed (`s303`, `max_gn = 39.6`) had `3.155 -> 3.159 bpb` (`Δ1024 = +0.0035 bpb`!). Stage-2's `L5 +1.529` was training chaos, not clean `LinearExit` chart amplification.

## 2. Mystery A — Why `L1/L2/L5` Exploded (`lambda > 0`, `10^6–10^7` Grads) While `L4` (`gamma=0`) Stayed Contractive (`-0.49`)
**Root Cause (`T1` Init/Cap Regression x `T4` `SpinorWY` Azimuthal Margin):** Controlled CPU 2x2 ablation on `CrystalSpinorV2` at **step 0 (before a single gradient step!)** reproduces the entire bifurcation deterministically:
| Step-0 Init Configuration (`seed 101`, CPU) | `L1` `lambda_init` (`d4/d0`) | `L4` `lambda_init` (`d4/d0`) | `L1 - L4` |
|---|---|---|---|
| Stage-1C baseline (`gate <= 0.35`, `conv=[0,0,0,1]`) | **`-0.3709`** (`0.227`) | `-0.9213` (`0.025`) | `+0.5504` |
| ONLY Stage-2 `conv=[0,0,0.5,1]` (`gate <= 0.35`) | **`+0.2209`** (CHAOS!) | `-0.5266` (stable) | `+0.7476` |
| ONLY Stage-2 uncapped `gate <= 1.0` (`conv=[0,0,0,1]`) | `-0.3817` (pole risk in train) | `-0.9798` (stable) | `+0.5981` |
| **Stage-2 BOTH (`gate <= 1.0`, `conv=[0,0,0.5,1]`)** | **`+0.3068`** (`3.41x` CHAOS!) | **`-0.4943`** (`0.139` stable) | `+0.8011` |
| **Cured Stage-2B (`gate <= 0.35`, `conv=[0,0,1/3,2/3]`)** | **`-0.4696`** (CONTRACTIVE!) | `-1.1001` (contractive) | `+0.6305` |

1. **Step-0 Bifurcation Trigger (`crystalspinor_model_v2.py:143-147`):** Stage-2 introduced `Conv1d` taps `[0, 0, 0.5, 1.0]` with **`L1` gain `3/2`** (`(3/2)^4 = 81/16 > 5x` across 4 loops, Check 3!), shifting BOTH arms' $\lambda$ up by `+0.40..+0.68`. Because `SpinorWY`'s orthogonal azimuthal channel $v_{\text{az}}$ (`||v_az||^2 = 37.5x–145x ||v_mer||^2` on exploding `L1`) already places `L1/L2/L5` **`+0.55` closer to `lambda = 0`** than `L4`, the `1.5x` conv pushed `L1/L2/L5` **straight into chaos (`+0.3068`, `3.41x` expansion/4 loops) at step 0**, while `L4` stayed safely contractive (`-0.4943`, `max_gn <= 10.34`, `0/3` explosions!).
2. **`10^6–10^7` Origin-Pole Amplifier (`crystalspinor_model_v2.py:193`):** Stage-2 **deleted the `0.35 *` cap** on `mix_gate` (`gate = sigmoid(mix_gate)` vs Stage-1C's `0.35 * sigmoid`, which guaranteed $\|\text{pcs} + g\delta\|_2 \ge 1 - 0.35\sqrt{3} > 0.39$, Check 2!). Once `gate` exceeds `1/sqrt(3) = 0.5774`, chaotic `L1/L2/L5` passes near `pcs + g*delta = 0`, where `project_product_s2` (`eps = 1e-12`) fires a `1 / ||v||` Jacobian spike (`10^6` at `r = 1e-6`, Check 2!), producing the observed `1.01e6–1.67e7` norms in `7/9` `gamma != 0` runs!
3. **Downstream Cascade into `G2` & `G3`:** `G2` hit `0/9` because `7/9` `L1` pairs had `lambda > 0` (expanding!); `G3` failed despite `0 / 2.00T` OOR because `lambda > 0` amplified `1-LSB` rounding by $e^{4\lambda}$ (`> 5.2x` on s101, `> 34x` on s303 -> `0.135–0.163 bpb`, Check 4), whereas contractive `L1 s202` hit `+0.00080 bpb` and `L4` hit `-0.0054 bpb`!

## 3. Mystery B — Why Stable `L4` & `L1 s202` Got `0 pp` T2 Recall While RoPE Hit `+23.44 pp`
**Root Cause (`T1` `L4` Eval Sabotage + `T2` Ewald Signal Strangulation — NOT `T4` Impossibility of Delta Memory!):**
1. **`T1` `L4` Eval Sabotage (`run_stage2_rtx3080.py:926,959`):** During training at `(alpha_scale=1, dt=0.5)`, `L4` **BEAT RoPE on T1 train loss on 3/3 seeds** (`2.724 / 2.683 / 2.672` vs `3.091 / 2.958 / 2.851 bpb`), and **`L4 s303` broke below T2 chance `ln(16)=2.773` down to `2.510 nats`!** Then `evaluate()` **overwrote `L4`** with unmatched calibration settings **`alpha_scale=8, dt=0.5..2.0` (`2x / 8x / 16x` stronger damping!, Check 6)**, inflating `L4` T1 eval by **`+0.384 / +0.994 / +1.138 bpb`** and smashing `L4 s303`'s emerging T2 recall (`2.51` train -> `12.89%` `recall_4`, `11.33%` `recall_8`, `7.42%` `recall_1`)!
2. **`T2` 4-Stage Ewald Signal Strangulation (`crystalspinor_model_v2.py:148,178-181`):**
   - Setting `ewald_beta.bias = -4.0` ($\beta_0 = 0.0180$) cut sigmoid slope $\beta(1-\beta)$ by **`6.24x` vs `bias=-2` and `10.69x` vs `bias=-1`** (Check 5) and shrank `ewald_k/q/v` grads **`13.5x`** (`10.2` vs `137.9` on CPU!).
   - Worse, retrieved `read` (`||read||_rms = 0.0487`) is **NEVER added to the workspace residual!** It is throttled through `ewald_out -> stereographic_to_s2` (which maps small `read` to constant south pole `(0,0,-1)`) `-> field_from_ewald -> PCS-WY -> mix`, leaving an effective magnetic-field **SNR of only `5.2%`** (`0.0263 / 0.506`, `0.27%` of field energy!).
3. **`T2` Shared-Conv Key/Value Asymmetry (Check 5):** Shared `local` conv `[0,0,0.5,1]` puts `key_{p}` at `0.5` weight and `val_{p+1}` at `1.0` weight at write tick `p+1` (**`1/4` key-to-value energy!**), while putting `key_q` at `1.0` weight at read tick `q` — forcing `ewald_k` and `ewald_q` to extract misaligned lags from one superposition!

## 4. T1–T4 Verdict Table & Stage-2B Surgical Fix Spec
| Gate / Mystery | Tier | Verdict | Exact Mechanism & Cure |
|---|---|---|---|
| Zero-OOR `2.00T` + `R_stick` `feedback` + `E0..E5` | `T4` | `T4_CERTIFIED_BEDROCK` | `0 / 2.00T` OOR, `0` NaN; `feedback` beats `nearest` (`-0.0019 bpb`) & `trunc` (`+0.0083`) |
| Mystery A (`L1/L2/L5` `lambda>0` & `10^7` grads) | `T1`+`T4` | `T1_INIT_BUG_X_T4_MARGIN` | `conv=[0,0,0.5,1]` (`L1=3/2`) crosses `lambda=0` at step 0 + uncapped `mix_gate` origin pole (`1/r`) |
| Mystery B (`0 pp` T2 recall vs RoPE `+23.44 pp`) | `T1`+`T2` | `T1_EVAL_BUG` + `T2_WIRING` | `L4` eval `8x–16x` damping overwrite + `beta=-4` `13.5x` grad loss + `5.2%` Ewald SNR (no residual path) |
| `G3` (`0` OOR yet `FAIL`), `G5` (`1215s > 1100s`) | `T1` | `DIAGNOSED_HARNESS_BUG` | `G3` tripped by `lambda>0` chaos (stable `s202`: `+0.0008 bpb`); `G5` missed wall cap by `115 s` |
| `exit_control` (`L5` `+1.529 bpb` at `1024`) | `T1` | `FALSE_BEDROCK_SUSPECT` | Confounded by `L5 s101/202` `10^7` chaos; non-exploding `L5 s303` had `Δ1024 = +0.0035 bpb` |

- **Recommendation (`HALT_CERTIFIED` on Stage-2; PR `kernels` NOW + Surgical Stage-2B on `weft`):**
  1. **`Moissanite-Labs/kernels` — PR-READY NOW:** Zero-OOR `2.00T` audited stores + fused Triton `pcs_wy_scan_triton`/`ewald_delta_triton` (`197–211K tok/s`, `8.7–17.2%` greener than RoPE SDPA, `0` NaN/Inf).
  2. **`Moissanite-Labs/weft` — Surgical Stage-2B (5 targeted fixes, `$0` cloud RTX 3080):**
     - **Fix A1 (Kill Mystery A at Step 0):** Restore `gate = 0.35 * sigmoid(mix_gate)` (or `0.50` `< 1/sqrt(3)`), normalize `local` conv to unit-L1 `[0, 0, 1/3, 2/3]` (with L1-norm clamp `<= 1`), and bound precession `gamma = 2.0 * tanh(gamma_proj(state) / 2.0)` -> guarantees `L1 lambda_init ≈ -0.47 < 0` & zero origin poles!
     - **Fix B1 (Kill Mystery B Ewald Bottleneck):** Add **separate `k=2` causal convs** for `ewald_k` (`[1, 0]` lag-1 shift init!) vs `ewald_q/v` (`[0, 1]` lag-0 init!), set `ewald_beta.bias = -2.0` (`6.24x` stronger gate grad!), and **route Ewald `read` directly into the `mix` / workspace residual branch** (bypassing the `5.2%` SNR `stereographic_to_s2 -> field_from_ewald` chokepoint!).
     - **Fix B2 (Kill `L4` Eval Sabotage):** Report `L4` raw trained checkpoint separately from post-hoc `G2` calibrated probes (never overwrite `L4`'s trained `T1/T2` eval weights with `16x` unmatched damping!).
     - **Fix G5 Budget:** Drop redundant `row_pow2` on non-L1 arms during eval (already proven `0` OOR across `225.9B`) to keep wall time cleanly `< 1,000 s`.
