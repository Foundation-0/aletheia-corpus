# LPI-239 Tidepool v2.4 Surgical AVX-512 Build, Eq. 10 Gradient Audit & Interleaved 30s Pilot (`vibe/mistral-5-0-flash`)

## Strict Hygiene, H4 & Air-Gap Rules
- **ZERO em dashes (`—`)** anywhere in C++ comments, reports, or receipts!
- **STRICT AIR-GAP:** Work strictly in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/` (stage binary/weights outputs strictly inside `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v24_pilot/`!). **WEIGHTS=0** inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`! NEVER read or touch `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]/` or `[REDACTED_SECRET:private_org_ref]/`.
- **NO BARE ASSERTS** in Python scripts, **ZERO `sili-`** prefixes.
- **HOST RESOURCE GUARD (`K-06`):** Wrap ONLY the timed pilot arm invocations with `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --timeout-seconds 300 -- ...`. Do NOT wrap build/self-test commands.

## Context to Read First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_LPI239_TIDEPOOL_V23_PILOT.md` (full `V4-1..V4-5` exact spec and line numbers!)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_SOP27_PEEL_TIDEPOOL_V23.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi257_math_phys_ml_portals/RECEIPT_LPI257B.md` (specifically `arXiv:2603.10145v2` Eq. 10 `ker(W^T)` gradient retention ratio `R_ret` diagnostic and `chorus-grad` sparse-channel / Sigsoftmax notes!)
4. Relevant files in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/` (`pressure.hpp`, `model.hpp`, `experiment.hpp`, `certificate.hpp`, `codecs.hpp`, `diagnostics_v21.hpp`).

## Exact Surgical Mission (`Tidepool v2.4` — All 5 Peel Fixes + Eq. 10 Diagnostic)
Implement the exact 5 surgical upgrades proved in `SOP27_WHY_PEEL_LPI239_TIDEPOOL_V23_PILOT.md` cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/`:
1. **`V4-1` (G1 Breakthrough — AVX-512 Site-Major Pressure Solver, `pressure.hpp:79-82,14-31,105-115`):**
   - Pressure solver was `63.94%` of forward+backward wall (`17.115s` of `26.766s`) at ONLY `4.77%` of flops!
   - Vectorize the Gram matrix accumulation, factorization, and backward `hs` pass in site-major AVX-512 (`-O3 -march=native` / explicit `_mm512_*` intrinsics with scalar fallback + exact numerical parity self-test `< 1e-6`!).
   - Target: **`>= 2.0x` solver speedup**, pushing per-site wall `<= 38.8 us`, **`G1 >= 1.05x` AR**, and lifting 30s updates from `573 -> ~800+`!
2. **`V4-2` (G5 Breakthrough — Hoisted 8-Lane SIMD Cert + Integer Bit-Op `nextafter`, `model.hpp:386-401`):**
   - Hoist per-certificate thresholds out of the inner loop, vectorize the comparison across 8 lanes with SIMD, and replace scalar `std::nextafter` calls with exact IEEE-754 integer bit-ops (`memcpy`/`bit_cast` +/- 1 ULP, verified exact bit-for-bit against `std::nextafter` in self-tests for all normal/zero/subnormal edges!).
   - Target: **cut cert residual `C` from `46.85 ms` down to `<= 6.0 ms`**, pushing **`G5 >= 1.10x`** with **`0` flips** and **`0` bound violations**!
3. **`V4-3` (Restore Revealed-Prefix Training Lanes, `experiment.hpp:122-129`):**
   - Restore revealed-prefix training lanes cleanly without breaking any `G3`/`G4`/`G6` invariants.
4. **`V4-4` (`K=4` Noise-Draw Probability Averaging at Eval, `experiment.hpp:627-637`):**
   - Implement `K=4` noise-draw probability averaging of hidden init at eval (deterministic seeded draws), targeting `val BPB <= 4.7501` (and preserving single-draw diagnostic reporting alongside `K=4` so comparisons with `v2.3` are 100% apples-to-apples!).
5. **`V4-5` (Learned Per-Site Pressure Weights `w[i]`, `model.hpp:423` + `Eq. 10` `R_ret` Gradient Retention Diagnostic):**
   - Add learned per-site pressure weights `w[i]` (keeping total parameter budget cleanly audited and logged; maintain `G4` `W4 KL <= 0.004727` and `prior_max_w4_logit_delta == 0.0`!).
   - Add a lightweight read-only diagnostic logging the **`arXiv:2603.10145v2` Eq. 10 gradient-retention fraction `R_ret = ||P_{im(W)} g||^2 / ||g||^2`** through the fixed `GF(16)` readout (`codecs.hpp:30-37`) so we have the exact measured number for how much gradient norm the certification-locked readout annihilates!

## Execution & Interleaved Controlled Pilot (Zero Load Contamination!)
1. Build `tidepool_v24_final` inside `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v24_pilot/` (ZERO binaries or weights inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` or `expedition/`!).
2. Run ALL self-tests (including new exact AVX-512 solver parity tests and bit-exact `nextafter` tests!) and `16/16` W4 parity. Must be 100% PASS!
3. Run the guarded 30s/arm pilot (`seed=23901`, `4` pinned threads via `taskset -c 0-3`) using **interleaved micro-runs or logged-loadavg paired runs** (recording `/proc/loadavg` immediately before and after EACH arm!) across `Final_95`, `AR`, and `MDLM`, plus micro-benchmark timing of the pressure solver (`v2.3` vs `v2.4` speedup factor!) and certificate residual `C` (`ms`).
4. Aggregate exact JSON `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v24_pilot/STAGE3B_TIDEPOOL_RECEIPT_S23901_V24_PILOT.json` (verify 3-mode R4 parity of the aggregator script: `-I -B`, `-I -O -B`, `-I -B -W error`).
5. Evaluate exact kill gates:
   - Helpful residual delta (`prior_only - model`) increases from `+0.541980` to **`>= +0.60`**;
   - `val BPB <= 4.7501` (train-val gap `<= 0.03`);
   - `G1 >= 1.05x` AR;
   - `G3` PASS, `G4` PASS (`W4 KL < 0.004727`), `G6` PASS;
   - `G5 >= 1.10x` with `C <= 6.0 ms`, `0` flips, `0` bound violations;
   - Report exact `Eq. 10 R_ret` fraction and classify clearly: `GO_TO_220S` vs `GO_SPEED_CERT_G2_STRUCTURAL_PIVOT` vs `NO_GO_WITH_NEXT_PEEL`!

## Required Outputs (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`, ZERO em dashes!)
1. Full report: `REPORT_W24_LPI239_TIDEPOOL_V24_PILOT.md`
2. Compact receipt (`<=14L`, `0` em dashes, all 6 gates, exact solver speedup, exact `C` ms, exact helpful residual delta, exact `Eq. 10 R_ret`, loadavg, SHA-256s): `RECEIPT_TIDEPOOL_V24_PILOT.md`
