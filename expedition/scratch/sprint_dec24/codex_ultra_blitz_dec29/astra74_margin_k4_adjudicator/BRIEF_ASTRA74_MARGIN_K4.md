# `ASTRA-74`: Margin-Gated $C_3$ + $K_4$ Pairwise Competing-Edge Adjudicator (`LPI-431` / `kernels#103` Breakthrough Strike)

## Scientific Context & SOP-25 Root-Cause Inheritance
Our verified predecessor study (`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra72_symcancel_adjudicator/`, shipped as `Moissanite-Labs/kernels#112`) established on a live RTX 3080 (`Dory-2.0-4B` / `SmolLM2` frozen backbone, zero retraining, zero extra weight bytes):
- **`KG-1` PASS:** exact $\mathbb{Q}$ residual `0`, `78/78` mutations, `3x R4`.
- **`KG-2` PASS:** `S2-PAIRWISE-ANTISYM` ($K_4$ pairwise antisymmetric contrast) achieved **`72/72` (`100.0%`) isolated** (`36/36` flips, `0` decoys, **`0` order flips**) and `50/72` end-to-end on `DOC-FRAME-72`.
- **`KG-4` PASS:** peak VRAM **exactly `3,178,189,824 B` (`3,030.9 MiB`) across `16K, 64K, 131K, 262K, 524K` (`0 B` growth)**, mean `512K` latency **`116.93 ms`**, scrambled null **`1/648` (`0.15%`)**, NVML `56,275 tok/J` at `512K`.
- **SOP-25 Forensic Diagnosis of `KG-3` Failure (`ASTRA72_GPU_DIAGNOSIS_REPORT.md`):**
  1. **All 22 `S2` misses (`72/72 -> 50/72`) were `isolated_correct_but_upstream_NONE`** — the $K_4$ operator was 100% accurate at the competing key, while unconditional $C_3$ cyclic averaging washed out upstream true `WRITE` hops to `NONBINDING`.
  2. **On `edit_stress` (`1/216` S1, `0/216` FIXED) and `T1-T3` (`193/648` S1, `199/648` FIXED):**
     - `FIXED` over-classified draft/superseded edges as `BINDING_WRITE` (so later non-binding/superseded edges overwrote earlier true writes).
     - Unconditional $C_3$ washed out `345/418` (`82%`) of true `WRITE` edges to `NONBINDING` (`113` chain breaks, `57` retract-clears-final, `45` wrong target).
  3. **On `OOD-58` (`S1-ISO` `276/360` vs `S1-UNBALANCED` `309/360`):** all `49` OOD edge losses had high identity-row margin (`mean 1.393` vs cyclic `0.633`), whereas all `14` OOD gains had low identity-row margin (`0.404` vs cyclic `0.596`).

## Core Hypothesis (Strict Exact-Operator Architecture)
Combine TWO mathematically complementary, zero-retraining, zero-extra-weight operators over the provenance graph:
1. **Operator 1 — Calibration-Selected Margin-Gated $C_3$ Single-Edge Adjudicator (`MGC3`):**
   - For a single edge with identity-row margin $m_{\text{id}} = s_{(1)} - s_{(2)}$ (top-1 minus top-2 logit on the identity-ordered prompt):
     - If $m_{\text{id}} > \tau$, trust the high-confidence identity-row verdict (zero extra forward passes! Prevents cyclic dilution of unambiguous `WRITE` hops).
     - If $m_{\text{id}} \le \tau$, apply exact $C_3$ cyclic symmetry cancellation (eliminating label-order bias strictly in the uncertain regime).
   - **STRICT ANTI-LEAKAGE RULE (Law 3):** Choose $\tau$ strictly from an **independent synthetic / dev calibration set** (NOT by sweeping on the held-out `T1-T3` / `edit_stress` / `OOD-58` / `DOC-FRAME-72` test sets!). Also include a **parameter-free exact-symmetry baseline** (e.g., $\tau = \ln 2$ or exact Shannon/entropy-ratio gate or exact majority-agreement gate) as a preregistered ablation arm!
2. **Operator 2 — Universal $K_4$ Pairwise Antisymmetric Tournament on Competing Same-Key Edges (`K4-COMPETE`):**
   - Whenever a provenance-graph node (key $k$) has $\ge 2$ candidate active edges (whether in `DOC-FRAME-72`, `edit_stress`, `T1-T3`, or `OOD-58`), do NOT rely solely on independent unary edge classification (`FIXED` over-writes; `C3` washes out)!
   - Run the exact **$K_4$ pairwise antisymmetric contrast operator** (which already hit **`72/72` (`100%`) isolated with `0` order flips**!) to decide precedence / binding vs draft / supersede vs retract between competing edges at the same key, preserving exact antisymmetry ($f(e_a, e_b) = -f(e_b, e_a)$ -> **provably `0` order flips**)!
   - **WAIT — FIRST CHECK OFFLINE ON `astra72_symcancel_adjudicator/phase2/`!** Before designing the final GPU arms, inspect `astra72_symcancel_adjudicator/src/symcancel72.py`, `src/run_gpu_bench72.py`, and `ASTRA72_GPU_DIAGNOSIS_REPORT.md` to confirm:
     - Why `FIXED` got `0/216` on `edit_stress` and `199/648` on `T1-T3` (is `edit_stress` primarily a competing-edge precedence problem, a `RETRACT` vs `WRITE` calibration problem, or a multi-hop chain-break problem?).
     - Whether **MGC3 + K4-COMPETE** (plus exact provenance-graph conflict resolution) cleanly solves BOTH `edit_stress` / `T1-T3` AND `DOC-FRAME-72` AND `OOD-58` (`16K..512K`)!

## Execution Plan (Two Sealed Phases — CPU Prep FIRST, Live RTX 3080 Phase 2 ONLY IF CPU Gates Pass)

### Phase 1 — Exact Mathematical Spec, CPU Verification, & Sealed GPU Preregistration (CPU-Only)
1. **Exact $\mathbb{Q}$ Algebra & Invariance Verification (`verify_symcancel74.py`):**
   - Prove and verify over exact `fractions.Fraction` (`0` floats, `0` bare `assert`s, strict fail-closed fixed `EXPECTED_CHECKS` manifest):
     - Exact antisymmetry & order-invariance of `K4-COMPETE` on all $2$-edge and tournament-reduced multi-edge conflicts (exact `0` residual in $\mathbb{Q}$).
     - Exact monotonicity / invariance of `MGC3` under threshold gating + exact fallback to `C3` on ties ($m_{\text{id}} \le \tau$).
     - Full gold-oracle ceiling replay across ALL 5 benchmark families (`T1-T3` 648, `edit_stress` 216, `OOD-58` 360 across `16K..512K`, `DOC-FRAME-72` 72) + matched scrambled null.
     - Offline replay check on `astra72_symcancel_adjudicator/phase2/OUTPUTS.json.gz` (read-only!) verifying our `MGC3` hypothesis strictly as a diagnostic sanity check while locking the test-set-blind $\tau$ (e.g., preregistered theoretical $\tau_0 = \ln 2 \approx 0.6931$ and dev-calibrated $\tau_{\text{cal}}$ on synthetic dev prompts NOT in the test suites).
2. **Mutation Gate (`mutate_symcancel74.py`) & `3x R4` (`run_r4.py`):**
   - `>= 60` structural + completeness-guard mutants (`100%` killed by assigned named check, `0` survivors).
   - `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout & JSON, `0` stderr bytes, `run_r4.py --check`.
3. **Sealed `PREREGISTRATION_GPU74.json` + `src/guard74.sh`:**
   - Lock exact preregistered kill gates (`KG-1..KG-4`):
     - `KG-1`: Exact $\mathbb{Q}$ residual `0`, `100%` mutants killed, `3x R4`, `0` extra weight bytes, frozen fingerprint parity.
     - `KG-2`: `DOC-FRAME-72`: `>= 60/72` end-to-end (`>= 70/72` isolated), `<= 2/72` decoys, **`0` order flips** (full and isolated).
     - `KG-3`: `T1-T3` `>= 540/648` (`83.3%`, beating `193/648` by `+347`), `edit_stress` `>= 175/216` (`81.0%`, beating `1/216` by `+174`), `OOD-58` `>= 324/360` (`90.0%`), `OOD-512K` `>= 68/72` (`94.4%`).
     - `KG-4`: Peak VRAM **flat `<= 3,300 MiB` (`0 B` growth across `16K..512K`)**, mean `512K` latency `< 150 ms`, scrambled null `<= 2/648`, real NVML board telemetry, GPU teardown `< 50 MiB` (`memory_allocated()==0`).
   - Run `bash src/guard74.sh --dry-run` (CPU-only) to confirm 100% dry-run pass before GPU!

### Phase 2 — Live Guarded RTX 3080 Execution (`bash src/guard74.sh --gpu`)
- **ONLY AFTER** Phase 1 passes `100%` AND `PREREGISTRATION_GPU74.sha256` + `SHA256SUMS.txt` are sealed on disk:
  - Check `nvidia-smi < 50 MiB` and `MemAvailable >= 10 GiB` via `host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --max-gpu-mib 50 --timeout-seconds 2400` (`heavy_model_loader.lock`).
  - Run `bash src/guard74.sh --gpu` ONCE (never re-tune thresholds after seeing Phase 2 test scores — Law 3!).
  - Verify `phase2/SHA256SUMS.txt`, CPU replay match, NVML board energy summary, and post-teardown `nvidia-smi < 50 MiB`.

## Deliverable
Write `ASTRA74_MARGIN_K4_REPORT.md` in the working directory containing:
- Exact Phase 1 math/algebra proofs & verification receipt (`verify`, `mutate`, `3x R4`, `SHA256SUMS.txt`).
- Honest Phase 2 live RTX 3080 table across EVERY benchmark (`DOC-FRAME-72`, `T1-T3`, `edit_stress`, `OOD-16K..512K`, `Scrambled_Null`), comparing `FIXED`, `C3-ISO`, `MGC3 (tau=ln2)`, `MGC3 (tau_cal)`, and `MGC3 + K4-COMPETE`, with exact NVML board-power metrics (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, board-only disclaimer) and an honest `PASS` / `PARTIAL` / `FAIL` verdict on `KG-1..KG-4`.
