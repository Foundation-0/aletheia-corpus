# Frontier Cloud GPU Strike (LPI-320): Multiplicative-Lift Gauge-Invariant Fast-Weight Ridge (`Quad-Ridge`) Breaking the Additive-Key XOR Wall + NeuroBench Hard-Zeroing Counterfactual Harness

## Context & Scientific Hypothesis
Two just-verified discoveries converge directly here:
1. **The 2-Line Additive-Key XOR Wall (`portal_offpolicy_siblings`):** For composite additive keys `k(u, c) = e_u + e_c`, the alternating identity `k(A,a) - k(A,b) - k(B,a) + k(B,b) = 0` proves **no linear fast-weight readout `W^T q` (neither Gated DeltaNet nor linear Ridge/RLS)** can retrieve composite bindings `v(u, c)` without a **nonlinear feature lift `phi(k)`**, whereas softmax `exp(<q_u+q_c, k_u+k_c>)` factorizes multiplicatively.
2. **Strike 1b Isolated Ablation + `sysneurobench` Gauge Principles:**
   - Multi-scale per-head decay `gamma_h = (0.25, 0.70, 0.96)` **keeping RoPE** cut pure Ridge from `3.171 -> 2.7470 BPB` (complementary with RoPE's multiplicative phase coupling), while linear Ridge already crushed single-key correlated recall (`99.49%` vs `0.39%` Window / `0.86%` DeltaNet).
   - `sysneurobench` demonstrated two decisive principles: (a) **per-instance multiplicative gain invariance** (fixed scale fails `2-3x` gain drift), and (b) **hard-zeroing counterfactual equivariance/decoy gates + `[nop_floor, physical_ceiling]` smoothed slice-geomean (`eps=0.05`) + zero-label synthetic perturbation self-tests**.

## Goal
Design, implement, and test a genuinely new fast-weight primitive — **Multiplicative-Lift Gauge-Invariant Ridge (`Quad-Ridge`)** — in a clean standalone directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike_quad_ridge_xor/` and execute ALL training/evaluation on a single **Hugging Face Jobs Cloud NVIDIA L4 GPU (`--flavor l4x1`)** (keep local RTX 3080 100% hidden/idle, `WEIGHTS=0` saved to disk!).

### Primitive Specification (`Quad-Ridge`)
For per-head key/query vectors `k, q in R^d`:
1. **Per-instance gauge-invariant normalization (zero fixed gain assumption):** normalize inputs per-head/per-instance (`RMSNorm` / unit-sphere with learned residual scale) so multiplicative `2-3x` channel/input gain shifts leave the lifted key invariant.
2. **Multiplicative/Hadamard Feature Lift `phi(k)` (`O(d)` compute, compact dimension `D = 2d` or `3d`):**
   - `phi(k) = [k_hat, alpha * ((P_1 k_hat) ⊙ (P_2 k_hat))]` (and normalize `phi(k)` before Ridge Gram accumulation, with multi-scale per-head decay `gamma_h = (0.25, 0.70, 0.96)` and **RoPE kept on `k_hat` / fast channels**!).
   - Because `(P_1(e_u+e_c)) ⊙ (P_2(e_u+e_c))` contains exact cross-terms `(P_1 e_u) ⊙ (P_2 e_c) + (P_1 e_c) ⊙ (P_2 e_u)`, the alternating XOR sum `phi(A,a) - phi(A,b) - phi(B,a) + phi(B,b) != 0` has **full rank**, breaking the linear XOR obstruction in `O(D^2)` without quadratic `O(L^2)` attention!
3. **Compare 4 matched-parameter arms** (~`1.58M` params, 3 seeds `17/29/43`):
   - `Window-512` (local causal attention baseline)
   - `DeltaNet` (linear recurrent fast-weight baseline)
   - `Lin-Ridge-Gamma` (our winning Strike 1b multi-scale decay + RoPE linear Ridge)
   - `Quad-Ridge-Gamma` (our new multiplicative-lift gauge-invariant Ridge + multi-scale decay + RoPE)

## Preregistered Gates (NeuroBench-Hardened: Hard-Zeroing Counterfactuals + Smoothed Slice-Geomean)
Run ALL 4 tests in ONE self-contained HF Jobs L4 script (keep runtime `<=15 min`, `~$0.10–0.20`):
1. **Gate 1 — Composite Additive-Key XOR Binding (`2x2` & `8x8` `(entity, attribute) -> value`, queries at `L=2049..4095`):**
   - **Theoretical & Empirical Separation:** `Window-512` (`<5%`), `DeltaNet` (`<15%`), and `Lin-Ridge-Gamma` (`<15%` — verifying the 2-line XOR obstruction empirically!) MUST fail on exact balanced XOR pairs, while **`Quad-Ridge-Gamma` >= `90%` across all 3 seeds**!
   - **Hard-Zeroing Decoy Control (NeuroBench rule):** Shuffle `(entity, attribute) -> value` definitions in the context -> **`Quad-Ridge-Gamma` MUST collapse to `<5%`** (otherwise Gate 1 is hard-zeroed to `FAIL`!).
2. **Gate 2 — Zero-Label Synthetic Perturbation / Gauge-Invariance Self-Tests (NeuroBench rule):**
   - Apply **(a) `3.0x` multiplicative input/key gain scaling** and **(b) orthogonal rotation + mirror reflection (`O(d)`, `det = -1`)** on synthetic composite-binding keys (with matched basis transform on queries/projections) -> **`Quad-Ridge-Gamma` accuracy drop MUST be `<= 1.0 pp`** (testing true gauge/chirality invariance!).
3. **Gate 3 — Real CPython Held-Out Byte LM (`376,707 B`, `L=4096` and `L=2048`, 3 seeds `17/29/43`, exact same corpus hash as Strike 1b!):**
   - Compare full BPB on `[0, 4096)` and `[512, 4096)` across all 4 arms:
     - Does `Quad-Ridge-Gamma` match or beat `Lin-Ridge-Gamma` (`2.7470` at `L=2048` pure ridge) AND beat `DeltaNet` cleanly across all 3 seeds?
     - Test **Quad-Ridge + Window-512 Hybrid** (with RoPE kept on BOTH branches — answering Strike 1b Why-Peel's #1 open question!) vs `Window-512` on `[512, 4096)`.
4. **Gate 4 — Exact Mathematical Verification + Planted Faults + Smoothed Slice-Geomean:**
   - Exact CPU verification proving the 2-line XOR obstruction (`rank = 0` for linear alternating sum vs nonzero rank for `phi(k)`) + exact prefix causality checks (`>=200` checks, 0 errors) + `>=6` planted faults ALL rejected!
   - Report the NeuroBench `[nop_floor, physical_ceiling]` smoothed slice-geomean (`eps = 0.05`) across slices!

## Execution & Hygiene Rules
- **Cloud GPU ONLY:** Launch via `hf jobs run --flavor l4x1 --timeout 35m ...` (check `hf-cli` / Strike 1b's working `hf jobs run` pattern under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike1b_ridge_repair/`). Set `CUDA_VISIBLE_DEVICES=""` locally; NEVER touch local RTX 3080!
- **ZERO model weights saved (`WEIGHTS=0`), zero `/home/<user>` paths in reports, zero internal IDs in prose, SHA256SUMS generated.**
- **Deliverables:** Write code, `STAGE1_VERDICT.json`, `SHA256SUMS`, and a concise `<=40`-line receipt:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike_quad_ridge_xor/SUMMARY_QUAD_RIDGE_XOR.md`
