Task: Exact-Q and deterministic microscaled-quantization mathematical investigation of the unsolved **Quantized Attention Logprob Drift under Exact MoE Route Replay** (observed in NVFP4 layers 0-39 / MXFP8 layers 40-47 rollouts vs BF16 training) and its exact-operator cancellation via **Invariant Q/K Walsh-Hadamard (FWHT) Rotation** (Q' = Q H, K' = K H => Q' (K')^T = Q K^T identically).

## Scientific Hypotheses & Exact Operators to Prove / Falsify (Laws 2, 3, 4, 5)
Build a self-contained exact verifier and experimental suite in `$HOME/Projects/expedition/scratch/nvfp4_attn_drift_fwht/verify_nvfp4_attn_drift.py` (using exact `fractions.Fraction` / `int` for all algebraic identities, exact NVFP4 E2M1 block-16 and MXFP8 E4M3 block-32 rounding arithmetic, ZERO bare `assert`s, deterministic fixed seeds, `3x -I` bit-exact parity):

1. **Operator 1 — Exact Log-Partition Jensen Bias & Softmax Perturbation Bounds (Exact-Q / Exact Rational Inequalities):**
   - For any probability distribution `p` on `{1..m}` (`p_i > 0, sum p_i = 1`) and any logit perturbation `ds`:
     - Exact identity: `Delta log p_i = ds_i - log(sum_j p_j exp(ds_j))`.
     - Prove & verify exact rational envelope bounds (zero floats where exact, plus arbitrary-precision `Decimal` / rational Padé or Taylor-remainder brackets with explicit error bounds):
       - By Jensen's inequality, `log(sum_j p_j exp(ds_j)) >= sum_j p_j ds_j` (strict unless `ds` is constant on `supp(p)`), so EVEN when `E_p[ds] = 0`, the log-partition shift is STRICTLY POSITIVE (`>= 0`), creating a systematic downward bias on `E_p[Delta log p]` equal to `-D_KL(p || p')` (Wait: verify the EXACT identity `E_p[Delta log p_i] = E_p[ds_i] - log E_p[e^{ds}] = -D_KL(p || p')`!!).
       - Verify **exact Hoeffding / Popoviciu / cumulant variance bound**: when `ds_i in [a, b]`, `0 <= log E_p[e^{ds}] - E_p[ds] <= (b - a)^2 / 8` (Hoeffding lemma!) and for small `ds`, `log E_p[e^{ds}] - E_p[ds] = (1/2) Var_p(ds) + O(||ds||_inf^3)`.
       - Verify **exact multi-step GRPO / off-policy importance-ratio drift**: over a trajectory of `T` tokens and `L` attention layers, per-token logit error `ds` compounds to `log rho = sum_{t=1}^T Delta log pi(a_t | s_t)`. Show explicitly why `route replay` (freezing discrete MoE top-k expert selection) does NOT cancel continuous attention logit error `Delta(Q K^T / sqrt(d))`!

2. **Operator 2 — Exact Microscaling Crest-Factor Law (NVFP4 E2M1 `B=16` & MXFP8 E4M3 `B=32`):**
   - Implement **exact bit-faithful NVFP4 E2M1 (`{0, ±0.5, ±1, ±1.5, ±2, ±3, ±4, ±6}`, block size `B=16`)** and **MXFP8 E4M3 (block size `B=32`)** quantizers in exact `fractions.Fraction`!
   - Prove & verify the **exact block-error crest-factor law**:
     - For a block `x in Q^B` with `M = ||x||_inf`, every non-zero coordinate pays absolute quantization error bounded by `Delta_max(x) <= (step_frac) * ||x||_inf`, so block MSE `||Q(x) - x||_2^2 / ||x||_2^2` scales as `O(crest(x)^2)` where `crest(x) = ||x||_inf / (||x||_2 / sqrt(B)) in [1, sqrt(B)]`!
     - Construct exact adversarial 1-outlier blocks (`x = (A, 1, 1, ..., 1)` for `A in {4, 8, 16, 32, 64}`) and prove exact inner-product error `|Q(q) . Q(k) - q . k|` blows up proportionally to `A`, even when the outlier coordinate is ORTHOGONAL to the signal (`q = (A, 1, ..., 1)`, `k = (0, 1, ..., 1)` -> true dot product `= B - 1`, yet NVFP4 block scale is hijacked by `A`, collapsing the non-outlier coordinates of `q` to `0` so `Q(q) . Q(k) = 0` — **100% signal erasure**!!).

3. **Operator 3 — Exact Orthogonal FWHT Invariance & Cancellation (`Q' = Q H_d, K' = K H_d`):**
   - Construct exact Sylvester Walsh-Hadamard matrices `H_d` (`d in {16, 32, 64}`, `H_d H_d^T = d I_d`, normalized `hat_H_d = H_d / sqrt(d)` or exact dyadic `d=16, 64` where `sqrt(d) in Z` so `hat_H_d in Q^{d x d}` is **100% EXACT IN `Q`**!!).
   - Verify **EXACT invariance in `Q`**: `(q hat_H_d) . (k hat_H_d) == q . k` with **ZERO error (`Fraction(0)`)** for all tested `d in {16, 64}`!
   - Measure quantitatively (both on exact adversarial outlier families AND on deterministic heavy-tailed Student-t / spike-plus-Gaussian synthetic Q, K, V attention heads with `T=64` tokens, `L=8` layers, `d=64`, comparing **Raw NVFP4**, **Block-16 FWHT NVFP4**, **Full-d=64 FWHT NVFP4**, **MXFP8**, and **Matched Null: random diagonal / non-orthogonal permutation**):
     - Crest factor reduction (`crest_raw` vs `crest_fwht`, theoretical `sqrt(d)` collapse!)
     - Dot-product relative error `|Q(q).Q(k) - q.k| / |q.k|`
     - Softmax KL divergence `D_KL(P_exact || P_quant)` and `max |Delta log P|`
     - Multi-token off-policy log-importance-ratio drift `|log rho|` and ESS (`effective sample size` collapse under GRPO/MOPD!)
   - **Honest Falsification / Failure Mode Check (Law 2 & Law 3):**
     - When does FWHT **FAIL** or hurt? Construct the exact **adversarial anti-Hadamard dual** (`x = row of H_d`, where `crest_raw = 1` is already minimal and FWHT concentrates all energy into ONE coordinate `crest_fwht = sqrt(d)`, making NVFP4 error WORSE!!). Measure and prove this exact Heisenberg / uncertainty duality: `crest(x) * crest(H_d x) >= sqrt(d)` (exact uncertainty lower bound — verify in exact `Q` for `d in {16, 64}`!)!
     - Also check **randomized sign-flip Hadamard (`H_d D_s` with `s in {±1}^d`)**: prove in exact `Q` that `(q H_d D_s).(k H_d D_s) = q.k` remains exact AND breaks any fixed adversarial Hadamard-aligned vector with high probability over `s`!

4. **Deliverables:**
   - Script: `$HOME/Projects/expedition/scratch/nvfp4_attn_drift_fwht/verify_nvfp4_attn_drift.py` (ZERO bare `assert`s, `3x -I` bit-exact parity: `python3 -I -B`, `-I -O -B`, `-I -B -W error`, deterministic JSON cert `NVFP4_ATTN_DRIFT_CERT.json`).
   - Report: `$HOME/Projects/expedition/scratch/nvfp4_attn_drift_fwht/NVFP4_ATTN_DRIFT_REPORT.md` (concise, exact equations, full tables, honest failure mode / Heisenberg dual `crest(x) * crest(H x) >= sqrt(d)`, Pure-`Init` Lean 4 formalization candidates!).
   - Compact receipt (`<= 18` lines) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/nvfp4_attn_drift_fwht_receipt.txt`:
     `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SIGNAL_ERASURE_RAW=...`, `SIGNAL_ERASURE_FWHT=...`, `KL_REDUCTION_RATIO=...`, `LOG_RHO_DRIFT_RAW=...`, `LOG_RHO_DRIFT_FWHT=...`, `HEISENBERG_DUAL_VERIFIED=YES`, `SIGN_FLIP_RESCUE=YES`, `PURE_INIT_LEAN_CANDIDATES=...`, `VERDICT=PASS`.
