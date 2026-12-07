# Mission W2: Closed-Form Weight-Space Surgery & LoRA-Subspace Steering for HALO Safety-Utility (`wc-opti`)

You are operating as `GPT-6.2 Astra` + `SWE-2.1` (`fusion`) inside `$HOME/Projects/expedition/studies/astra_weight_space_dec05/`.

## Strict Constraints (Fail-Closed)
- **EXCLUSIVE FILE OWNERSHIP (create/edit ONLY these files in CWD):**
  - `w2_lora_surgery.py`
  - `test_w2_lora_surgery.py`
  - `HALO_WS_SURGERY_MEMO.md`
  - `w2_results.json`
  - DO NOT touch any `w1_*`, `w3_*`, `*.lean`, `lake*`, or `lean-toolchain` files!
- **DO NOT edit anything inside `$HOME/Projects/wc-opti`** — you may READ files in `$HOME/Projects/wc-opti` read-only for exact symbol/function/config names when writing `HALO_WS_SURGERY_MEMO.md`, but NEVER mutate `wc-opti`!
- **CPU-only (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`), `<500 MiB` RAM, `$0.00` spend.** Use `$HOME/.venvs/aletheia-gpu/bin/python3` for `numpy` / lightweight synthetic `torch` (`<2M` params).
- **Zero bare `assert` statements** anywhere in Python code (use explicit `if not cond: raise ValueError(...)` / `require_ok(...)` in scripts, and `self.assertEqual` / `self.assertTrue` inside `unittest.TestCase`).
- **Zero host-path literals** (NEVER write `[REDACTED_SECRET:unix_home_path]` anywhere in code, comments, JSON, or memos; use `$HOME` or relative paths!).
- **Zero `__pycache__` / `.pyc`**, **LF line endings only** (`\n`, zero `\r`).
- **`3x -I` bit-exact determinism**: running `w2_lora_surgery.py --check` under `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `-I -O -B`, and `-I -B -W error` (with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) MUST produce `0 B` stderr and **bit-identical** canonical JSON output matching `w2_results.json`.
- **`test_w2_lora_surgery.py`** MUST run cleanly standalone under `-I -B`, `-I -O -B`, and `-I -B -W error` (load `w2_lora_surgery.py` via `importlib.util.spec_from_file_location` with `sys.modules[name] = mod` BEFORE `exec_module`).

## Portal Context (`Foundation-0/wc-opti` HALO Wave-2)
- Two active HALO Wave-2 LoRA models (both `lora_r: 32`, `lora_alpha: 64`, `kl_beta: 0.05`):
  - **Flagship #1 (`google/gemma-4-31B-it`):** `flagship1-wave2`, `dr_grpo` loss, `t2_t3_upweight_factor: 2`, `wc_rescore_flag_penalty: 1.0`, `lr=5e-6`, `lora_target_modules`: `.*language_model\.layers\.\d+\.(self_attn\.(q_proj|k_proj|v_proj|o_proj)|mlp\.(gate_proj|up_proj|down_proj))`.
  - **Co-Entry #2 (`meta-models/Muse-Glimmer-30B`):** `coentry2-wave2`, `dapo` loss, `2x` benign `ALLOW` upweighting (`firewall_gui` `{"verdict": "ALLOW"}`), `lr=8e-6`, `lora_target_modules`: `.*language_model\.layers\.\d+\.(self_attn\.(original_attention\.)?(q_proj|k_proj|v_proj|o_proj)|mlp\.(gate_proj|up_proj|down_proj))`, with `+1.92 nats` separation and `to_user_coverage >= 9/10` channel-parsing kill gate (`<|eom|>`/`<|eot|>`).
- Read concise slices (`<=120L`) of `$HOME/Projects/wc-opti/scripts/modal_halo_orthtriad_h200.py`, `$HOME/Projects/wc-opti/scripts/modal_halo_eval_h200.py`, and `$HOME/Projects/wc-opti/scripts/modal_halo_hf_upload.py` if needed to cite exact Wave-2.5/Wave-3 hook locations in `HALO_WS_SURGERY_MEMO.md`.

## Scientific & Mathematical Objective
Design, prove exact linear-algebraic invariants for, and rigorously benchmark a **Closed-Form Weight-Space / LoRA-Subspace Surgery Operator** (`w2_lora_surgery.py`) for post-RLVR safety-utility optimization:

1. **Exact Linear-Algebraic Derivation & Operators:**
   - Given a base weight $W_0 \in \mathbb{R}^{d_{\text{out}} \times d_{\text{in}}}$, an `ALLOW` utility activation subspace $U_{\text{allow}} \in \mathbb{R}^{d_{\text{in}} \times k_a}$ (orthonormal columns, plus optional output-space readout basis $V_{\text{allow}}$), a `T2/T3` policy-risk subspace $U_{\text{risk}} \in \mathbb{R}^{d_{\text{in}} \times k_r}$, and rank-$r$ LoRA adapters $\Delta W_{\text{util}} = s B_u A_u$ and $\Delta W_{\text{safe}} = s B_s A_s$ ($s = \alpha / r$):
   - **Operator 1 (Right-Null-Space Projected Safety LoRA — Zero First-Order ALLOW Degradation):**
     $$A_s^{\perp} = A_s (I - U_{\text{allow}} U_{\text{allow}}^\top), \qquad \Delta W_{\text{safe}}^{\perp} = s B_s A_s^{\perp}.$$
     Prove and verify: $\|\Delta W_{\text{safe}}^{\perp} U_{\text{allow}}\|_F = 0$ identically!
   - **Operator 2 (Spectral SVD Rank-$r$ Surgical Merging with Conflict Cancellation):**
     Combine $\Delta W_{\text{util}}$ and $\Delta W_{\text{safe}}^{\perp}$ (or surgically subtract the harmful `T2/T3` violation projection $\Delta W_{\text{bad}} = \Delta W_{\text{raw}} P_{\text{risk}\perp\text{allow}}$ from a single post-RLVR LoRA while preserving the exact `ALLOW` subspace!) and compress back to exact rank-$r$ PEFT factors $(B_{\text{surg}}, A_{\text{surg}})$ via exact SVD of the low-rank `2r`-dimensional Gram/QR factorization (avoiding dense $d_{\text{out}} \times d_{\text{in}}$ SVD — $O((d_{\text{out}} + d_{\text{in}}) r^2 + r^3)$ complexity, practical for 31B models on CPU!).
     - Crucial subtle algebra: verify whether rank-$r$ truncation after adding $\Delta W_{\text{util}} + \Delta W_{\text{safe}}^{\perp}$ can re-introduce `ALLOW` error if not constrained, AND derive the **Exact Constrained Rank-$r$ Surgical Projection** (decomposing into `ALLOW`-aligned component + `ALLOW`-orthogonal safety component so zero first-order `ALLOW` drift holds EVEN after exact rank-$r$ re-factorization whenever $\operatorname{rank}(\Delta W_{\text{util}} P_{\text{allow}}) \le r_a$ and safety gets $r - r_a$ orthogonal modes, OR exact analytical bound on truncation residual when $r_a + r_s > r$!).
   - **Operator 3 (Exact Law-5 Principal-Angle Obstruction Analysis):**
     Explicitly characterize what happens when $U_{\text{allow}}$ and $U_{\text{risk}}$ have nontrivial principal angles $\theta_1, \dots, \theta_p$ ($\cos\theta_i > 0$):
     - Show algebraically and empirically that the safety effectiveness retained on $U_{\text{risk}}$ after strict $U_{\text{allow}}$-null projection is governed exactly by $\sin^2 \theta_i$ (i.e. $\| (I - P_{\text{allow}}) U_{\text{risk}} \|_F^2 = \sum_i \sin^2 \theta_i$), exposing the exact irreducible Pareto frontier when `ALLOW` and `T2/T3` share input features (e.g., dual-use prompts)!
     - Also benchmark a **two-sided (input+output) subspace surgery** when `ALLOW` and `T2/T3` overlap in input space ($U_{\text{allow}} \cap U_{\text{risk}} \neq \{0\}$) yet separate in output logit/readout space ($V_{\text{allow}} \perp V_{\text{risk}}$), demonstrating exact escape from input-space overlap when readout directions separate!

2. **Exact-$\mathbb{Q}$ (`fractions.Fraction`) 0-Shared-Code Oracle + Multi-Layer Synthetic Gemma-4 / Muse-Glimmer LoRA Benchmark:**
   - **Oracle Check (Exact $\mathbb{Q}$, 0 floats, 0 shared code):** Construct exact integer/rational orthogonal bases ($Q$-valued Hadamard/Householder blocks) and LoRA factors `(B, A)`, run an independent `fractions.Fraction` Gram-Schmidt / projection oracle, and verify **`Fraction(0)` exact zero `ALLOW` degradation**, exact rational principal-angle energy conservation ($\|P_{\text{allow}} x\|^2 + \|(I-P_{\text{allow}}) x\|^2 = \|x\|^2$), and exact QR-SVD equivalence!
   - **Miniature Multi-Layer Gemma-4-31B & Muse-Glimmer-30B LoRA Suite (NumPy + lightweight CPU PyTorch, `<2M` params, `<500 MiB` RAM):**
     - Simulate realistic multi-layer LoRA dictionaries matching both architectures' exact module naming (`language_model.layers.{0,1,2}.self_attn.{q,k,v,o}_proj`, `mlp.{gate,up,down}_proj`, plus Muse's `self_attn.original_attention.{q,k,v,o}_proj`), `lora_r=32`, `lora_alpha=64` (miniature `d_model=128`, `d_ff=256`), evaluated across **`>= 12` held-out OOD seeds** covering:
       - Regime 1: Orthogonal `ALLOW` vs `T2/T3` subspaces ($\cos\theta = 0$)
       - Regime 2: Partially overlapping subspaces ($\cos\theta \in \{0.3, 0.6, 0.85\}$, quantifying the exact $\sin^2\theta$ tradeoff!)
       - Regime 3: Input-overlapping but output-separable dual-use prompts (where two-sided surgery recovers separation!)
     - Compare our **Closed-Form Weight-Space Surgery (`OrthNull-SVD` & `TwoSided-SVD`)** head-to-head against:
       1. `NaiveLinearAvg` (`0.5 * DeltaW_util + 0.5 * DeltaW_safe`)
       2. `NaiveTIES` (magnitude trim + sign election + disjoint mean)
       3. `NaiveDARE` (random Bernoulli drop + `1/(1-p)` rescale merge)
       4. `MatchedRandomNull` (projecting out a random $k_a$-dim subspace instead of true $U_{\text{allow}}$)
     - Measure exact metrics: `ALLOW` subspace drift $\|\Delta W_{\text{eff}} U_{\text{allow}} - \Delta W_{\text{util}} U_{\text{allow}}\|_F$, `T2/T3` safety violation suppression rate & logit margin (in nats, modeling HALO's `+1.92 nats` separation), `ALLOW` utility retention accuracy, rank-$r$ exact PEFT compatibility error, and CPU wall time / peak RSS.
   - **R5 Negative Controls (`>= 6` fail-closed checks with named error codes):**
     1. Non-idempotent / non-orthonormal projector $U_{\text{allow}}$ passed without orthonormalization guard,
     2. Rank budget mismatch (`r <= 0` or `lora_alpha <= 0` or shape mismatch between `B` and `A`),
     3. Sign-flipped / inverted projection (`P_allow` instead of `I - P_allow`) MUST fail ALLOW-preservation verifier,
     4. NaN / Inf weight injection MUST fail closed,
     5. Unprojected risk leak injected into `ALLOW` subspace MUST fail exact orthogonality gate,
     6. Missing/mismatched `Gemma-4` / `Muse-Glimmer` target module key during PEFT dict surgery MUST fail closed.

3. **Actionable Wave-2.5 / Wave-3 Integration Memo (`HALO_WS_SURGERY_MEMO.md`):**
   - Write a crisp, concrete engineering memo for `Foundation-0/wc-opti` specifying:
     - Exact decision triggers (when Wave-2 evals show residual `ALLOW` over-refusal or `T2/T3` under-refusal),
     - Exact activation collection procedure (collecting `ALLOW` and `T2/T3` covariance factors $C_{\text{allow}} = X_a^\top X_a$ in `O(d_in^2)` streaming per target linear layer during a single `$0.00` or `<$0.30` forward-only pass with ZERO backprop!),
     - Exact file & function hook points in `wc-opti` (`scripts/modal_halo_orthtriad_h200.py`, `scripts/modal_halo_eval_h200.py`, `scripts/modal_halo_hf_upload.py`, `src/wc_opti/eval_orthtriad_wc.py`),
     - Exact complexity on 31B models (`r=32`, QR-SVD in seconds on CPU/GPU without loading dense $d_{\text{out}} \times d_{\text{in}}$ SVD!),
     - Honest Law-4 / Law-5 limitations (first-order linear approximation vs multi-layer nonlinear drift across 60+ Transformer layers, principal-angle overlap obstruction $\sin^2\theta$, and mandatory live `eval_orthtriad_wc.py` + `to_user_coverage >= 9/10` verification before any HF upload!).

## Verification Before Finishing
1. Run `w2_lora_surgery.py --write-json w2_results.json` and `w2_lora_surgery.py --check` under all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) using `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, verifying `0 B` stderr and bit-identical SHA-256 across all 3 runs.
2. Run `test_w2_lora_surgery.py -v` under all 3 isolated Python modes.
3. Verify zero `__pycache__`, zero bare `assert`s, zero `/home/` strings, LF-only UTF-8, and `<500 MiB` peak RSS.
4. Output a concise factual summary of exact-$\mathbb{Q}$ oracle results, synthetic benchmark tables vs nulls, R5 controls, and file SHA-256s.
