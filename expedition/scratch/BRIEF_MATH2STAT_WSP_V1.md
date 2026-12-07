# `EXP-MATH2STAT-WSP-V1`: Exact Mathematical-Operator $\leftrightarrow$ Neural Statistical-Parameter Compiler (SOP-12 PI Insight Auto-Dispatch, `$0.00` Spend)

## Strict Rules & Guardrails
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
- **STRICT ZERO SPEND (`$0.00`), OFFLINE CPU + PURE-`Init` LEAN `4.36.0` ONLY.**
- **HOST GUARD (`K-06`):** Wrap ANY PyTorch / local HF model load (`Qwen2.5-0.5B` `999.6M` or `SmolLM2-360M` in `$HOME/.cache/huggingface/hub/`) via `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 4 --timeout-seconds 300 -- env CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B ...` (`heavy_model_loader.lock`, peak RSS `< 2.5 GiB`).
- **CANONICAL LEAN DESTINATION:** Lean proofs must be **100% literal `[]` axioms Pure-`Init` Lean `4.36.0`** (`0` Mathlib, `packages = []`, `0` `propext`/`Quot.sound`/`Classical.choice`/`sorry`/`axiom`/`native_decide`, `leanchecker --fresh RC=0`) ready for **`Foundation-0/ground0`**.
- **LAW 4 & LAW 5 HONESTY (ZERO SMUGGLING):** Steelman the PI's insight into exact coordinate-free operators. If any empirical sub-hypothesis fails on held-out real weights (e.g. single-layer linear readout wall), report `FALSIFIED` or `PARTIAL/FRAGILE` honestly and diagnose the exact minimal obstruction!

## Workspace & Deliverables (`$HOME/Projects/expedition/studies/math2stat-wsp-v1/`)

### 1. Immutable Preregistration & `SOP-12` Ledger Sync (BEFORE Running Empirical Measurements!)
- Lock **`PREREG_MATH2STAT_WSP_V1.md`** + **`prereg_math2stat_wsp_v1.json`** defining exact hypotheses, matched nulls, and kill gates:
  - **`H-M2S-1` (Gauge-Aligned Algebraic Weight Compilation):** Compiling an exact mathematical operator $T_{\text{math}}$ via statistical gauge alignment & benign-nullspace projection $\Delta W_{\text{compiled}} = P_{\ker(G_{\text{benign}})}(\Phi_{\text{out}} T_{\text{math}} \Phi_{\text{in}}^+)$ beats unaligned graft (`M1`), unconstrained regression (`M2` — benign collapse!), and matched-norm random null (`M4`) simultaneously on mathematical task accuracy AND benign KL/PPL preservation!
  - **`H-M2S-2` (One-Shot Closed-Form Verifier-Covariance Compilation $\Delta W^*$):** Given ONLY discrete pass/fail verifier outcomes on math problems (`PASS` vs `FAIL`) and hidden/logit statistics $(G_{\text{benign}}, G_{\text{fail}}, H_+^\top Y_+, H_-^\top Y_-)$, the closed-form Generalized Ridge-Nullspace weight update
    $$\Delta W^* = (G_{\text{benign}} + \lambda G_{\text{fail}} + \alpha I)^{-1}(H_+^\top Y_+ - \gamma H_-^\top Y_-)$$
    (ZERO backprop!) beats base (`M0`), shuffled-verifier-label null (`M6`), and benign-only null (`M7`) on held-out math verification pass rate (and/or verifier margin / calibration log-odds) on BOTH synthetic exact-algebra benchmarks AND live offline `Qwen2.5-0.5B` / `SmolLM2-360M` (strictly held-out math + benign PPL `<= 1.05x`, ZERO `X_eval` peeking in shrinkage/regularization selection!), and matches/accelerates hybrid `Math2Stat Init + gradient/ES refinement`!
  - **`H-M2S-3` (Statistical-Rank Obstruction Law):** When calibration sample rank $N_{\text{cal}} < \mathrm{rank}(T_{\text{math}})$ (without shrinkage/rank guard), exact non-identifiability causes out-of-sample drift blow-up, cleanly predicted a priori by our `cal`-only spectral rank/condition certificate (`0` `X_eval` peeking!).
- Append `EXP-MATH2STAT-WSP-V1` to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` and log the timestamped Preregistration + SHA-256 in `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.

### 2. Pure-`Init` Lean `4.36.0` Theory (`MathToStatCompiler.lean`, `>= 140` literal `[]` axioms, `packages = []`)
- Prove THREE non-vacuous theorem families from scratch over exact integers/rationals (`Int`/`RatPair`, zero Mathlib, `100%` literal `[]` axioms):
  1. **Gauge-Aligned Nullspace Injection & Interference Obstruction:** Exact benign-subspace invariance (`G_benign · P_null(ΔW) = 0`), exact preservation of the mathematical operator $T_{\text{math}}$ on the non-conflicting gauge subspace, AND the **Exact Spectral Overlap Obstruction** (constructive witness proving nonzero irreducible error when `Range(Φ_in)` overlaps `Range(G_benign)`).
  2. **Closed-Form Verifier-Covariance Optimality:** Exact algebraic first-order & global quadratic optimality of $\Delta W^*$ for the regularized verifier-margin objective (exact-$\mathbb{Q}$ square-completion proof: $J(\Delta W^* + E) = J(\Delta W^*) + \langle E, A E \rangle \ge J(\Delta W^*)$ with $A = G_{\text{benign}} + \lambda G_{\text{fail}} + \alpha I \succ 0$!) + strict monotonic verifier-margin gain whenever $C_+ - \gamma C_- \neq 0$!
  3. **Statistical-Rank Identifiability Obstruction:** Constructive fraction-free proof that when statistical sample count $N_{\text{cal}} < r$, a nontrivial kernel vector exists carrying arbitrary unseen mathematical error while giving `0` calibration residual — vs exact recovery (`error = 0`) at full rank!
- Include `VerifyAxioms.lean` printing axioms for EVERY public theorem (`100% []`) and verify with `$HOME/.local/bin/leanchecker --fresh RC=0`.

### 3. Exact-$\mathbb{Q}$ Oracle, Empirical Runner & Strict Verifier (`math2stat_oracle.py`, `math2stat_runner.py`, `math2stat_verify.py`, `test_math2stat.py`)
- **Zero-shared-code Exact-$\mathbb{Q}$ Oracle (`math2stat_oracle.py`):** Exact `Fraction`/`int` verification of gauge-aligned injection, closed-form $\Delta W^*$ optimality (`J(W* + E) > J(W*)`), rank-deficiency obstruction, and `cal`-only a-priori cert bounds.
- **Empirical Runner (`math2stat_runner.py`):**
  - **Tier 1 (Controlled Synthetic Transformer / Residual-MLP Exact Math Ops):** Exact modular addition / linear-recurrence / parity-carry operator compilation (`M0..M4`) + Verifier-Covariance one-shot compilation (`M0, M5, M6_shuf, M7_benign_only`) + `N_cal < r` phase-transition sweep!
  - **Tier 2 (Live Offline Real Pretrained LLM — `Qwen2.5-0.5B` or `SmolLM2-360M` via `host_resource_guard.py`):** Test BOTH one-shot closed-form Verifier-Covariance compilation $\Delta W^*$ (on real math-expression / exact-arithmetic verification pass/fail traces!) AND hybrid `ΔW^* init + 1-step refinement` vs `M0` Base, `M6` Shuffled-Verifier Null, and `M7` Benign-Only Null on strictly held-out math test split + held-out Wiki/benign PPL! (Also measure exact router/head projection rank & Ledoit-Wolf shrinkage sensitivity so the findings transfer directly into **`SiliGoedel-Qwen4`** `Qwen4-35B-A3B` MoE router + LoRA compilation!)
- **Strict Verifier & Tests (`math2stat_verify.py`, `test_math2stat.py`):**
  - Port our `BLINDED_PASS` strict exact-$\mathbb{Q}$ AST allowlist (blocking `float`, `json.loads` float/NaN, `str.format`, aliases, `O_NOFOLLOW` + absent-oracle fail-closed!), nested/string-aware Lean lexer (`--live-lean` default), strict JSON parsing (`allow_nan=False`, `payload_sha256`, zero `.get()` fallbacks), and `>= 15` R5 negative controls (`0` bare `assert`s)!

## Required Verification Gates
- `lake build` (`0w`), live `VerifyAxioms.lean` (`100% []`), `$HOME/.local/bin/leanchecker --fresh` (`RC=0`), `0 .lake/`.
- `3x` `python3 -I -B` bit-exactness on exact-$\mathbb{Q}$ oracle, synthetic runner, `--check` verifier, and `test_math2stat.py` (`-W error`).
- `SHA256SUMS` passing `sha256sum -c`, `PYCACHE=0`, `ELF=0`, `0` `/home/<user>` literals, `$HOME/.local/bin/aletheia audit-check` `PASS`.
- Write concise receipt to `$HOME/Projects/expedition/scratch/MATH2STAT_WSP_V1_RECEIPT.md` (with SHA-256) and append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, honest `H-M2S-1..3` verdicts, Lean thm count, receipt path + SHA-256) AND `swarm_wait` in the same response.
