# `EXP-PLATONIC-WSP-INTERP-V1`: Causal Interpretability of Plato's Key via Exact Math-WSP vs SGD & Cross-Family `SmolLM2-360M <-> Qwen2.5-0.5B` Interventions (`SOP-12`, `$0.00` Spend)

## Strict Rules & Guardrails
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
- **STRICT ZERO SPEND (`$0.00`), OFFLINE CPU + PURE-`Init` LEAN `4.36.0` ONLY.**
- **HOST GUARD (`K-06`, STRICT SEQUENTIAL LOADING!):** NEVER load two HF models in RAM simultaneously! Extract activations/stats for `SmolLM2-360M`, `del model; gc.collect()`, verify RSS drop, THEN load `Qwen2.5-0.5B` (`999.6M`), each wrapped inside `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 4 --timeout-seconds 300 -- env CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B ...` (`heavy_model_loader.lock`, Peak RSS `< 2.6 GiB`!).
- **CANONICAL LEAN DESTINATION:** All Lean proofs must be **100% literal `[]` axioms Pure-`Init` Lean `4.36.0`** (`0` Mathlib, `packages = []`, `0` `propext`/`Quot.sound`/`Classical.choice`/`sorry`/`axiom`/`native_decide`, `leanchecker --fresh RC=0`) ready for **`Foundation-0/ground0`**.
- **LAW 4 & LAW 5 HONESTY:** Report `CONFIRMED`, `PARTIAL/FRAGILE`, or `FALSIFIED` honestly on EVERY hypothesis with zero post-hoc metric swapping!

## Workspace & Deliverables (`$HOME/Projects/expedition/studies/platonic-wsp-interp/`)

### 1. Immutable Preregistration & `SOP-12` Ledger Sync (BEFORE Empirical Runs!)
- Lock **`PREREG_PLATONIC_WSP_INTERP_V1.md`** + **`prereg_platonic_wsp_interp_v1.json`** with exact hypotheses, matched nulls, and kill gates:
  - **`H-PK-INTERP-1` (SGD vs Direct-WSP vs Verifier-Cov `ΔW*` Platonic Core Test):**
    - On exact controlled mathematical tasks (modular arithmetic / bilinear exact operator $T_{\text{math}}$ of rank $r$ embedded in hidden dim $d > r$), compare three completely independent weight-construction families solving the exact same task:
      1. `SGD_A` & `SGD_B` (different random seeds + optimizers/inits)
      2. `WSP_exact` (analytically compiled exact mathematical circuit, zero SGD!)
      3. `M2S_deltaW` (one-shot closed-form verifier-covariance update)
    - Measure **strictly leak-free** (shuffled train/cal/test, train-only centering!) linear key alignment (`cos_centered`, `R^2`, CKA) between `SGD <-> WSP_exact` and `SGD <-> M2S_deltaW`, decomposed into:
      - **Forced Platonic Core (top-$r$ task-active singular subspace)** vs **Unconstrained Nuisance Gauge (complement dim $d - r$)**!
    - **Prediction:** `SGD <-> WSP_exact` achieves near-1.0 linear/Procrustes alignment (`R^2 > 0.85`, far above matched random-circuit & shuffled-label nulls!) **exclusively inside the rank-$r$ Forced Platonic Core**, while alignment collapses near `0` in the $(d - r)$ nuisance gauge!
  - **`H-PK-INTERP-2` (Cross-Family `SmolLM2-360M <-> Qwen2.5-0.5B` Causal Key Alignment Under Math-Verifier Compilation):**
    - Extract hidden states on strictly leak-free train/test splits of exact arithmetic & symbolic math prompts for **TWO DIFFERENT PRETRAINED FAMILIES** cached locally: **`SmolLM2-360M`** and **`Qwen2.5-0.5B`**.
    - Apply the exact one-shot Verifier-Covariance update $\Delta W^*$ (`PASS` vs `FAIL` math verifier traces, `cal`-only regularization) independently to BOTH models, and measure:
      1. Does cross-family leak-free linear key alignment (`SmolLM2-360M <-> Qwen2.5-0.5B`: `R^2` & `cos_centered`) shift positively (`ΔR^2`, `Δcos_centered`) vs matched shuffled-verifier-label null (`M_shuf`)?
      2. **Subspace Concentration Diagnostic:** What fraction of the verifier-driven update energy $\|\Delta W^*\|_F^2$ projects into the **top-$k$ shared cross-family Plato's Key subspace** vs the **model-private orthogonal complement** (measured against random subspace null of equal dimension $k$)?
  - **`H-PK-INTERP-3` (Forced Core vs Outlier-Sink Gauge Decomposition via `Had163` & `G_dual`):**
    - Quantify whether the top-3 outlier ("v10d") directions in `SmolLM2-360M` and `Qwen2.5-0.5B` belong to the **universal cross-family math key** OR to **model-private nuisance sinks**, by measuring cross-family linear key `R^2` & `cos_centered` BEFORE vs AFTER removing the top-3 outlier directions vs applying **`Had163`** (Procrustes-invariant outlier smoothing) vs **`PC-WSC` `G_dual`**.
- Append `EXP-PLATONIC-WSP-INTERP-V1` to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` and log Preregistration + SHA-256 in `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.

### 2. Pure-`Init` Lean `4.36.0` Theory (`PlatonicGaugeBridge.lean`, `>= 120` literal `[]` axioms, `packages = []`)
- Prove constructively from scratch over exact integers/rationals (`Int`/`RatPair`, zero Mathlib, `100%` literal `[]` axioms):
  1. **Exact Algebraic Platonic Key Existence & Uniqueness Theorem:** If two exact rank-$r$ realizations $(A_1, B_1)$ and $(A_2, B_2)$ satisfy $B_1 A_1 = B_2 A_2 = T_{\text{math}}$ (with full-rank left/right factors via exact integer/rational right/left inverses $A_1 R_1 = I_r$, $L_2 B_2 = I_r$), then there exists a **unique invertible $r \times r$ linear "Plato's Key" gauge matrix $P = L_2 B_1$** (with explicit exact inverse $P^{-1} = L_1 B_2$) such that $A_2 = P A_1$ and $B_2 = B_1 P^{-1}$!
  2. **Orthogonal Core-vs-Nuisance Gauge Decomposition & Converse Obstruction:** For ambient dimension $d > r$ with an orthogonal direct-sum decomposition $\mathbb{Q}^d = V_{\text{core}} \oplus V_{\text{nuisance}}$ (where $B$ annihilates $V_{\text{nuisance}}$), prove BOTH:
     - Exact invariance of the task output under arbitrary nuisance-gauge perturbations $A \mapsto A + N_{\text{nuis}}$ (`B (A + N) = B A`), AND
     - **Constructive Alignment-Failure Witness:** Two exact realizations computing the exact same mathematical operator $T_{\text{math}}$ can have **zero/negative uncentered cosine similarity** on $V_{\text{nuisance}}$ while maintaining **exact invertible linear alignment $P$** on $V_{\text{core}}$ (explaining mathematically why raw uncentered cosine & outlier sinks obscure Plato's Key while centered/core-projected linear maps recover it!).
  3. **Exact Procrustes/Orthogonal-Rotation Invariance (`Had163` Compatibility):** Prove that any exact orthogonal/scaled-Hadamard transform $Q^\top Q = s I$ leaves the Platonic Key equivalence class invariant ($A_2' = (Q_2 P Q_1^\top / s) A_1'$) while transforming coordinate-wise outlier concentration (`L_inf` vs `L_2` ratio!).
- Include `VerifyAxioms.lean` printing axioms for EVERY public theorem (`100% []`) and verify with `$HOME/.local/bin/leanchecker --fresh RC=0`.

### 3. Exact-$\mathbb{Q}$ Oracle, Empirical Runner & Strict Verifier (`platonic_interp_oracle.py`, `platonic_interp_runner.py`, `platonic_interp_verify.py`, `test_platonic_interp.py`)
- Zero-shared-code exact-$\mathbb{Q}$ oracle (`Fraction`/`int` only) verifying the Platonic Key $P = L_2 B_1$, $P P^{-1} = I_r$, Core-vs-Nuisance counterexample, and Hadamard invariance.
- Strict verifier porting our `BLINDED_PASS` AST allowlist (`json.loads`, `str.format`, `O_NOFOLLOW`, absent-oracle fail-closed!), nested/string-aware Lean lexer (`--live-lean` default), strict JSON (`allow_nan=False`, `payload_sha256`), and `>= 15` R5 negative controls (`0` bare `assert`s)!

## Verification Gates
- `lake build` (`0w`), live `VerifyAxioms.lean` (`100% []`), `$HOME/.local/bin/leanchecker --fresh` (`RC=0`), `0 .lake/`.
- `3x` `python3 -I -B` bit-exactness on exact-$\mathbb{Q}$ oracle, synthetic runner, `--check` verifier, and `test_platonic_interp.py` (`-W error`).
- `SHA256SUMS` passing `sha256sum -c`, `PYCACHE=0`, `ELF=0`, `0` `/home/<user>` literals, `$HOME/.local/bin/aletheia audit-check` `PASS`.
- Write concise receipt to `$HOME/Projects/expedition/scratch/PLATONIC_WSP_INTERP_RECEIPT.md` (with SHA-256) and append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, honest `H-PK-INTERP-1..3` verdicts, Lean thm count, receipt path + SHA-256) AND `swarm_wait` in the same response.
