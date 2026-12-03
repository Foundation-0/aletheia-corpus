# Brief: exp-p396-cispo-muon (`EXP-P396-CISPO-MUON-EXACT` — Clean-Room Pure-`Init` Lean 4.36.0 & Exact-$\mathbb{Q}$ Theory of `CISPO` Anti-Collapse RL + Muon Spectral Band + `192D` `H_4 ⊗ Had.16.3` Compatibility)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.

## Strict Quarantine & Clean-Room Rule
`MiniMax-M4` repo has `license:null` QUARANTINE (`0` code reuse!). Read ONLY `$HOME/Projects/expedition/scratch/PORTAL_396_398_REPORT.md` (`<=120L` slices via `rg -n`) for mathematical facts/formulas and derive EVERY Lean theorem and Python verifier 100% clean-room from first principles!

## Scientific Convergence & Falsifiable Hypotheses (`studies/p396_cispo_muon_exact/`)
Bridging **P396** (`CISPO` token+turn `C_max < 1`, Muon Table 3 `[0.9969, 1.0018]` spectral band, `192D` rotary-free `v_j`) ⊗ **`wc-spec`** (`G6 HALT_GOODHART` GRPO `ent=0.0` collapse at step 3) ⊗ **`wc-opti` / `P387`** (`U_64 = (1/2) H_4 ⊗ Had.16.3` block-64 exact orthogonal operator, since `192 = 3 × 64`!):

1. **Preregister FIRST (`PREREGISTRATION.md`, SHA-256 locked before scripts):**
   - **Part A — Exact `CISPO` vs `GRPO`/`PPO` Gradient-Survival & Anti-Collapse Theorems (Pure-`Init` Lean 4.36.0 + Exact `fractions.Fraction`):**
     - Formalize rational/integer surrogates of `PPO/GRPO` clipped surrogate vs `CISPO` detached-ratio surrogate (`sg(clip(r, 1-a, 1+b)) * A * grad log pi`) + turn-level `C_max < 1` cap in **Pure-`Init` Lean 4.36.0** (`0` Mathlib, `0` sorry/admit/axiom, `#print axioms` strictly `Init.*` — `0` `Classical.choice`/`Lean.ofReduceBool`/`Lean.trustCompiler`, `leanchecker RC=0`!).
     - Prove exact structural theorems:
       1. **GRPO/PPO Rare-Token Dead-Zone Theorem:** Whenever `A > 0` and `r > 1 + eps_high` (or `A < 0` and `r < 1 - eps_low`), the clipped surrogate gradient weight is **identically `0`**, starving rare structural proof tokens (e.g. `induction`/`omega`/`QRat` pivots) while high-probability boilerplate tokens (`r ≈ 1`) keep receiving full gradient → driving entropy collapse!
       2. **CISPO Non-Vanishing Bounded-Gradient Theorem:** For `0 < a < 1`, `b >= 0`, every token with `A != 0` retains **strictly non-zero bounded importance weight `w in [1-a, 1+b]`** (`(1-a)|A| <= |w*A| <= (1+b)|A|`), eliminating zero-gradient dead zones while strictly bounding variance & step-size Lipschitz constant!
       3. **Turn-Level Budget Contraction (`C_max < 1`):** Exact rational upper bound on cumulative multi-turn log-ratio drift and entropy-floor preservation under `C_max < 1` turn-weighted CISPO vs unguarded GRPO.
     - Verify empirically on a deterministic exact-$\mathbb{Q}$ / fixed-seed synthetic Lean-proof token-distribution toy RL benchmark (rare pivot tokens vs frequent boilerplate tokens matching `wc-spec` R03's `G6` failure mode!) with matched nulls & R5 negative controls (`CISPO` MUST preserve entropy & recover rare pivot accuracy where `GRPO` collapses to `ent -> 0`!).
   - **Part B — Muon Newton-Schulz Spectral Contraction Band (`[0.9969, 1.0018]` Exact-$\mathbb{Q}$ Certificate + Lean 4.36.0):**
     - Formalize exact-$\mathbb{Q}$ cubic/quintic Newton-Schulz polynomial iteration `p(x) = a x + b x^3 + c x^5` in Pure-`Init` Lean 4.36.0 + `fractions.Fraction` verifier.
     - Prove exact rational monotonicity/band-enclosure bounds for the Muon Table-3 coefficients (and compare against standard `3.4445, -4.7750, 2.0315` coefficients), certifying exact worst-case spectral-norm deviation on `[delta, 1]` and exact singular-value monotonicity/overshoot obstruction!
   - **Part C — `192D` Rotary-Free `v_j` Exact Block-64 Decomposition (`192 = 3 × 64` ⊗ `(1/2) H_4 ⊗ Had.16.3`):**
     - Prove in Pure-`Init` Lean 4.36.0 that `192 = 3 × 64` tiles **with zero padding/remainder** under `I_3 ⊗ ((1/2) H_4 ⊗ Had.16.3)` (exact `192×192` integer-scaled orthogonal block operator with exact `U^T` inverse, `0` BF16 orthogonality error, and `2x` tighter Walsh coherence `<=8` vs `H_64`), whereas power-of-two `H_256` forces `64` zero-padded dead channels (`33.3%` padding overhead!) and `H_128` leaves a `64D` unrotated remainder!
   - **Part D — Ready-to-Drop-In `wc-spec` Round 05 `cispo_loss.py` Blueprint:**
     - Write a clean, pure-Python/PyTorch-compatible `cispo_objective.py` (with zero-dependency exact-$\mathbb{Q}$ unit tests + `R5` controls verifying `GRPO` dead-zone vs `CISPO` gradient survival, `C_max < 1` turn weighting, and `G6` entropy-floor telemetry) so `wc-spec` Round 05 can adopt `CISPO` immediately!

## Rigor & Verification Gates
- Directory: `$HOME/Projects/expedition/studies/p396_cispo_muon_exact/` (standalone `lakefile.toml` with `0` packages, `Spec.lean`, `VerifyAxioms.lean`, `PREREGISTRATION.md`, `verify_p396.py`, `cispo_objective.py`, `test_p396.py`, `results.json`, `REPORT.md`).
- Live Lean 4.36.0 `lake build` + `leanchecker` `RC=0`, `#print axioms` strictly `Init.*` (`0` choice/sorry/ofReduceBool/trustCompiler).
- `3x -I -B` bit-identical (`single-thread BLAS`, RSS/wall to `stderr`, `r4=1/1`, `0` bare `assert`s, strict JSON `type(x) is int`, `>=15` R5 controls), `aletheia mutate` `100%` kill rate on `verify_p396.py`, and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/studies/p396_cispo_muon_exact" --safety-scan --prereg-check --lean-audit` (`0` findings).
- Write receipt `$HOME/Projects/expedition/scratch/P396_CISPO_MUON_RECEIPT.md` + SHA-256.

## Done Contract
Zero local GPU, bounded RAM (`nice -n 10`). Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, Lean thm count, Part A/B/C/D verdicts, `mutate` + `audit-check` receipt, receipt path + SHA-256) and `swarm_wait(since=<head>)` in the SAME final turn.
