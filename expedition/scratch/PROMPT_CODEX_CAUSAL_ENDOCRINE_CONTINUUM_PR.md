Build, formally prove in Pure-`Init` Lean 4 (`v4.36.0`, ZERO `Mathlib`, ZERO `sorry`, ZERO `axiom`, `#print axioms` strictly `[]`), verify with exact-`ℤ`/`ℚ` `3× -I`, and ship as a clean pull request on `Foundation-0/continuum` (branch `feat/causal-endocrine-gating`) a self-contained study in `studies/causal-endocrine-gating/` certifying **Causal Dual-Timescale Endocrine Gating (Prefix Causality, Discrete Schur–Cohn Stability, Chatter Suppression, and Exact Honest Nulls)**.

### 1. Workspace & Existing Verified Sources
- Clone `Foundation-0/continuum` cleanly on disk into `$HOME/.cache/aletheia-work/continuum_causal_endocrine` (do NOT clone into `/tmp/`, which is RAM-backed `tmpfs`!) from `main`, and create branch `feat/causal-endocrine-gating`.
- Keep ALL changes strictly inside `studies/causal-endocrine-gating/` (ZERO overlap with other open PRs on `Foundation-0/continuum`!).
- Read and build on the already-verified Stage-1 sources on disk:
  - `$HOME/Projects/expedition/studies/causal_endocrine_fv/CausalEndocrineGate.lean` (existing prototype Lean theorems to inspect, audit, upgrade to Pure-`Init` `v4.36.0` `[]` axioms, and extend!)
  - `$HOME/Projects/expedition/scratch/causal_endocrine_gating/verify_causal_endocrine_gating.py`
  - `$HOME/Projects/expedition/scratch/causal_endocrine_gating/CAUSAL_ENDOCRINE_GATING_CERT.json`
  Verify `verify_causal_endocrine_gating.py` runs `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) cleanly with `failures=0` (`15/15` checks, `DUAL_ENDOCRINE` cuts boundary chatter `59/59 -> 0/59`, glitch triggers `8 -> 0`, `3/3` negative kills, honest clean-step `c_sw=0` null, bit-identical JSON cert), zero bare `assert`s, zero floats in exact checks, and zero host paths or internal IDs.

### 2. Pure-`Init` Lean 4 (`v4.36.0`, `[]` Axioms) Formalization Architecture
Create a self-contained Lean 4 package inside `studies/causal-endocrine-gating/` with:
- `lean-toolchain`: `leanprover/lean4:v4.36.0`
- `lakefile.toml` with library `CausalEndocrine` and verification module `VerifyAxioms`
- Modular Pure-`Init` Lean files (`[]` axioms for EVERY public theorem — ZERO `propext`, ZERO `Classical.choice`, ZERO `Quot.sound`, ZERO `sorryAx`!):
  1. `CausalEndocrine/Arithmetic.lean`:
     - Constructive `Int` algebra & order lemmas (`[]` axioms) + exact cleared-denominator rational pair representation (`RatPair` / integer scaling so zero `ℚ` Mathlib dependency and zero classical axioms).
  2. `CausalEndocrine/PrefixCausality.lean`:
     - Formal definition of discrete-time causal state recurrence `g_{t+1} = step(g_t, u_t)` and gated output `y_t = gate(x_t, g_t)` over streams `Nat → Int`.
     - **Universal Prefix-Causality (Non-Anticipativity) Theorem:** If two input streams agree on all indices `s ≤ t` (`∀ s ≤ t, u1 s = u2 s ∧ x1 s = x2 s`), then the slow endocrine state `g_t` AND gated output `y_t` are **identically equal** for every horizon `t` (independent of arbitrary future perturbations at `s > t`, e.g., `T_0 ∈ {10, 25, 40}`!).
     - **Lookahead Violation Witness Theorem:** Formal counterexample showing a lookahead filter reading `u_{t+1}` strictly violates prefix causality on two streams agreeing through `t`.
  3. `CausalEndocrine/InvariantRegion.lean`:
     - Exact discrete-time slow-hormone EMA / convex update over integer denominators `D > 0` with step `0 < a ≤ D` (`ε = a / D ∈ (0, 1]`): `D * g_{t+1} = (D - a) * g_t + a * u_t`.
     - **Universal Bounded-Box Invariance Theorem:** If `lo ≤ g_0 ≤ hi` and `∀ t, lo ≤ u_t ≤ hi`, then `∀ t, lo ≤ g_t ≤ hi` (and similarly monotonicity / sign-preservation!).
     - **Overshoot / Unstable-Step Obstruction Theorem (`ε > 1`):** Constructive counterexample (`ε = 5/4`, i.e., `a = 5, D = 4`) proving invariant-box escape when step exceeds `1`!
     - **Glitch-Immunity Bound Theorem:** Starting from `g_0 = 0`, a single bounded impulse `|u_0| ≤ M` followed by `u_t = 0` produces `|g_t| ≤ ε M` for all `t ≥ 1`, guaranteeing zero false threshold crossings whenever `ε M < θ` (exact rational proof of why `DUAL_ENDOCRINE` achieves `8 -> 0` glitch triggers!).
  4. `CausalEndocrine/SchurCohn.lean`:
     - Exact discrete-time `2×2` coupled fast-slow linear system `A` with characteristic polynomial `P(z) = z^2 - τ z + δ` (cleared denominators `q > 0`).
     - **Exact Integer Schur–Cohn Stability Triangle Theorem:** Define the three exact Jury / Schur–Cohn stability margins `J1 := 1 - τ + δ` (`P(1) > 0`), `J2 := 1 + τ + δ` (`P(-1) > 0`), and `J3 := 1 - δ` (`|det| < 1`), and prove:
       - Equivalence with exact quadratic Lyapunov contraction / invariant norm decay on concrete coupled fast-slow systems (`a_f, a_s, K`),
       - **Exact Critical Coupling Threshold `K_crit = 25/4` Theorem** (matching the Stage-1 coupled system): prove `K < 25/4` satisfies all 3 strict Schur–Cohn inequalities (`J1 > 0 ∧ J2 > 0 ∧ J3 > 0`), `K = 25/4` hits the exact boundary `J = 0`, and `K = 7 > 25/4` strictly violates Schur–Cohn (proving divergence / instability!).
  5. `CausalEndocrine/HysteresisChatter.lean`:
     - Formal two-threshold hysteresis automaton `(θ_lo < θ_hi)` vs single-threshold memoryless fast gate `(θ)`.
     - **Zero-Chatter Deadband Theorem:** On any alternating boundary perturbation oscillating strictly inside `(θ_lo, θ_hi)`, the dual-timescale hysteresis gate makes **strictly `0` state switches** across arbitrary horizon `T`, whereas the single-threshold gate switches on **every step** (`T` switches -> formal proof of the `59/59 -> 0/59` chatter elimination!).
     - **Honest Clean-Step Null Theorem (`c_sw = 0`):** Formal witness proving that on a clean glitch-free step jump with zero switching penalty (`c_sw = 0`), a memoryless fast gate tracks the step with strictly `0` lag while a slow gate incurs positive lag `> 0` (exact formalization of the honest scope boundary!).
  6. `VerifyAxioms.lean`:
     - Imports `CausalEndocrine` and runs `#print axioms` on EVERY public theorem, confirming ZERO axioms (`[]`) across 100% of public theorems!

### 3. Verification Gates (MUST ALL PASS BEFORE PUSHING!)
1. **Lean Build & Kernel Replay (ALWAYS wrap under `flock /tmp/lean_build.lock`, NO `-j 1`!):**
   - `flock /tmp/lean_build.lock bash -lc 'cd "$HOME/.cache/aletheia-work/continuum_causal_endocrine/studies/causal-endocrine-gating" && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh CausalEndocrine && lake env "$HOME/.local/bin/leanchecker" --fresh VerifyAxioms'`
   - Confirm `lake build` exit `0`, **0 warnings**, `leanchecker --fresh` exit `0`, and `100%` of public theorems have `[]` axioms!
2. **Python `3× -I` Parity:**
   - Run `verify_causal_endocrine_gating.py` under `-I -B`, `-I -O -B`, `-I -B -W error`, confirming `15/15` checks (`failures=0`) and bit-identical `CAUSAL_ENDOCRINE_GATING_CERT.json` SHA-256!
3. **Documentation (`apros` / Hygiene) & `SHA256SUMS`:**
   - Write clear, concise `studies/causal-endocrine-gating/README.md` (author: Ahraz Arifuddin; direct mathematical prose, ZERO internal IDs like `Rank 13`/`HWI-*`/`EXP-*`/`SOP-*`/`LPI-*`, ZERO AI/vendor/CLI mentions, ZERO `/home/<user>` paths).
   - Add `.gitignore` (`.lake/`, `__pycache__/`), generate `SHA256SUMS` covering all tracked study files, and verify `sha256sum -c SHA256SUMS` passes `100%`.
4. **Safety & Hygiene Audit:**
   - Run `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check "$HOME/.cache/aletheia-work/continuum_causal_endocrine/studies/causal-endocrine-gating"` and confirm `PASS` (`0` leaks, `0` bare asserts, `0` pycache).
5. **Commit, Push & Open PR on `Foundation-0/continuum`:**
   - Commit cleanly (NO AI mentions or `Co-Authored-By` trailers!), push standalone (`git push -q -u origin feat/causal-endocrine-gating`), and open PR standalone (`gh pr create --repo Foundation-0/continuum --head feat/causal-endocrine-gating --base main --title "Add Pure-Init Lean 4 and exact rational causal endocrine gating study" --body "..."`).
6. **Receipt:** Write concise key=value receipt to `$HOME/Projects/expedition/scratch/causal_endocrine_continuum_pr_receipt.txt`:
   `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THEOREM_COUNT=...`, `AXIOMS=[]`, `LEAN_BUILD_RC=0`, `LEAN_WARNINGS=0`, `VERIFY_AXIOMS_RC=0`, `LEANCHECKER_RC=0`, `PY_3X_CHECKS=...`, `CERT_SHA256=...`, `AUDIT_CHECK=...`, `SHA256SUMS_STATUS=...`.
