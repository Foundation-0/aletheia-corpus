# Brief: `HBRI` Terminal-End Pull (`SOP-22`) — Pure-`Init` Lean `4.36.0` Formalization (`[]` Zero Axioms, `leanchecker RC=0`)

## Objective
`HBRI` Stage-1 just passed Blinded Tier-P1 R3 Audit (`PASS`, `P0: 0 | P1: 0`, `AUDIT_HBRI_STAGE1_R3_DEC05.md`, `PY:0de61ca7`, `REPORT:dc32a9c0`). Per **SOP-22 (Terminal End)**, pull `HBRI` from verified Stage-1 exact-$\mathbb{Q}$ Python into a **standalone Pure-`Init` Lean `4.36.0` formal proof package** under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hbri_lean4/` (matching the exact style & zero-axiom purity of `Foundation-0/aletheia-frontier-specs`, ready for blinded audit and subsequent merge into `aletheia-frontier-specs`!).

## Exact Theorems to Formalize (Pure-`Init` Lean `4.36.0`, `0` `sorry`, `0` Mathlib, `[]` Axioms!)
Read `REPORT:dc32a9c0` (the HBRI Stage-1 report) in `<=120L` slices and formalize clean, non-vacuous, **general parametric theorems (NOT only concrete toy checks, PLUS exact witnessed separation theorems!)**:
1. **Theorem Family 1 — Balanced Whitening & Gauge-Invariant Procrustes Alignment:**
   - Exact algebraic invariance of balanced-whitened cross-covariance / quadratic-form residual under orthogonal gauge transformations (parametric over integer/rational vectors/matrices, zero `decide`-only trivialities!).
   - Exact constructive proof of the `Omega = I_4, r = 2` separation theorem (`||T_HBRI - T_CCA||^2 = 0` vs `||T_varPCA - T_CCA||^2 = 4`, proving canonical balanced truncation strictly dominates naive variance-PCA truncation under high-variance nuisance!).
2. **Theorem Family 2 — Exact CSR Sparse-Edit Non-Interference & 2-Hop Composition Soundness:**
   - Formalize the CSR sparse relation operator (`csrMatVec` / `csrCompose`) parametrically over arbitrary sparse edge tables & row ranges!
   - **General Theorem:** Editing an entry `(u, v)` in relation `r` leaves EVERY query `(u', r')` with `(u', r') != (u, r)` (1-hop) and every 2-hop query whose intermediate support avoids `u` **provably bit-exact invariant (`0` spillover)**, while strictly updating the edited target path!
   - **Contrast Obstruction:** Prove existence of a dense rank-1/ridge memory update that inevitably perturbs non-orthogonal untouched keys (matching the `16/21` dense vs `0/21` CSR separation!).
3. **Theorem Family 3 — Bottleneck Holonomy Obstruction (Plato's Key Bridge Curvature):**
   - Formalize linear transport around a hub cycle `A -> H -> B -> H -> A` (`T_hb`, `T_bh`) parametrically.
   - **General Exact Recovery Theorem:** When the hub bottleneck preserves the faithful subspace (`T_bh ∘ T_hb = id` on `S`), closed-loop holonomy around any cycle vanishes identically (`holonomy = 0`).
   - **General Rank-Deficiency / Bottleneck Obstruction Theorem:** Prove that whenever a hub map factors through a strictly smaller dimension (`d_hub < d_true`, e.g., pigeonhole / kernel non-triviality over $\mathbb{Q}$!), there ALWAYS exists a nonzero factual vector in `ker(T_hb)` whose round-trip reconstruction error is strictly positive (`holonomy > 0`), PLUS exact verification of the `6 -> 4 -> 6` non-identity witness (`||T_bh T_hb - I_4||^2 = 2`)!

## Mandatory Purity & Verification Gates (SOP-11 Lean Rules!)
- **Pure-`Init` Lean `4.36.0` ONLY** (`lakefile.toml` with `0` external packages, `0` Mathlib, `0` `import Lean*`, `0` `Grind.BVDecide`, `0` `sorry`/`admit`/`unsafe`/`opaque`/`elab`/`syntax`/`run_cmd`/`set_option`).
- Include `VerifyAxioms.lean` running `#print axioms` on EVERY single theorem: MUST output ONLY `[]` (or at most standard `propext`/`Quot.sound` ONLY if strictly needed — aim for **`[]` ZERO AXIOMS** on every theorem!).
- Run `lake build` (`RC=0`, `0` warnings) AND live **`leanchecker`** (`RC=0`)!
- Verify `3x` clean build determinism & `audit-check --safety-scan` PASS on `scratch/hbri_lean4/` and receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HBRI_LEAN4_FORMALIZATION_RECEIPT.md` (`0` host path leaks, `0` internal IDs in Lean source comments so it's clean for `aletheia-frontier-specs`!).
- Do NOT modify `Foundation-0/aletheia-frontier-specs` directly yet (stage cleanly in `scratch/hbri_lean4/` for blinded audit first!).

## Done Criteria
- In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (theorem count, axiom set `[]`, `lake build` & `leanchecker RC=0`, receipt path + SHA-256) AND call `swarm_wait(since=<head>)` in the same turn.
