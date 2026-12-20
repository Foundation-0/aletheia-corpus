# Task: `math0#291` Strike 2 — Deep T3 Source-Level Fidelity & Vacuity Audit of the 1,405-Module Hasse–Weil Closure

Auto-dispatched per `LPI-200` (`Foundation-0/math0` PR `#291`, head `cd2afeb9`). `task-69072` confirmed `0 sorry/admit/axiom/native_decide` syntactically across all 14,028 `.lean` files in `bsd-further@1446e4a` and verified the exact 1,405-module import closure of `hasse-weil/HasseWeilRat.lean`, but flagged **T3 source-level fidelity** as the primary open risk (inheriting Portal 718 vacuity risk).

## Objective
Audit the **mathematical substance and definitional fidelity** of `hasse-weil/HasseWeilRat.lean` and the load-bearing chain inside its 1,405-module import closure in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/bsd-further` (or `pr291_repo`!).

## Hard Rules
- **STRICTLY READ-ONLY** inside `pr291_repo` and `bsd-further` (do NOT modify files, run `lake build`, or comment/push on GitHub).
- Zero skimming: trace the ACTUAL Lean source definitions and proof terms from the top-level theorem in `HasseWeilRat.lean` all the way down to Mathlib primitives!

## Specific Adversarial Checks (Portal 718 / T3 Vacuity Checklist)
1. **Top-Level Statement Audit (`HasseWeilRat.lean`):**
   - Does the final theorem quantify over ALL elliptic curves $E/\mathbb{Q}$ (`WeierstrassCurve ℚ` with `Δ ≠ 0` / nonsingular), or is there an implicit restriction (e.g., semistable only, good reduction at 2/3, specific conductor class, or hidden structure field carrying the conclusion as an assumption)?
   - Check EVERY hypothesis and typeclass argument of the top-level theorem (`HasseWeilRat`) and every definition it unfolds!
2. **Definition Fidelity Audit (Zero Smuggling / Zero Redefinition of $L(E, s)$):**
   - Does the theorem prove analytic continuation & functional equation for the **genuine** Hasse–Weil $L$-function defined via point-counts $a_p = p + 1 - \#E(\mathbb{F}_p)$ (and bad-prime Euler factors for multiplicative/additive reduction) matching Mathlib's `LSeries` / `WeierstrassCurve`, OR does it substitute a custom/stubbed `LFunction` that already bakes in modularity, holomorphic continuation, or a dummy Euler product?
   - Trace the proof spine: how does the 1,405-module closure actually prove Hasse–Weil over $\mathbb{Q}$? Does it invoke modularity (Breuil–Conrad–Diamond–Taylor / Wiles–Taylor–Wiles + Hecke $L$-function continuation), OR a custom modularity axiom/typeclass, OR an internal shortcut? Map the top 10–15 load-bearing milestone theorems along the DAG from `HasseWeilRat` down to Mathlib!
3. **Hidden Vacuity / Degenerate-Object Hunt:**
   - Check for `def`/`structure` fields with tautological defaults, `Classical.choose` over empty/trivial sets, `0 = 0` or `∃ f, Differentiable ℂ f` without matching `LSeries` on $\mathrm{Re}(s) > 3/2$, mismatched sign/conductor/gamma factor, or `noncomputable def` stubs.
4. **Independent Exact-$\mathbb{Q}$ / AST Consistency Check (`3× R4`):**
   - Write a small zero-float, zero-bare-assert Python audit script `scratch/portals/math0_pr291/audit_hw_t3_fidelity.py` that programmatically checks the 1,405-module closure for: custom `axiom`, `sorry`, `admit`, `opaque`, `implemented_by`, `extern`, `unsafe`, `partial`, `native_decide`, `set_option ... false` / `debug.skipKernelTC`, and counts non-Mathlib definitions referenced directly by the top-level theorem's signature. Run `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`).
5. **Ledger Update:**
   - Append your verified T3 fidelity verdict & `3× R4` SHA-256 to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` and update `EXP-Q-LPI200-MATH0-PR291-BSD` in `cartography/EXPERIMENTATION_QUEUE.md`.

## Output
1. Full T3 audit report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/STRIKE2_HW_T3_FIDELITY_AUDIT.md`
2. Concise `<=30`-line receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_PR291_STRIKE2_T3_FIDELITY.md` starting with **`T3_VERDICT=SOUND_GENUINE`** or **`T3_VERDICT=VACUOUS_OR_DEFECTIVE`** or **`T3_VERDICT=CONDITIONAL_PARTIAL`** (with exact file:line citations for EVERY milestone theorem and any defect/gap found, plus `3× R4` SHA-256!).
