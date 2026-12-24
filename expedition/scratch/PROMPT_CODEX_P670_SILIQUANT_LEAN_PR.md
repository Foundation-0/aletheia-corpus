# Task: Pure-Init Lean 4.36.0 Formalization + PR to Moissanite-Labs/siliquant — Exact INT4 vs FP4 (E2M1) Crest-Factor Crossover & FWHT Dual-Inversion Theorem

You are executing a clean **`V0` 1-pass deterministic ship** to **`Moissanite-Labs/siliquant`** (branch `studies/int4-fp4-crest-crossover`, folder `studies/int4-fp4-crest-crossover/`).
Strictly non-Claude (`H4` clean).

## Verified Ground Truth Already on Disk
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p670_int4_fp4_crossover/verify_p670_int4_fp4_crossover.py` (exact `int`/`fractions.Fraction`, 0 floats, 0 bare asserts, `audit-check` 0 leaks!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p670_int4_fp4_crossover/P670_INT4_FP4_CERT.json` (SHA-256 `de2aab06bdc0735d87e7b7714275cc23cb816b4847532deba290f6cdbe471a40`, bit-identical across `3x -I`, `all_checks_passed: true`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p670_int4_fp4_crossover/FINDINGS.md`

## Exact Deliverables (Zero Mathlib, Pure-Init Lean 4.36.0, `#print axioms []`, `leanchecker --fresh RC=0`)
1. **Fresh Repo Clone:**
   - Clone `https://github.com/Moissanite-Labs/siliquant` (`--depth 1`) into `/tmp/siliquant_p670_v0`, checkout new branch `studies/int4-fp4-crest-crossover`, and create `studies/int4-fp4-crest-crossover/` (do NOT modify any files touched by open PR `#189`).
2. **Copy & Re-Verify Exact-Q Verifier (`3x -I` + `audit-check` 0 failures!):**
   - Copy `verify_p670_int4_fp4_crossover.py` -> `studies/int4-fp4-crest-crossover/verify_int4_fp4_crossover.py` (clean any internal IDs like `P670`/`SOP-*`/`Track *`/`LPI-*`; keep relative output path `INT4_FP4_CROSSOVER_CERT.json`, 0 `/home/` paths).
   - Run `3x -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) inside `studies/int4-fp4-crest-crossover/` and verify bit-identical SHA-256 of `INT4_FP4_CROSSOVER_CERT.json` (`all_checks_passed: true`).
3. **Pure-Init Lean 4.36.0 Formalization (`studies/int4-fp4-crest-crossover/lean/Int4Fp4Crossover.lean`):**
   - `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`), `lean/lakefile.lean` (Pure-Init library `Int4Fp4Crossover`).
   - **STRICT RULES:** Pure `Init` ONLY, **ZERO `sorry`**, **ZERO `native_decide`**, **ZERO axioms** (`#print axioms` strictly `does not depend on any axioms` `[]` for every theorem!).
   - Formalize exact integer/scaled-rational theorems:
     1. **Uniform `[-1, 1]` Exact MSE Ratio (`INT4` vs `FP4 E2M1`):** Formalize the exact piecewise-quadratic integral MSE over the 15 symmetric INT4 levels (`k/7`) and 15 symmetric FP4 E2M1 levels (`{0, ±1/12, ±1/6, ±1/4, ±1/3, ±1/2, ±2/3, ±1}`), proving `MSE_INT4 = 1/588`, `MSE_FP4 = 7/1728`, and exact ratio `MSE_FP4 / MSE_INT4 = 343/144 > 2` (exact integer cross-multiplication: `7 * 588 = 4116`, `1 * 1728 = 1728`, `4116 / 1728 = 343 / 144`, `1728 < 4116`!).
     2. **Spike+Bulk Exact Crossover Surd Bracket & Sign-Change Certificate:** Formalize the defining quadratic polynomial $Q(r) = 56448 r^2 - 77952 r + \dots$ (verify exact coefficients directly from `P670_INT4_FP4_CERT.json`!) on $(9/14, 11/14)$, proving:
        - Exact non-square discriminant `16144128` (strict bracket $4017^2 < 16144128 < 4018^2$, proving $r_* \notin \mathbb{Q}$ — it is a genuine irrational quadratic surd!),
        - Tight rational bracket $r_* \in (761/1000, 762/1000)$ (or sharper),
        - Strict sign flip: at $r = 2/3 < r_*$, `MSE_FP4(2/3) < MSE_INT4(2/3)` (`FP4` wins!), while at $r = 4/5 > r_*$, `MSE_INT4(4/5) < MSE_FP4(4/5)` (`INT4` wins!).
     3. **Exact Hadamard (`FWHT`) Regime Flip & Dual-Inversion Theorem (`d = 16`):**
        - Define exact integer Sylvester Hadamard transform `H16 : List Int -> List Int` (using exact `±1` entries, proving exact Parseval identity `sumSq (H16 w) = 16 * sumSq w` symbolically or for arbitrary 16-tuples!).
        - Certify **Forward Regime Flip** on the spiky witness `w`: `err_FP4(w) < err_INT4(w)` (`0 < 375/49`) BEFORE FWHT, and `err_INT4(H16 w) < err_FP4(H16 w)` (`240/49 < 60`) AFTER FWHT!
        - Certify **Dual Inversion (Non-Collapse)** on the INT4-aligned ramp `w = [7,6,...,1]` (check exact 16-entry vector from `P670_INT4_FP4_CERT.json`!): `err_INT4(w) < err_FP4(w)` (`88/49 < 32/9`) BEFORE FWHT, and `err_FP4(H16 w) < err_INT4(H16 w)` (`128/9 < 1408/49`) AFTER FWHT!
     4. **Exact `FH-MFQ` vs Unweighted Euclidean Selector Counterexample & `PC-WSC` Damping Stabilization:**
        - Formalize exact quadratic form `quadLoss H dw` and certify the exact 16-dim witness `[1, 5/6 × 14, 1/10]` showing: (a) Euclidean MSE strictly prefers `INT4` over `FP4`, (b) Hessian loss `L_H` strictly prefers `FP4` over `INT4` (`1669/6 < 1620007/882`, `>6.5×` improvement!), and (c) `PC-WSC` damping `H + (3/20) I` strictly shrinks the decision margin (`219938209/141120 < 687332/441`)!
   - **Serialize Lean build with `flock /tmp/lean_build.lock`** (NO `-j 1` on Lean 4.36.0!):
     ```bash
     flock /tmp/lean_build.lock bash -lc 'cd /tmp/siliquant_p670_v0/studies/int4-fp4-crest-crossover/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh Int4Fp4Crossover'
     ```
   - Confirm `#print axioms` prints **ZERO axioms** (`does not depend on any axioms`) for EVERY top-level theorem!
4. **Clean `README.md` (`apros` voice), Audit, Push & Open PR:**
   - Write crisp, grounded `studies/int4-fp4-crest-crossover/README.md` (zero internal IDs like `P670`/`SOP-*`/`Track *`/`LPI-*`, zero host paths, zero AI/vendor/model mentions; cite `arXiv:2612.20546` cleanly as empirical context for `FH-MFQ`).
   - Run `"$HOME/.local/bin/aletheia" audit-check <file> --safety-scan` on EVERY staged file (`0` failures, `0` leaks!).
   - Commit on `studies/int4-fp4-crest-crossover`, push standalone (`git -C /tmp/siliquant_p670_v0 push -u origin studies/int4-fp4-crest-crossover`), and open PR on `Moissanite-Labs/siliquant` (`gh pr create --repo Moissanite-Labs/siliquant ...`).
   - Write receipt (PR URL, commit SHA, theorem count, axiom check `[]`, `leanchecker` RC, `3x -I` SHA-256, `audit-check` verdict) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p670_siliquant_lean_pr_receipt.txt`.
