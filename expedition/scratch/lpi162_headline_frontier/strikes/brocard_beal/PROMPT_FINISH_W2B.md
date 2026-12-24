# W2-B Finisher: Brocard's Problem (1876) + Fermat–Catalan & Beal in Lean 4.36.0

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/brocard_beal`
Prebuilt `abc-lean` repo (DO NOT edit it, DO NOT run `lake build` on Mathlib): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo` (commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, Lean `v4.36.0`).

## Exact Objectives
1. **Inspect & Finish `BrocardBound.lean`** (already started at `./BrocardBound.lean`, ~11 KB):
   - Check what it currently proves (effective bound on `n` for `n! + 1 = m^2` and finiteness of Brocard solutions via `Theorems.abc_explicit`).
   - Check how `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/hall_pillai/HallPillai.lean` and `../wieferich/WieferichCount.lean` import `Theorems.Abc` and compile with `LEAN_PATH` + `lean -o` + `leanchecker -v` (fast, zero Mathlib rebuild!).
   - Fix any errors in `BrocardBound.lean` so it compiles with Lean `v4.36.0` exit `0`, passes module replay `leanchecker -v BrocardBound` exit `0`, has `0 sorry`, `0 admit`, `0` custom `axiom`, and `#print axioms` on every exported theorem prints ONLY a subset of `[propext, Classical.choice, Quot.sound]`.
   - Ensure there is zero vacuity: check all hypotheses carefully (`n! + 1 = m^2` has solutions `n = 4, 5, 7`, so any claimed upper bound `N₀` MUST satisfy `N₀ ≥ 7`).

2. **Write, Compile & Verify `FermatCatalanBeal.lean`** (new file in this directory):
   - First check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/src/Theorems/` to see what `abc-lean` already proves (e.g., whether Fermat's Last Theorem or `FermatLastTheorem` is already there; do NOT duplicate existing theorems — import them if helpful for the `(3,3,3)` Beal corner case, or check `fermatLastTheoremThree` in Mathlib!).
   - Prove **Effective Fermat–Catalan (`1/p + 1/q + 1/r < 1`)**:
     - Exact elementary lemma: for `p, q, r : ℕ` with `p ≥ 2`, `q ≥ 2`, `r ≥ 2` and `(1 : ℚ)/p + 1/q + 1/r < 1` (or equivalently `q*r + p*r + p*q < p*q*r`), we have `(1 : ℚ)/p + 1/q + 1/r ≤ 41/42` (sharp at `(2, 3, 7)`).
     - Using `Theorems.abc_explicit n` (pick clean `n`, e.g., `n = 83` so `ε = 1/84`, leaving exponent margin `1/42 - 1/84 = 1/84`, or sharper), prove an **explicit upper bound** on `z^r` for ALL coprime positive solutions `x^p + y^q = z^r` (`x, y, z ≥ 1`, `Nat.Coprime x y` or `Nat.Coprime (x^p) (y^q)`), AND prove **finiteness** of:
       (a) the set of coprime power triples `{(a, b, c) : ℕ × ℕ × ℕ | ∃ x y z p q r, x ≥ 1 ∧ y ≥ 1 ∧ z ≥ 1 ∧ p ≥ 2 ∧ q ≥ 2 ∧ r ≥ 2 ∧ q*r + p*r + p*q < p*q*r ∧ Nat.Coprime (x^p) (y^q) ∧ a = x^p ∧ b = y^q ∧ c = z^r ∧ a + b = c}`; AND
       (b) the set of nontrivial coprime tuples `{(x, y, z, p, q, r) | x ≥ 2 ∧ y ≥ 2 ∧ z ≥ 2 ∧ p ≥ 2 ∧ q ≥ 2 ∧ r ≥ 2 ∧ q*r + p*r + p*q < p*q*r ∧ Nat.Coprime x y ∧ x^p + y^q = z^r}`.
   - Prove **Effective Beal Conjecture (`p, q, r ≥ 3`)**:
     - Exact elementary lemma: for `p, q, r ≥ 3` with `(p, q, r) ≠ (3, 3, 3)`, we have `(1 : ℚ)/p + 1/q + 1/r ≤ 11/12` (sharp at `(3, 3, 4)`).
     - Prove the sharper **explicit upper bound** on `z^r` for all coprime `x^p + y^q = z^r` with `p, q, r ≥ 3`, `(p, q, r) ≠ (3, 3, 3)` (using e.g. `n = 23`, `ε = 1/24`, margin `1/24`, giving much tighter bound than general Fermat–Catalan!).
     - Rule out `(3, 3, 3)` as well (via `abc-lean` FLT theorem if present, or Mathlib's `fermatLastTheoremThree` / `FermatLastTheoremFor 3`) so we ALSO export the clean unconditional-in-`(p,q,r)` **Effective Beal Finiteness Theorem**: for ALL `p, q, r ≥ 3`, the set of coprime positive solutions `(x, y, z, p, q, r)` (`x, y, z ≥ 1`, `Nat.Coprime x y`, `x^p + y^q = z^r`) — note `x,y,z ≥ 1` since `1^p + 1^q = 2` is not a cube/higher power! — is **explicitly bounded and `.Finite`**! (Be careful about `x = 1` or `y = 1`: `1^p + y^q = z^r` has `p` unconstrained if `x = 1`; check Mihăilescu/Catalan or require `x ≥ 2, y ≥ 2` for `(x,y,z,p,q,r)` tuple finiteness while proving explicit bound on `z^r` for all `x, y, z ≥ 1` and finiteness of triples `(x^p, y^q, z^r)` for all `x, y, z ≥ 1`!).
   - Compile with Lean `v4.36.0`, verify `leanchecker -v FermatCatalanBeal` exit `0`, `#print axioms` ONLY `[propext, Classical.choice, Quot.sound]`, `0 sorry`, `0 admit`, `0` custom `axiom`.

3. **Standalone Exact Python Verifier (`verify_brocard_beal_bounds.py`)**:
   - Use ONLY `fractions.Fraction`, `math`, `sys` (zero floats, zero bare `assert`s — use explicit `if not ...: raise RuntimeError(...)`).
   - Independently verify:
     - Brocard small solutions `n = 4, 5, 7` (`4!+1=5^2`, `5!+1=11^2`, `7!+1=71^2`) and no other solutions for `n ≤ 200` (exact integer `isqrt` check), plus exact algebraic exponent check matching `BrocardBound.lean`.
     - Exact finite enumeration proof of the `(2, 3, 7) → 41/42` hyperbolic maximum over `p, q, r ≥ 2` and `(3, 3, 4) → 11/12` Beal maximum over `p, q, r ≥ 3`, `(p, q, r) ≠ (3, 3, 3)`.
     - Known Fermat–Catalan coprime solutions (e.g. `1^p + 2^3 = 3^2`, `2^5 + 7^2 = 3^4`, `7^3 + 13^2 = 2^9`, `2^7 + 17^3 = 71^2`, `3^5 + 11^4 = 122^2`, `17^7 + 76271^3 = 21063928^2`, `1414^3 + 2213459^2 = 65^7`, `9262^3 + 15312283^2 = 113^7`, `43^8 + 96222^3 = 30042907^2`, `33^8 + 1549034^2 = 15613^3`) all satisfy `1/p + 1/q + 1/r < 1` and coprimality (sanity check against vacuity!).
   - Run 3× R4 parity: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (all exit `0`).

4. **Compact Summary (`SUMMARY_BROCARD_BEAL.md`, `<=30` lines)**:
   - Exact Lean signatures, explicit constants, `#print axioms` lists, `lean` + `leanchecker -v` exit codes, Law-4 dependency note (`Theorems.Abc` from `lsernau/abc-lean@6b1a33c1a32933e35fb9584b09ac00f74f4eea16`), Python 3× R4 PASS line, and SHA-256 hashes of `BrocardBound.lean`, `FermatCatalanBeal.lean`, and `verify_brocard_beal_bounds.py`.

## Guardrails
- Do NOT run `lake build` on Mathlib. Reuse the prebuilt `.olean` cache in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/.lake/build/lib/lean` (check how `../hall_pillai/` compiled if needed).
- Do NOT modify anything inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo`.
- Do NOT use `sorry`, `admit`, `axiom`, or `native_decide`.
