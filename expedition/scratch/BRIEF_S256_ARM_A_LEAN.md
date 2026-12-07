# Task: Build & Verify Track S256 / EXP-Q123 Arm A (Pure-Init Lean 4 Series-Parallel Effective Resistance & Lyapunov Proofs)

Work strictly as ONE agent. Use `PYTHONDONTWRITEBYTECODE=1`. Zero raw user home paths (`$HOME/...` or relative paths only).
Do NOT edit `AUDIT_LOG.md`, `EXPERIMENTATION_QUEUE.md`, `track-s254*`, or `track-s255*`.

## Reference Preregistration
Read `$HOME/Projects/expedition/track-s256-resistance-solg-lean/PREREG_Q123.md` (Arm A section, locked SHA-256 `79246628e137`) first.

## Objectives (100% Pure-Init Lean 4 — Zero Mathlib, Zero Float, Zero Sorry!)
Create `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_a_lean/` containing a self-contained pure-`Init` Lean 4 package (`lakefile.toml` with zero external packages, `lean-toolchain` matching the installed `lean --version`, `S256Resistance.lean`, `VerifyAxioms.lean`):

1. **Exact Positive Rational Arithmetic (`PosRat`):**
   - `structure PosRat where num : Nat; den : Nat; hnum : 0 < num; hden : 0 < den`
   - Order relation `PosRat.le (a b : PosRat) : Prop := a.num * b.den <= b.num * a.den` and strict `PosRat.lt (a b : PosRat) : Prop := a.num * b.den < b.num * a.den`
   - Exact operators (NO `Float`, NO `Int` division truncation bugs):
     - `series (a b : PosRat) : PosRat` (exact `a + b = (a.num * b.den + b.num * a.den) / (a.den * b.den)`)
     - `parallel (a b : PosRat) : PosRat` (exact harmonic effective resistance `(a * b) / (a + b) = (a.num * b.num) / (a.num * b.den + b.num * a.den)` — notice how cleanly the denominators cancel!)
   - **AND-OR Proof/Circuit Tree (`RTree`):**
     - `inductive RTree | leaf (r : PosRat) | andNode (l r : RTree) | orNode (l r : RTree)`
     - `effRes : RTree -> PosRat` (`leaf r => r`, `andNode l r => series (effRes l) (effRes r)`, `orNode l r => parallel (effRes l) (effRes r)`)
     - Pointwise resistance dominance `treeLe : RTree -> RTree -> Prop` (same topology, leaf-wise `PosRat.le`).

2. **Machine-Checked Pure-`Init` Theorems (NO `sorry`, NO `axiom`, NO `native_decide`, NO `Float`!):**
   Prove ALL of the following cleanly using standard Lean 4 `Init` tactics (`omega`, `simp`, `Nat.mul_*`, induction):
   - `PosRat.le_refl`, `PosRat.le_trans`, `PosRat.lt_imp_le`
   - `series_comm`, `parallel_comm` (equivalence up to `PosRat.eq`: `a.num * b.den = b.num * a.den`)
   - `series_assoc`, `parallel_assoc` (exact algebraic associativity!)
   - `parallel_lt_left` & `parallel_lt_right`: strict parallel gain `parallel a b < a` and `parallel a b < b` for ALL positive `a, b`!
   - `parallel_le_left` & `parallel_le_right`: adding an OR-branch NEVER increases effective resistance!
   - `series_gt_left` & `series_gt_right`: adding an AND-subgoal STRICTLY increases effective resistance!
   - `series_mono` & `parallel_mono`: monotonicity in both arguments!
   - **`effRes_mono` (Exact Thomson-Rayleigh Monotonicity Theorem on Arbitrary Finite AND-OR Trees):** `treeLe t1 t2 -> PosRat.le (effRes t1) (effRes t2)`!
   - **`backpressure_strict_and` & `backpressure_lyapunov_or` (Reflected Back-Pressure / Discrete Lyapunov Theorems):**
     - Raising resistance along any child of an `andNode` STRICTLY raises effective resistance (`PosRat.lt`).
     - Raising resistance along either child of an `orNode` STRICTLY raises effective resistance (`PosRat.lt`) — proving that reflected back-pressure on ANY leaf strictly propagates to the root (zero silent saturation in finite trees)!
     - Adding a new parallel channel to any subgoal strictly lowers root effective resistance (`add_or_branch_strict_drop`).
   - **`physarum_erosion_strict_drop`:** Strictly reducing a leaf's resistance (channel erosion `r' < r`) strictly lowers `effRes` on ANY finite `RTree` (`treeStrictDrop` -> `PosRat.lt (effRes t') (effRes t)`), proving strict Lyapunov descent!

3. **Live Axiom Verification (`VerifyAxioms.lean`):**
   - `#print axioms` on EVERY major theorem listed above.
   - Verify via `lake env lean VerifyAxioms.lean` that ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler` appear — ONLY standard `Init` axioms (`propext`, `Quot.sound`, `Classical.choice`, or empty)!

4. **Test Suite, R5 Negative Control, Report, & Safety Scan:**
   - Write `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_a_lean/test_arm_a_lean.py` (`unittest`, `0` bare `assert`s) verifying:
     - Live `lake env lean S256Resistance.lean` and `lake env lean VerifyAxioms.lean` (`rc == 0`).
     - Zero `sorry`/`admit`/`axiom`/`native_decide`/`Float`/`Mathlib` in source files.
     - Parsed `#print axioms` output strictly subset of `{propext, Quot.sound, Classical.choice}` for all theorems.
     - **R5 Negative Control:** Write an ephemeral negative-control `.lean` in `/tmp` trying to prove `series a b <= a` (swapping `parallel` for `series`) and verify live `lean` REJECTS it (`rc != 0`)!
     - Independent Python exact-`fractions.Fraction` oracle cross-checking `effRes` on 50 random finite AND-OR trees against Lean `#eval` / exact formula!
   - Pass **3x `-I`** (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Write `ARM_A_VERDICT.json` and publication-grade `ARM_A_REPORT.md` (`0` raw home paths, Law-4 `N0/N1` honest attribution).
   - Remove `.lake/build` artifacts ONLY? Wait: keep `arm_a_lean/` clean of any huge binaries/ELF files (check `audit-check --safety-scan` on `arm_a_lean` — do NOT run `lake build` if it leaves `.olean` binaries that trip workspace hygiene, use `lean` / `lake env lean` directly on the `.lean` files or clean `.lake` before `audit-check` so `ELF=0` and `audit-check --safety-scan` PASSES!).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_a_lean" --safety-scan` -> must PASS!
   - Write concise `<=18` line receipt `$HOME/Projects/expedition/scratch/S256_ARM_A_LEAN_RECEIPT.md` with theorem count, live `#print axioms` summary, R5 negative control result, `3x -I` pass counts, `audit-check` status, and SHA-256 hashes.
