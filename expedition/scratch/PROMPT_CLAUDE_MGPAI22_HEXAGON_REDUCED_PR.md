# Task: Constructive Gauss Reduction & Dickson Local Obstructions for `mgpai22/math` (`hexagon-forms`)

Working directory: `$HOME/.cache/aletheia-work/mgpai22_hexagon_reduced` (branch `feat/hexagon-forms-gauss-reduction`).

## Mathematical Goal
Close the documented gap in `math-sprint/results/hexagon-forms/REVIEW.md` ("Lean does not construct the finite list of classes") without modifying or weakening ANY existing declaration in `HexagonForms`:

1. Read `math-sprint/results/hexagon-forms/lean/HexagonForms.lean`, `HexagonForms/Forms.lean`, `HexagonForms/Mass.lean`, `Audit.lean`, `standalone.py`, and `replay.sh`.
2. Create `math-sprint/results/hexagon-forms/lean/HexagonForms/Reduced.lean` matching the exact module style (`module`, `public import HexagonForms.Mass`, `@[expose] public section`, `namespace HexagonForms`).
   **CRITICAL:** Never write the words `sorry`, `admit`, `axiom`, or `native_decide` anywhere in the file (not even in comments—`standalone.py` regex-checks for those words!).
   Prove:
   - `def Reduced (D : ℤ) (f : Form) : Prop := valid D f ∧ -f.A < f.B ∧ f.B ≤ f.A ∧ f.A ≤ f.C ∧ (f.A = f.C → 0 ≤ f.B)` (with computable `Decidable` instance) and `abbrev ReducedForm (D : ℤ) := { f : Form // Reduced D f }`.
   - `instance (D : ℤ) : Fintype (ReducedForm D)` (explicit `Finset` via `3 * f.A ^ 2 ≤ 4 * f.A * f.C - f.B ^ 2 = D`, giving `1 ≤ f.A ≤ D`, `-D ≤ f.B ≤ D`, `1 ≤ f.C ≤ D`; empty when `D ≤ 0`).
   - `theorem reduced_representatives {D : ℤ} (pos : 0 < D) : Representatives D (Subtype.val : ReducedForm D → Form)`:
     - `good`: immediate from `Reduced`.
     - `cover`: well-founded induction on `f.A.toNat` using `change f 1 0 k 1` (shifts `B` into `(-A, A]` while preserving `A`) and `change f 0 (-1) 1 0` (swaps `(A, B, C)` to `(C, -B, A)`, strictly reducing `A` when `C < A`, and fixing `B < 0` when `A = C`). Verify `Proper` reflexivity, symmetry (`(d, -b, -c, a)`), and transitivity (`change` composition).
     - `unique`: elementary proof using `quad f x y ≥ f.A * (|x| - |y|)^2 + f.A * |x| * |y| + (f.C - f.A) * y^2` (for reduced `f`, `quad f x y ≥ f.A` for `(x, y) ≠ (0, 0)`, and `quad f x y ≥ f.C` whenever `y ≠ 0`). Thus `f.A = g.A`. If `b = 0`, then `a * d = 1` so `g.B - f.B = 2 * f.A * (a * c)` with `|g.B - f.B| < 2 * f.A`, forcing `c = 0` and `f = g`. If `b ≠ 0`, then `f.A = g.A = quad f a b ≥ f.C ≥ f.A` gives `f.A = f.C`, and applying the inverse `(d, -b, -c, a)` (which has `-b ≠ 0`) gives `g.A = g.C`; hence `f.B^2 = g.B^2` with `0 ≤ f.B` and `0 ≤ g.B`, giving `f.B = g.B` and `f = g`.
   - Sharp Dickson local obstruction lemmas:
     - `theorem no_diag_mod_three {D : ℤ} (h : D % 3 = 2) : ¬ ∃ x y z : ℤ, x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = D`
     - `theorem diag_nine_descent {D : ℤ} (h9 : 9 ∣ D) : (∃ x y z : ℤ, x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = D) ↔ (∃ x y z : ℤ, x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = D / 9)`
3. In `math-sprint/results/hexagon-forms/lean/HexagonForms.lean`:
   - Add `public import HexagonForms.Reduced`.
   - Keep `square_mod_four`, `seed`, `bijection`, and `identity` 100% UNCHANGED.
   - Add unconditional corollaries `bijection_reduced` and `identity_reduced` (eliminating `{I}`, `[Fintype I]`, `{F}`, and `rep : Representatives D F` via `ReducedForm D` and `reduced_representatives pos`).
4. Update `math-sprint/results/hexagon-forms/lean/Audit.lean` to `#print axioms` for `HexagonForms.reduced_representatives`, `HexagonForms.no_diag_mod_three`, `HexagonForms.diag_nine_descent`, `HexagonForms.bijection_reduced`, `HexagonForms.identity_reduced`, and an `expanded_identity_reduced` theorem.
5. Regenerate `math-sprint/results/hexagon-forms/lean/Extras/HexagonFormsStandalone.lean` via `python3 -B standalone.py`.
6. Do NOT edit `paper/main.tex` or `paper/paper.pdf`.

## Verification (Mandatory — Use `flock /tmp/lean_build.lock` for ALL Lean Commands!)
Run in order:
1. `flock /tmp/lean_build.lock bash -lc 'cd "$HOME/.cache/aletheia-work/mgpai22_hexagon_reduced/math-sprint/results/hexagon-forms/lean" && lake exe cache get && lake build'`
2. `flock /tmp/lean_build.lock bash -lc 'cd "$HOME/.cache/aletheia-work/mgpai22_hexagon_reduced/math-sprint/results/hexagon-forms/lean" && python3 -B standalone.py && python3 -B standalone.py --check && lake env lean Extras/HexagonFormsStandalone.lean'`
3. `flock /tmp/lean_build.lock bash -lc 'cd "$HOME/.cache/aletheia-work/mgpai22_hexagon_reduced/math-sprint/results/hexagon-forms/lean" && bash replay.sh'`
4. `flock /tmp/lean_build.lock bash -lc 'cd "$HOME/.cache/aletheia-work/mgpai22_hexagon_reduced/math-sprint" && python3 -B verify.py lean --result hexagon-forms && python3 -B verify.py checks --result hexagon-forms'`
5. Verify `git status` shows ONLY intended source edits (no `.lake`, `__pycache__`, or temp files tracked). Do NOT commit or push yet.

Write a concise `<=15`-line receipt to `$HOME/Projects/expedition/scratch/mgpai22_hexagon_reduced_receipt.txt` reporting:
- files added/edited
- new theorem list + exact axioms printed by `Audit.lean`
- `lake build`, `standalone.py --check`, `HexagonFormsStandalone.lean`, `replay.sh`, `verify.py lean`, `verify.py checks` exit codes.
