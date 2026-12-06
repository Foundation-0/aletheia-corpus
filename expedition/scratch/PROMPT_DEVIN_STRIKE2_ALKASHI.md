# Task: Strike 2 — Pure-Init Lean 4.36.0 Formalization of al-Kashi's Iterative Contraction Solver for sin(1 deg) (`AlKashiIterativeCert.lean`)

## Working Directory & File Ownership
Work ONLY inside: `$HOME/Projects/expedition/studies/f0-pure-math-frontier/strike2_alkashi/`
Do NOT read, write, or modify any files outside this directory.

Create these exact files inside `$HOME/Projects/expedition/studies/f0-pure-math-frontier/strike2_alkashi/`:
1. `lean-toolchain` containing exactly `leanprover/lean4:v4.36.0` (LF-only)
2. `lake-manifest.json` containing exactly:
   ```json
   {"version": "1.1.0",
    "packagesDir": ".lake/packages",
    "packages": [],
    "lakeDir": ".lake"}
   ```
3. `lakefile.toml` containing:
   ```toml
   name = "f0_alkashi_cert"
   defaultTargets = ["AlKashiIterativeCert", "VerifyAxioms"]

   [[lean_lib]]
   name = "AlKashiIterativeCert"

   [[lean_lib]]
   name = "VerifyAxioms"
   ```
4. `AlKashiIterativeCert.lean` — Pure-`Init` Lean `4.36.0`, **ZERO `import`s**, **ZERO Mathlib**.
5. `VerifyAxioms.lean` — `import AlKashiIterativeCert` and `#print axioms <name>` for EVERY public theorem in `AlKashiIterativeCert.lean`!
6. `verify_alkashi_cert.py` — Pure Python 3 stdlib (`int` and `fractions.Fraction` ONLY, ZERO floats, ZERO bare `assert`s, deterministic `--check` mode printing canonical sorted JSON to stdout with `0 B` stderr across `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, plus >= 6 domain-valid R5 adversarial planted-fault controls raising named error codes).
7. `test_alkashi_cert.py` — Pure stdlib `unittest` suite (ZERO bare `assert`s, uses `self.assertTrue`/`self.assertEqual`/`self.assertRaises`, runs cleanly under `python3 -I -B -c 'import sys, unittest; ...'` with `0 B` stderr).

## STRICT Pure-Init Lean 4.36.0 & Audit-Check Rules (MANDATORY — FAIL-CLOSED)
- **LITERAL `[]` AXIOMS ON EVERY PUBLIC THEOREM!** Every single `#print axioms` line in `VerifyAxioms.lean` MUST print `does not depend on any axioms` (NOT even `propext`, `Quot.sound`, `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`!).
  - To achieve literal `[]` axioms: use concrete `structure QFrac where num : Int; den : Nat; den_pos : 0 < den` (NO `Quot`/`Quotient`!), define explicit equivalence `QEq (x y : QFrac) : Prop := x.num * Int.ofNat y.den = y.num * Int.ofNat x.den` and `QLe (x y : QFrac) : Prop := x.num * Int.ofNat y.den ≤ y.num * Int.ofNat x.den`, and prove algebraic lemmas with `rw`, `calc`, `cases`, `induction`, `rfl`, `congrArg`, `Int.*`, `Nat.*`, and `decide` ONLY when checking concrete `Bool`/`Nat`/`Int` equations (verify with `lake env lean VerifyAxioms.lean` that EVERY theorem prints `does not depend on any axioms`!).
- **BANNED TOKENS (fail audit-check):** ZERO `simp`, ZERO `dsimp`, ZERO `omega` if it introduces `propext` (test and avoid if it adds `propext`), ZERO `set_option`, ZERO `variable`, ZERO `include`, ZERO `attribute`, ZERO `instance`, ZERO `export`, ZERO `opaque`, ZERO `elab`, ZERO `syntax`, ZERO `unsafe`, ZERO `native_decide`, ZERO `sorry`, ZERO `admit`, ZERO `let`/`have`/`suffices`/`open` inside theorem signatures!
- ZERO `/home/` literal paths anywhere in any file. LF-only line endings.
- Leave ZERO `.lake/` directories and ZERO `__pycache__/` directories when done (after running `lake build`, `lake env lean VerifyAxioms.lean`, and `lake env leanchecker --fresh AlKashiIterativeCert` + `VerifyAxioms`!).

## Mathematical Scope to Formalize in `AlKashiIterativeCert.lean` (aim for 45–80 clean, non-trivial theorems, ALL literal `[]` axioms!)
Formalize Jamshid al-Kashi's classical fixed-point iterative cubic solver for $\sin(1^\circ)$ (*Risalat al-Watar wa-l-Jayb*, 1427 CE) in exact $\mathbb{Q}$ (`QFrac`):

1. **Exact `QFrac` Ordered Field Arithmetic & Absolute Value (`QAbs`, `QPow`):**
   - `QFrac`, `QEq` (reflexive, symmetric, transitive), `QLe` (reflexive, transitive, congruence wrt `QEq`), `QAdd`, `QSub`, `QMul`, `QDivPos` (division by positive `QFrac`), `QNeg`, `QAbs`, `QPow`, `QCube`.
   - Exact triangle inequality `qabs_add_le`, submultiplicativity `qabs_mul_eq`, cubic difference factorization `qcube_sub_factor`:
     `u^3 - v^3 = (u - v) * (u^2 + u * v + v^2)` (exact `QEq`!), and monotonicity of `u^2 + u*v + v^2 <= 3 * B^2` for `0 <= u <= B, 0 <= v <= B`.

2. **General Exact-$\mathbb{Q}$ Cubic Fixed-Point Operator $T_{c,D}(x) = (x^3 + c)/D$ (`D > 0`):**
   - Exact difference factorization:
     `T(u) - T(v) = ((u^2 + u*v + v^2) / D) * (u - v)`.
   - **Self-map invariance:** If `0 <= c`, `0 <= B`, `B^3 + c <= D * B`, then for `0 <= x <= B`, `0 <= T(x) <= B`.
   - **Monotonicity:** For `0 <= u <= v`, `T(u) <= T(v)`. And monotone iteration: if `x_0 = 0`, `0 <= c`, `B^3 + c <= D * B`, then `x_k <= x_{k+1} <= B` for all `k : Nat`!
   - **Exact Contraction Ratio in $\mathbb{Q}$:** Define $\rho = (3 B^2) / D$. Prove for `0 <= u <= B`, `0 <= v <= B`:
     `|T(u) - T(v)| <= \rho * |u - v|`!
   - **Fixed-Point Error Absorption & Cauchy Geometric Bound (all `k : Nat`):**
     - If `x*` is a fixed point (`QEq (T x*) x*`) in `[0, B]`, prove `|x_{k+1} - x*| <= \rho * |x_k - x*|` and inductively `|x_k - x*| <= \rho^k * |x_0 - x*|`.
     - Prove constructive Cauchy step contraction `|x_{k+1} - x_k| <= \rho^k * |x_1 - x_0|` and finite geometric sum telescoping `(1 - \rho) * sum_{j=0}^{m-1} \rho^j = 1 - \rho^m`, yielding the exact Cauchy error bound `(1 - \rho) * |x_{k+m} - x_k| <= \rho^k * |x_1 - x_0|` for all `k, m : Nat`!

3. **Three Exact Specializations for al-Kashi's $\sin(1^\circ)$:**
   - **(A) Literal divisor `D = 45` (`x_{k+1} = (x_k^3 + c) / 45`):**
     On `[0, B]` with `B = 1/6`: exact contraction ratio `QEq (rho 45 (1/6)) (1/540)` (`1/540 < 1/60` and `1/540 < 1/100`), and with `B = 7/50`: `QEq (rho 45 (7/50)) (49/37500)` (`< 1/600`!).
   - **(B) Al-Kashi's Sexagesimal $R = 60$ Scaling (`x = 60 sin 1 deg`, `D = 2700 = 45 * 60`, `c = 900 * sin 3 deg`, `B = 6/5`):**
     Exact contraction ratio `QEq (rho 2700 (6/5)) (1/625)`! Prove `1/625 < 1/60` (at least 1 full sexagesimal digit per iteration, in fact `(1/625)^2 < 1/60^3` -> 3 sexagesimal digits every 2 iterations!) and `1/625 < 1/100` (at least 2 full decimal digits per iteration, in fact `(1/625)^6 < 1/10^16` -> > 16 decimal digits in 6 iterations!).
   - **(C) Unit-Circle Scaling (`y = sin 1 deg`, `T(y) = (4 y^3 + sin 3 deg)/3`, equivalent to `D = 3/4`, `c = sin(3 deg)/4`, `B = 1/50`):**
     Exact contraction ratio `QEq (rho (3/4) (1/50)) (1/625)` — identical contraction ratio `1/625` via exact scaling conjugation `60 * T_unit(y) = T_sex(60 * y)`!
   - **Exact Digit-Precision Guarantee Theorems (Base-60 Sexagesimal & Base-10 Decimal):**
     Prove universally for all `k : Nat` that `(1/625)^k <= (1/60)^k`, `(1/625)^k <= (1/100)^k` (`2k` decimal digits in `k` steps!), `(1/625)^(2k) <= (1/60)^(3k)` (`3k` sexagesimal digits in `2k` steps!), and concretely for `k = 6`, `B = 6/5`: `6/5 * (1/625)^6 < 1 / 60^9` AND `6/5 * (1/625)^6 < 1 / 10^16` (certifying al-Kashi's 9+ sexagesimal / 16+ decimal digit precision in 6 iterations!).
   - **Exact Pure-$\mathbb{Q}$ Radical Enclosure of $\sin(3^\circ)$ & Certified Witness Bracket:**
     Using pure squaring inequalities in `QFrac` (for `sqrt(2), sqrt(3), sqrt(5), sqrt(10 + 2 sqrt(5))`) at scale `10^10` (or `10^12` so kernel checks are instantaneous!), certify an explicit rational bracket `s3_lo < sin(3 deg) < s3_hi` and prove the monotonicity sandwich: `x_lo_k <= x* <= x_hi_k` (from `x_lo_0 = 0`, `x_hi_0 = 1/50`) with explicit checked kernel bounds matching the leading sexagesimal digits `60 * sin(1 deg) in [1; 2, 49, 43, 11, 14, ...]`!

4. **Exact Structural Isomorphism (Stage A / Stage B) to Depth-$L$ Telescopic Error Absorption:**
   - Define a depth-$L$ perturbed / truncated trajectory `PerturbedOrbit` (`\tilde{x}_{k+1} = T(\tilde{x}_k) + \delta_k`, modelling finite-precision sexagesimal digit extraction / layerwise drift!) with defect sequence `\delta : Nat -> QFrac` bounded by `|\delta_j| <= \varepsilon_j`.
   - **Stage A (Unweighted Depth-$L$ Telescopic Error Propagation):** Prove by induction on depth `L : Nat`:
     `|\tilde{x}_L - x*| <= \rho^L * |\tilde{x}_0 - x*| + weightedDefectSum \rho \varepsilon L`
     where `weightedDefectSum \rho \varepsilon 0 = 0` and `weightedDefectSum \rho \varepsilon (L+1) = \rho * weightedDefectSum \rho \varepsilon L + \varepsilon L`.
   - **Stage B (Uniform Defect Absorption Ceiling & Structural Isomorphism):**
     Prove that if `|\delta_j| <= \varepsilon` uniformly for all `j < L`, then
     `(1 - \rho) * weightedDefectSum \rho (const \varepsilon) L = (1 - \rho^L) * \varepsilon`,
     hence `(1 - \rho) * |\tilde{x}_L - x*| <= (1 - \rho) * \rho^L * |\tilde{x}_0 - x*| + (1 - \rho^L) * \varepsilon <= (1 - \rho) * \rho^L * |\tilde{x}_0 - x*| + \varepsilon`!
     Explicitly prove the Stage A/B isomorphism theorem showing that a depth-$L$ contractive linear-Lipschitz error-absorbing cascade (`e_{k+1} <= \rho e_k + \varepsilon_k`) is governed by the exact same telescopic operator `weightedDefectSum` as al-Kashi's truncated sexagesimal iteration!

## Verification Checklist Before Finishing
1. Run `lake build` in `strike2_alkashi/` -> MUST be `RC=0` with `0` warnings.
2. Run `lake env lean VerifyAxioms.lean` -> confirm EVERY public theorem prints `does not depend on any axioms` (100% literal `[]`, 0 `propext`, 0 `Quot.sound`, 0 `Classical.choice`, 0 `sorryAx`). Save output to `axioms.log`.
3. Run `$HOME/.local/bin/leanchecker --fresh AlKashiIterativeCert` and `$HOME/.local/bin/leanchecker --fresh VerifyAxioms` (inside `lake env`) -> BOTH MUST be `RC=0`!
4. Run `verify_alkashi_cert.py --check` in all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) -> verify bit-exact SHA-256 parity and `0 B` stderr.
5. Run `test_alkashi_cert.py` via isolated unittest discovery across all 3 modes -> verify `100%` PASS and `0 B` stderr.
6. Remove `.lake/` and any `__pycache__/` before exiting!
7. Write a concise summary receipt to `$HOME/Projects/expedition/scratch/STRIKE2_ALKASHI_DEVIN_RECEIPT.md`.
