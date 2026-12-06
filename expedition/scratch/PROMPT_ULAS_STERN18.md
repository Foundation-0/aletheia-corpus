# Task: Clean-Room Pure-`Init` Lean `4.36.0` Formalization of `UlasStern18.lean`

## Target File & Workspace
- Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/dec05-sum-or-gap-lean`
- Create ONLY: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/dec05-sum-or-gap-lean/UlasStern18.lean`
- Also write a concise <=12-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ULAS_WORKER_RECEIPT.md`.
- Do NOT touch any files outside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/dec05-sum-or-gap-lean/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ULAS_WORKER_RECEIPT.md`.
- Do NOT modify `lakefile.toml`, `lean-toolchain`, or `lake-manifest.json`.

## Hard Formal Hygiene Constraints (ZERO TOLERANCE)
1. **Pure-`Init` Lean `4.36.0` ONLY:** Zero `import` statements (no Mathlib, no Std, no external packages).
2. **Zero `sorry`, zero `axiom`, zero `native_decide`, zero `Classical.choice`, zero `unsafe`/`implemented_by`/`extern`, zero compiler warnings.**
3. Every theorem's `#print axioms` MUST be a subset of `{propext, Quot.sound}` (prefer empty `[]` wherever clean; ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`).
4. Must pass:
   - `lake build UlasStern18` (`RC=0`, `0` warnings)
   - `LEAN_PATH=.lake/build/lib/lean [REDACTED_SECRET:unix_home_path]/.elan/bin/leanchecker --fresh UlasStern18` (`RC=0`)

## Mathematical Statement to Formalize Clean-Room (`namespace UlasStern18`)
Formalize the complete, unconditional refutation of Ulas Conjecture 4.2 monotonicity for even parameter `k = 18`:
1. **Exact Rational Type (`RatQ`):**
   Define `structure RatQ where num : Int; den : Nat; denPos : 0 < den` with exact operations `zero`, `one`, `ofInt`, `neg`, `add`, `sub`, `mul`, `pow`, equivalence `eqv (a b : RatQ) : Prop := a.num * Int.ofNat b.den = b.num * Int.ofNat a.den`, and strict order `lt (a b : RatQ) : Prop := a.num * Int.ofNat b.den < b.num * Int.ofNat a.den`. Prove congruence/ring/order lemmas needed cleanly (using `omega` / `Int` ring algebra, zero `Classical.choice`).
   Define `tA : RatQ := ⟨-4, 5, by omega⟩` (`-4/5`) and `tB : RatQ := ⟨-2, 3, by omega⟩` (`-2/3`), and prove `lt tA tB`.

2. **Stern Polynomials `sternB : Nat → RatQ → RatQ`:**
   Define directly from the Klavžar–Milutinović–Petr (2007) recurrence using well-founded recursion on `Nat`:
   - `sternB 0 t = 0`
   - `sternB 1 t = 1`
   - `sternB (2 * m) t = t * sternB m t` (for `m >= 1`, and holds for `m = 0` too since `t * 0 ≈ 0`)
   - `sternB (2 * m + 1) t = sternB m t + sternB (m + 1) t`
   Prove the four explicit recurrence theorems `sternB_zero`, `sternB_one`, `sternB_even`, `sternB_odd` for all `m : Nat` and `t : RatQ`.

3. **2×2 Bit-Run Transfer Matrices (Universal for all `m, r : Nat`, `t : RatQ`):**
   Define `Vec2`, `Mat2`, `M0 t = [[t, 0], [1, 1]]`, `M1 t = [[1, 1], [0, t]]`, `geomSum t r = ∑_{j=0}^{r-1} t^j`, `M0Pow t r = [[t^r, 0], [geomSum t r, 1]]`, `M1Pow t r = [[1, geomSum t r], [0, t^r]]`.
   Prove:
   - `(1 - t) * geomSum t r ≈ 1 - t^r`
   - `sternVec (2 * m) t ≈ matVec (M0 t) (sternVec m t)`
   - `sternVec (2 * m + 1) t ≈ matVec (M1 t) (sternVec m t)`
   - `appendZeros m r := m * 2^r` satisfies `sternVec (appendZeros m r) t ≈ matVec (M0Pow t r) (sternVec m t)`
   - `appendOnes m r := m * 2^r + (2^r - 1)` satisfies `sternVec (appendOnes m r) t ≈ matVec (M1Pow t r) (sternVec m t)`

4. **Ulas Index `ulasIdx k n` & 7-Stage Bit-Run Factorization (Universal for `k >= 2, n >= 2`):**
   Define `ulasIdx (k n : Nat) : Nat := 2 ^ (2 * n + k) - 3 * 2 ^ (n + k - 1) + 2 ^ k - 3`.
   Prove that for all `k ≥ 2, n ≥ 2`, `ulasIdx k n` equals:
   `appendOnes (appendZeros (appendOnes (appendZeros (appendOnes (appendZeros (appendOnes 0 (n - 1)) 1) 1) (n - 1)) (k - 2)) 1) 1`
   (i.e. binary run `1^(n-1) 0 1 0^(n-1) 1^(k-2) 0 1`), and deduce the exact closed form for `sternB (ulasIdx k n) t` via the 7 matrix multiplications!

5. **Exact Quadratic Representation at `k = 18` for `tA = -4/5` and `tB = -2/3` (for ALL `n ≥ 2`):**
   Using `(1 - t) * geomSum t (n - 1) ≈ 1 - t^(n - 1)` (with `1 - (-4/5) = 9/5` and `1 - (-2/3) = 5/3`), prove for ALL `n ≥ 2`:
   - `sternB (ulasIdx 18 n) tA ≈ c0A + c1A * tA^(n-1) + c2A * tA^(2*(n-1))`
     where `c0A = -214643574029 / 4119873046875`, `c1A = 672407245904 / 20599365234375`, `c2A = 91092484928 / 823974609375`.
   - `sternB (ulasIdx 18 n) tB ≈ c0B + c1B * tB^(n-1) + c2B * tB^(2*(n-1))`
     where `c0B = -60632411 / 1076168025`, `c1B = 275866016 / 3228504075`, `c2B = 61012288 / 358722675`.

6. **Main Theorems:**
   - `theorem ulas_k18_nonmonotone_all_ge_4 : ∀ n : Nat, 4 ≤ n → RatQ.lt (sternB (ulasIdx 18 n) tB) (sternB (ulasIdx 18 n) tA)`
     Proof strategy:
     - For `n ≥ 12`: prove monotonic decay `|(−4/5)^(n-1)| ≤ (4/5)^11` and `|(−2/3)^(n-1)| ≤ (2/3)^11` (over pure `Int`/`Nat` powers without floats!), note `c2A * tA^(2*(n-1)) ≥ 0`, and bound `c1A * (4/5)^11 + c1B * (2/3)^11 + c2B * (4/9)^11 < c0A - c0B` by exact integer arithmetic (`decide`/`omega`).
     - For `n ∈ {4, 5, 6, 7, 8, 9, 10, 11}`: verify each of the 8 finite cases directly via the proved exact quadratic formula and exact `Int` inequality!
   - `theorem ulas_k18_not_eventually_increasing : ∀ c : Nat, ∃ n : Nat, c ≤ n ∧ RatQ.lt tA tB ∧ RatQ.lt (sternB (ulasIdx 18 n) tB) (sternB (ulasIdx 18 n) tA)`
   - `theorem ulas_k18_n3_sharp_threshold : RatQ.lt (sternB (ulasIdx 18 3) tA) (sternB (ulasIdx 18 3) tB)` (certifying `n = 4` is the exact sharp onset!).
   - `theorem ulas_k18_n2_witness : RatQ.lt (sternB (ulasIdx 18 2) tB) (sternB (ulasIdx 18 2) tA)`

## Verification Checklist Before Finishing
1. Run `lake build UlasStern18` and verify exit code `0` and ZERO warnings.
2. Run `LEAN_PATH=.lake/build/lib/lean [REDACTED_SECRET:unix_home_path]/.elan/bin/leanchecker --fresh UlasStern18` and verify exit code `0`.
3. Check `#print axioms` on main theorems via a temporary `lean --stdin` check (do NOT leave stray temp files) confirming ZERO `sorryAx`, `Classical.choice`, or `Lean.ofReduceBool`.
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ULAS_WORKER_RECEIPT.md` summarizing theorem count, axiom footprint, `lake build` RC, and `leanchecker --fresh` RC.
