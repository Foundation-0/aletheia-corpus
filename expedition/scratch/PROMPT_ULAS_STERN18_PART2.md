# Task: Complete `UlasStern18.lean` (Part 2 — Ulas `k=18` Closed Form & Unconditional Disproof)

## Context
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/dec05-sum-or-gap-lean/UlasStern18.lean` ALREADY compiles cleanly (`1.1s`, `0` warnings, Pure-`Init` Lean `4.36.0`) through line 433, proving `RatQ`, `sternB`, `sternVec_appendZeros`, and `sternVec_appendOnes`.

## What You Own
Extend ONLY `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/dec05-sum-or-gap-lean/UlasStern18.lean` (and write receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ULAS_WORKER_RECEIPT.md`).
Do NOT touch `SumOrGap.lean` (another worker owns it!), `lakefile.toml`, `lean-toolchain`, or `lake-manifest.json`.

## Hard Formal Hygiene Constraints
- Zero imports (Pure-`Init` Lean `4.36.0` ONLY), zero `sorry`, zero `axiom`, zero `native_decide`, zero `Classical.choice`, zero `unsafe`/`implemented_by`/`extern`, zero warnings.
- Every theorem's `#print axioms` MUST be a subset of `{propext, Quot.sound}` (ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`).
- Verify `lake build UlasStern18` (`RC=0`, `0` warnings) AND `LEAN_PATH=.lake/build/lib/lean [REDACTED_SECRET:unix_home_path]/.elan/bin/leanchecker --fresh UlasStern18` (`RC=0`).

## Exact Theorems to Add inside `namespace UlasStern18`
1. `theorem tA_lt_tB : RatQ.lt tA tB` (direct `decide` / `omega`).
2. `def M0Pow (t : RatQ) (r : Nat) : Mat2 := ⟨t.pow r, RatQ.zero, geomSum t r, RatQ.one⟩`
   `def M1Pow (t : RatQ) (r : Nat) : Mat2 := ⟨RatQ.one, geomSum t r, RatQ.zero, t.pow r⟩`
   Prove:
   - `theorem geomSum_mul_one_sub (t : RatQ) (r : Nat) : RatQ.eqv ((RatQ.one.sub t).mul (geomSum t r)) (RatQ.one.sub (t.pow r))`
   - `theorem sternVec_appendZeros_matVec (m r : Nat) (t : RatQ) : Vec2.eqv (sternVec (appendZeros m r) t) (Mat2.matVec (M0Pow t r) (sternVec m t))`
   - `theorem sternVec_appendOnes_matVec (m r : Nat) (t : RatQ) : Vec2.eqv (sternVec (appendOnes m r) t) (Mat2.matVec (M1Pow t r) (sternVec m t))`
3. `def ulasIdx (k n : Nat) : Nat := 2 ^ (2 * n + k) - 3 * 2 ^ (n + k - 1) + 2 ^ k - 3`
   `def ulasRunIdx (k n : Nat) : Nat := appendOnes (appendZeros (appendOnes (appendZeros (appendOnes (appendZeros (appendOnes 0 (n - 1)) 1) 1) (n - 1)) (k - 2)) 1) 1`
   Prove:
   - `theorem ulasIdx_eq_ulasRunIdx (k n : Nat) (hk : 2 ≤ k) (hn : 2 ≤ n) : ulasIdx k n = ulasRunIdx k n`
   - `theorem sternB_ulasIdx_closed (k n : Nat) (hk : 2 ≤ k) (hn : 2 ≤ n) (t : RatQ)` giving the exact expression of `sternB (ulasIdx k n) t` in terms of `t`, `t^(n-1)`, `t^(k-2)`, `geomSum t (n-1)`, `geomSum t (k-2)`!
4. **Exact Quadratic Formula for `k = 18` at `tA = -4/5` and `tB = -2/3` (ALL `n ≥ 2`):**
   Define:
   - `def c0A : RatQ := ⟨-214643574029, 4119873046875, by omega⟩`
   - `def c1A : RatQ := ⟨672407245904, 20599365234375, by omega⟩`
   - `def c2A : RatQ := ⟨91092484928, 823974609375, by omega⟩`
   - `def c0B : RatQ := ⟨-60632411, 1076168025, by omega⟩`
   - `def c1B : RatQ := ⟨275866016, 3228504075, by omega⟩`
   - `def c2B : RatQ := ⟨61012288, 358722675, by omega⟩`
   - `def quadVal (c0 c1 c2 t : RatQ) (r : Nat) : RatQ := (c0.add (c1.mul (t.pow r))).add (c2.mul (t.pow (2 * r)))`
   Prove cleanly (hint: since `1 - tA = 9/5`, `geomSum tA r ≈ (5/9) * (1 - tA^r)`, and `1 - tB = 5/3`, `geomSum tB r ≈ (3/5) * (1 - tB^r)`! Substitute `geomSum` via `eqv`, compute the exact `k - 2 = 16` constants by kernel reduction, and reduce to a simple 1-variable polynomial identity in `x = t^(n-1)` over `Int`!):
   - `theorem sternB_ulas18_tA_quad (n : Nat) (hn : 2 ≤ n) : RatQ.eqv (sternB (ulasIdx 18 n) tA) (quadVal c0A c1A c2A tA (n - 1))`
   - `theorem sternB_ulas18_tB_quad (n : Nat) (hn : 2 ≤ n) : RatQ.eqv (sternB (ulasIdx 18 n) tB) (quadVal c0B c1B c2B tB (n - 1))`
5. **Exact Tail Dominance for `n ≥ 12` & Finite Cases `n = 4..11`:**
   - Note `|tA^r| = (4/5)^r` and `|tB^r| = (2/3)^r` and `tA^(2*r) = (16/25)^r ≥ 0` and `tB^(2*r) = (4/9)^r`.
   - Prove simple `Nat` monotonicity: for `r ≥ 11`, `4^r * 5^11 ≤ 4^11 * 5^r`, `2^r * 3^11 ≤ 2^11 * 3^r`, `4^r * 9^11 ≤ 4^11 * 9^r` (by induction on `r - 11`!).
   - Deduce for ALL `r ≥ 11`:
     - `-(c1A * (4/5)^11) ≤ c1A * tA^r`
     - `0 ≤ c2A * tA^(2*r)`
     - `c1B * tB^r ≤ c1B * (2/3)^11`
     - `c2B * tB^(2*r) ≤ c2B * (4/9)^11`
     - And verify the single concrete constant inequality:
       `RatQ.lt (c0B.add ((c1B.mul ((⟨2,3,by omega⟩ : RatQ).pow 11)).add (c2B.mul ((⟨4,9,by omega⟩ : RatQ).pow 11)))) (c0A.sub (c1A.mul ((⟨4,5,by omega⟩ : RatQ).pow 11)))`
       by `decide` / `omega`!
     - Immediately conclude `∀ r ≥ 11, RatQ.lt (quadVal c0B c1B c2B tB r) (quadVal c0A c1A c2A tA r)`!
   - For finite cases `r ∈ {3, 4, 5, 6, 7, 8, 9, 10}` (`n ∈ {4..11}`): check `RatQ.lt (quadVal c0B c1B c2B tB r) (quadVal c0A c1A c2A tA r)` directly by `decide` (takes `< 0.05s` each!).
6. **Main Public Theorems:**
   - `theorem ulas_k18_nonmonotone_all_ge_4 : ∀ n : Nat, 4 ≤ n → RatQ.lt (sternB (ulasIdx 18 n) tB) (sternB (ulasIdx 18 n) tA)`
   - `theorem ulas_k18_not_eventually_increasing : ∀ c : Nat, ∃ n : Nat, c ≤ n ∧ RatQ.lt tA tB ∧ RatQ.lt (sternB (ulasIdx 18 n) tB) (sternB (ulasIdx 18 n) tA)`
   - `theorem ulas_k18_n3_sharp_threshold : RatQ.lt (sternB (ulasIdx 18 3) tA) (sternB (ulasIdx 18 3) tB)`
   - `theorem ulas_k18_n2_witness : RatQ.lt (sternB (ulasIdx 18 2) tB) (sternB (ulasIdx 18 2) tA)`

## Verification Before Finishing
1. `lake build UlasStern18` (`RC=0`, `0` warnings).
2. `LEAN_PATH=.lake/build/lib/lean [REDACTED_SECRET:unix_home_path]/.elan/bin/leanchecker --fresh UlasStern18` (`RC=0`).
3. Verify via `lean --stdin` (no stray files!) that `#print axioms` on ALL public theorems has ZERO `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`.
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ULAS_WORKER_RECEIPT.md`.
