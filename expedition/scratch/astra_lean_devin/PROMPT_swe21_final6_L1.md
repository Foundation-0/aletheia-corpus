You are `swe-2-1-xhigh` proving the FINAL **6 locked theorems** in **`ProbFormerShift.lean`** inside the current working directory (`studies/astra_lean_sprint_dec05`).

## Current Verified State
- `ProbFormerShift.lean` (`2,538` lines) ALREADY compiles cleanly (`OMP_NUM_THREADS=1 lean ProbFormerShift.lean` -> `RC=0`, `0` warnings, `0` forbidden tokens, `0` drift)!
- ALL **218/218** theorems currently in `ProbFormerShift.lean` (including **19/25** locked theorems + your complete `rexprEqOfNorm` reflective `RatQ` ring solver!) ALREADY print `does not depend on any axioms` (literal `[]` empty axioms)!

## Remaining Work (Edit ONLY `ProbFormerShift.lean`)
Append the helper lemmas and proofs of ONLY these final **6 locked theorems** directly before `end ProbFormerShift` (EXACT headers verbatim):
1. `theorem covariance_recovery (a uS v : V n) : repairedVar a uS v (C 0) ≐ eq33Var a uS v (C 0) + total (fun j => omitSum j (fun m => covA a uS j m * v j * v m))`
2. `theorem covariance_row_zero (a uS : V n) (ha : UnitMass a) (j : Fin n) : total (fun m => covA a uS j m) ≐ 0`
3. `theorem repaired_zero_iff (a uS v : V n) (ha : UnitMass a) (hp : ∀ j, 0 < a j ∧ 0 < uS j) : (repairedVar a uS v (C 0) ≐ 0) ↔ Constant v`
4. `theorem varQ_both_shifts (a : V n) (uQ : V d) (k : K n d) (v : V n) (ha : UnitMass a) (c : RatQ) (b : V d) : varQ a uQ (keyShift b k) (shift c v) ≐ varQ a uQ k v`
5. `theorem varQ_nonneg (a : V n) (uQ : V d) (k : K n d) (v : V n) (hu : NN uQ) : 0 ≤ varQ a uQ k v`
6. `theorem varQ_constant_zero (a : V n) (uQ : V d) (k : K n d) (v : V n) (ha : UnitMass a) (hv : Constant v) : varQ a uQ k v ≐ 0`

## Hard Constraints & Axiom Hygiene Tips
- Edit ONLY `ProbFormerShift.lean`. Do NOT modify any existing definitions or existing 218 theorems. Do NOT run `lake build`.
- ZERO forbidden words (`import`, `axiom`, `sorry`, `admit`, `opaque`, `unsafe`, `partial`, `noncomputable`, `extern`, `implemented_by`, `csimp`, `native_decide`, `bv_decide`, `decide`, `omega`, `simp`, `grind`, `Float`, `run_cmd`, `run_meta`, `initialize`, `builtin_initialize`, `skipKernelTC`, `byAsSorry`, `proofAsSorry`, `terminalTacticsAsSorry`, `set_option`).
- **ZERO warnings** and **100% LITERAL `[]` EMPTY AXIOMS** (`does not depend on any axioms`) on EVERY theorem! Avoid `nomatch` on `Nat` equalities (use `Nat.noConfusion`), avoid 2-way wildcard `match x, y with | _, _ =>`, avoid `Init` `Int.*` lemmas.
- Proof route tip (from Astra's `fusion_arch_L1.log`):
  - For `covariance_recovery` & `covariance_row_zero`: define `delta (j r : Fin n) : RatQ := if j.val = r.val then 1 else 0` and `J (a : V n) (j r : Fin n) : RatQ := a j * (delta j r - a r)`, prove `covA a uS j m ≐ total (fun r => uS r * J a j r * J a m r)` by case split `j.val = m.val`, and contract `total (fun j => v j * J a j r) ≐ a r * (v r - mu a v)` and `total (fun m => J a m r) ≐ 0` (using `UnitMass a`)!
  - For `repaired_zero_iff`: forward uses `total_zero_imp_all_zero` + `ratSq_eq_zero_imp` + `a j > 0, uS j > 0` to get `v j ≐ mu a v` for all `j`; backward fixes any `i`, shows `mu a v ≐ v i` from `Constant v` + `UnitMass a`, so `v j - mu a v ≐ 0`!
  - For `varQ_*`: under `UnitMass a`, `total (fun j => a j * (v j - mu a v)) ≐ 0`, killing the `b r` key-shift term before squaring; `varQ_nonneg` is `total_nonneg` + `ratMul_nonneg` + `ratSq_nonneg`; `varQ_constant_zero` uses `v j - mu a v ≐ 0`!
- Before finishing, run `OMP_NUM_THREADS=1 lean ProbFormerShift.lean` (`RC=0`, `0` warnings) AND verify 100% of theorems print `does not depend on any axioms` via a temporary `/tmp` script (delete it when done).
