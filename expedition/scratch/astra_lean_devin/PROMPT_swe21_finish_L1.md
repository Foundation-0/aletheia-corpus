You are `swe-2-1-xhigh` completing the remaining **22 locked theorems** of `ProbFormerShift.lean` inside the current working directory (`studies/astra_lean_sprint_dec05`).

## Current Verified State
- `ProbFormerShift.lean` ALREADY compiles with `RC=0`, `0` warnings, and **138/138 literal `[]` empty-axiom theorems**!
- It ALREADY contains ALL locked definitions verbatim AND locked Theorems 1–3 (`int_roundtrip`, `pair_roundtrip`, `pair_exact`), PLUS a complete `[]`-axiom `Nat`, `ZPair`, `RatQ` (ring + order + `inv` + `sq`), and `finSum` / `total` / `omitSum` library (`total_congr`, `total_add`, `total_sub`, `total_scale_left`, `total_scale_right`, `total_swap`, `total_split`, `total_nonneg`, `total_pos_of_exists`, `total_zero_imp_all_zero`, `finSum_pos_of_pos`, `ratMul_inv_of_pos`, `ratInv_congr_pos`, `ratInv_mul_pos`, `ratSq_nonneg`, `ratSq_pos_of_ne_zero`, `ratSq_eq_zero_imp`, etc.)!

## Exclusive File Ownership & Constraints
- Edit ONLY `ProbFormerShift.lean` (append helper lemmas + the remaining 22 locked theorems directly before `end ProbFormerShift`). Do NOT modify any existing locked definitions or touch any other file.
- Do NOT run `lake build`; test ONLY via `OMP_NUM_THREADS=1 lean ProbFormerShift.lean` and a temporary `/tmp` `#print axioms` script (delete the `/tmp` script when done).
- **ZERO forbidden words:** `import`, `axiom`, `sorry`, `admit`, `opaque`, `unsafe`, `partial`, `noncomputable`, `extern`, `implemented_by`, `csimp`, `native_decide`, `bv_decide`, `decide`, `omega`, `simp`, `grind`, `Float`, `run_cmd`, `run_meta`, `initialize`, `builtin_initialize`, `skipKernelTC`, `byAsSorry`, `proofAsSorry`, `terminalTacticsAsSorry`, `set_option`.
- **ZERO warnings** and **100% LITERAL `[]` EMPTY AXIOMS** on EVERY theorem (use `nat_le_trans`, `nat_le_of_succ_le_succ`, `ratLe_trans`, etc. already in the file — NEVER `cases h` on `Nat.le` or `Init`'s `Int.*` arithmetic lemmas, which add `[propext]`!).
- **AST SIGNATURE LOCK:** All 22 remaining locked theorems MUST appear inside `namespace ProbFormerShift` with these EXACT headers verbatim (also verify against `LOCKED_SIGNATURES.json`):

1. `theorem unnorm_scale (s : RatQ) (e v : V n) : unnormMoment (scale s e) v ≐ sq s * unnormMoment e v`
2. `theorem unnorm_double_counterexample : (unnormMoment ones1 ones1 ≐ 1) ∧ (unnormMoment (scale 2 ones1) ones1 ≐ 4) ∧ ¬ (unnormMoment (scale 2 ones1) ones1 ≐ unnormMoment ones1 ones1)`
3. `theorem softmax_scale (e : V (n+1)) (s : RatQ) (he : Pos e) (hs : 0 < s) (j : Fin (n+1)) : softmax (scale s e) j ≐ softmax e j`
4. `theorem softmax_partition (e : V (n+1)) (he : Pos e) : total (softmax e) ≐ 1`
5. `theorem uA_mass_identity (a uS : V n) : total (uA a uS) ≐ total (fun j => sq (a j) * (sq (1 - a j) + omitSum j (fun k => sq (a k))) * uS j)`
6. `theorem uA_mass_nonneg (a uS : V n) (hu : NN uS) : 0 ≤ total (uA a uS)`
7. `theorem uA_mass_pos (a uS : V n) (hu : NN uS) (hw : ∃ j, 0 < a j ∧ a j < 1 ∧ 0 < uS j) : 0 < total (uA a uS)`
8. `theorem eq33_shift (a uS v uV : V n) (c : RatQ) : eq33Var a uS (shift c v) uV ≐ eq33Var a uS v uV + 2*c*total (fun j => uA a uS j * v j) + sq c * total (uA a uS)`
9. `theorem eq33_second_diff (a uS v uV : V n) (c : RatQ) : eq33Var a uS (shift c v) uV + eq33Var a uS (shift (-c) v) uV - 2 * eq33Var a uS v uV ≐ 2 * sq c * total (uA a uS)`
10. `theorem eq33_obstruction (a uS v uV : V n) (c : RatQ) (hc : ¬ (c ≐ 0)) (hm : 0 < total (uA a uS)) : 0 < eq33Var a uS (shift c v) uV + eq33Var a uS (shift (-c) v) uV - 2 * eq33Var a uS v uV ∧ ¬ ((eq33Var a uS (shift c v) uV ≐ eq33Var a uS v uV) ∧ (eq33Var a uS (shift (-c) v) uV ≐ eq33Var a uS v uV))`
11. `theorem constant_ten_counterexample : (eq33Var a2 (C 1) (C 10) (C 0) ≐ 25) ∧ 0 < eq33Var a2 (C 1) (C 10) (C 0) ∧ (repairedVar a2 (C 1) (C 10) (C 0) ≐ 0)`
12. `theorem nonconstant_ratio_counterexample : let v := pair2 0 2; let t := shift 2 v; let E := fun x : V 2 => eq33Var a2 (C 1) x (C 0); let R := fun x : V 2 => repairedVar a2 (C 1) x (C 0); ¬ Constant v ∧ (R v ≐ half) ∧ (R t ≐ half) ∧ (E v * inv (R v) ≐ 1) ∧ (E t * inv (R t) ≐ 5)`
13. `theorem covariance_recovery (a uS v : V n) : repairedVar a uS v (C 0) ≐ eq33Var a uS v (C 0) + total (fun j => omitSum j (fun m => covA a uS j m * v j * v m))`
14. `theorem covariance_row_zero (a uS : V n) (ha : UnitMass a) (j : Fin n) : total (fun m => covA a uS j m) ≐ 0`
15. `theorem centered_three_sums (w v : V n) (m : RatQ) : total (fun j => w j * sq (v j - m)) ≐ total (fun j => w j * sq (v j)) - 2*m*total (fun j => w j * v j) + sq m * total w`
16. `theorem repaired_value_shift (a uS v uV : V n) (ha : UnitMass a) (c : RatQ) : repairedVar a uS (shift c v) uV ≐ repairedVar a uS v uV`
17. `theorem repaired_both_shifts (e uS v uV : V (n+1)) (s c : RatQ) (he : Pos e) (hs : 0 < s) : repairedVar (softmax (scale s e)) uS (shift c v) uV ≐ repairedVar (softmax e) uS v uV`
18. `theorem repaired_nonneg (a uS v uV : V n) (hS : NN uS) (hV : NN uV) : 0 ≤ repairedVar a uS v uV`
19. `theorem repaired_zero_iff (a uS v : V n) (ha : UnitMass a) (hp : ∀ j, 0 < a j ∧ 0 < uS j) : (repairedVar a uS v (C 0) ≐ 0) ↔ Constant v`
20. `theorem varQ_both_shifts (a : V n) (uQ : V d) (k : K n d) (v : V n) (ha : UnitMass a) (c : RatQ) (b : V d) : varQ a uQ (keyShift b k) (shift c v) ≐ varQ a uQ k v`
21. `theorem varQ_nonneg (a : V n) (uQ : V d) (k : K n d) (v : V n) (hu : NN uQ) : 0 ≤ varQ a uQ k v`
22. `theorem varQ_constant_zero (a : V n) (uQ : V d) (k : K n d) (v : V n) (ha : UnitMass a) (hv : Constant v) : varQ a uQ k v ≐ 0`

## Proof Tips
- Read `$HOME/Projects/expedition/scratch/astra_lean_devin/fusion_arch_L1.log` lines 235-245 for Astra's concise proof route (e.g., auxiliary `J j r = a j * (delta j r - a r)` for `covariance_recovery` and `covariance_row_zero`!).
- Verify `OMP_NUM_THREADS=1 lean ProbFormerShift.lean` -> `RC=0` with `0` warnings and `0` bad axioms (`100%` `does not depend on any axioms`) before finishing.
