import Ising.Shared.Criticality.BubbleDivergence.Average
import Ising.Shared.Foundations.PressureSeries
import Ising.PaperII.ClosedForms.Criteria.Definitions
import Ising.PaperII.Arithmetic.FoldedAlgebra.Roots
import Ising.PaperII.Numerics.WalkRecursion.Definitions
import Ising.PaperII.Numerics.WalkRecursion.Exact
import Ising.PaperII.Numerics.WalkRecursion.Lattice
import Ising.PaperII.Numerics.WalkRecursion.Trunc
import Ising.PaperII.Numerics.CoefficientTables.List

/-!
# The table rows `B_n`, `n ≤ 9`, from the walk-tree recursion: TbnKCode

Part of the extension of C54 (the order-32 table equals `Bpoly n`) beyond `n = 3`. Route: the
library's walk-tree recursion (`sawT_main_trunc`, `sawT_C_eq`) evaluated at the integer
`Y = B = 2^{8N}` by a computable list model `tbnK_R`; the height bound `exAF_height` turns the
integer identity into the polynomial identity. Design (17 December 2026):
`IsingNonDFinite_data/evidence/paper2_2026_12_18/design_tableBn/PLAN.md`.
-/

set_option autoImplicit false

open Polynomial
open scoped PowerSeries

namespace Ising3D

/-- (M2a) The code is injective on the region. -/
theorem tbnK_code_injOn : Set.InjOn tbnK_code {v | tbnK_InReg v} := by
  intro v hv w hw h
  simp only [Set.mem_ofPred_eq, tbnK_InReg] at hv hw
  have hv0 := abs_le.1 (hv 0)
  have hv1 := abs_le.1 (hv 1)
  have hv2 := abs_le.1 (hv 2)
  have hw0 := abs_le.1 (hw 0)
  have hw1 := abs_le.1 (hw 1)
  have hw2 := abs_le.1 (hw 2)
  unfold tbnK_code at h
  funext i
  fin_cases i
  · show v 0 = w 0
    omega
  · show v 1 = w 1
    omega
  · show v 2 = w 2
    omega

set_option linter.unusedVariables false in
/-- (M2b) The code of a neighbour (direction `i` of `sawT_dirs`). -/
theorem tbnK_code_dir (v : Site) (i : ℕ) (hi : i < 6) (hv : tbnK_InReg v)
    (hw : tbnK_InReg (v + sawT_dirs.getD i 0)) :
    tbnK_code (v + sawT_dirs.getD i 0) = tbnK_nb (tbnK_code v) i := by
  have hv0 := abs_le.1 (hv 0)
  have hv1 := abs_le.1 (hv 1)
  have hv2 := abs_le.1 (hv 2)
  interval_cases i
  · show tbnK_code (v + unitVec 0) = tbnK_code v + 1
    simp only [tbnK_code, unitVec, Pi.add_apply]
    simp
    omega
  · show tbnK_code (v + -unitVec 0) = tbnK_code v - 1
    simp only [tbnK_code, unitVec, Pi.add_apply]
    simp
    omega
  · show tbnK_code (v + unitVec 1) = tbnK_code v + 32
    simp only [tbnK_code, unitVec, Pi.add_apply]
    simp
    omega
  · show tbnK_code (v + -unitVec 1) = tbnK_code v - 32
    simp only [tbnK_code, unitVec, Pi.add_apply]
    simp
    omega
  · show tbnK_code (v + unitVec 2) = tbnK_code v + 1024
    simp only [tbnK_code, unitVec, Pi.add_apply]
    simp
    omega
  · show tbnK_code (v + -unitVec 2) = tbnK_code v - 1024
    simp only [tbnK_code, unitVec, Pi.add_apply]
    simp
    omega

/-- (M2c) Adding a site to the mask. -/
theorem tbnK_tb_or_pow (m c c' : ℕ) :
    tbnK_tb (m ||| 2 ^ c) c' = (tbnK_tb m c' || Nat.beq c' c) := by
  have key : ∀ n i : ℕ, Nat.beq ((n >>> i) % 2) 1 = n.testBit i := by
    intro n i
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    cases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with
    | inl h => simp only [h]; rfl
    | inr h => simp [h]
  simp only [tbnK_tb, key, Nat.testBit_or, Nat.testBit_two_pow]
  congr 1
  by_cases h : c' = c
  · subst h; simp
  · cases h' : c'.beq c
    · simp [Ne.symm h]
    · exact absurd (Nat.eq_of_beq_eq_true h') h

/-- (M2d) Incrementing a 4-bit field below its maximum does not touch the others. -/
theorem tbnK_bst_add_pow (D c c' : ℕ) (h : tbnK_bst D c < 15) :
    tbnK_bst (D + 2 ^ (4 * c)) c' = if c' = c then tbnK_bst D c' + 1 else tbnK_bst D c' := by
  simp only [tbnK_bst, Nat.shiftRight_eq_div_pow] at h ⊢
  have hp : 0 < 2 ^ (4 * c) := pow_pos (by norm_num) _
  split_ifs with hc
  · subst hc
    rw [Nat.add_div_right _ hp]
    omega
  rcases Nat.lt_or_gt_of_ne hc with hlt | hgt
  · obtain ⟨j, rfl⟩ : ∃ j, c = c' + 1 + j := ⟨c - c' - 1, by omega⟩
    have e : 2 ^ (4 * (c' + 1 + j)) = 2 ^ (4 * c') * (16 * 2 ^ (4 * j)) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add]; ring_nf
    rw [e, Nat.add_mul_div_left _ _ (pow_pos (by norm_num) _)]
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, c' = c + 1 + j := ⟨c' - c - 1, by omega⟩
    have e : 2 ^ (4 * (c + 1 + j)) = 2 ^ (4 * c) * 16 * 2 ^ (4 * j) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add]; ring_nf
    rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, Nat.add_div_right _ hp]
    have : (D / 2 ^ (4 * c) + 1) / 16 = D / 2 ^ (4 * c) / 16 := by omega
    rw [this]

/-- An activity `z Y^k` has degree one, so truncation below degree two leaves it unchanged. -/
theorem tbnK_aux_c_cut_act (k : ℕ) : sawT_cut 2 (sawT_act k) = sawT_act k := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [sawT_coeff_cut]
  split_ifs with hn
  · rfl
  · rcases n with _ | _ | n
    · omega
    · omega
    · rw [sawT_act, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
      simp

/-- (M3a) Budget one is the activity. -/
theorem tbnK_Rt_one (P : Finset Site) (d : Site → ℕ) (u : Site) :
    sawT_Rt 1 P d u = sawT_act (d u) := by
  rw [sawT_Rt_eq_cut, sawT_R_one, tbnK_aux_c_cut_act]

/-- The coefficient of `z^{n+1}` of `z Y^a f` is `Y^a` times the coefficient of `z^n` of `f`. -/
theorem tbnK_aux_c_coeff_succ_act (a n : ℕ) (f : (ℤ[X])⟦X⟧) :
    PowerSeries.coeff (n + 1) (sawT_act a * f) = (X : ℤ[X]) ^ a * PowerSeries.coeff n f := by
  rw [sawT_act, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]

/-- The coefficient of `z` of a product of two series. -/
theorem tbnK_aux_c_coeff_one_mul (f g : (ℤ[X])⟦X⟧) :
    PowerSeries.coeff 1 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
  simp

/-- The factor `(1 + Y R)/(1 + R)` of an activity `R = z Y^k` is `1 + z Y^k (Y - 1)` modulo
`z^2`. -/
theorem tbnK_aux_c_factor_act (k : ℕ) :
    PowerSeries.coeff 0 (sawT_factor (sawT_act k)) = 1 ∧
      PowerSeries.coeff 1 (sawT_factor (sawT_act k)) = (X : ℤ[X]) ^ k * (X - 1) := by
  have hA0 : PowerSeries.coeff 0 (sawT_act k) = 0 := by
    rw [← mul_one (sawT_act k), sawT_act_mul_coeff_zero]
  have hA1 : PowerSeries.coeff 1 (sawT_act k) = (X : ℤ[X]) ^ k := by
    rw [← mul_one (sawT_act k), tbnK_aux_c_coeff_succ_act]
    simp
  have h0 : PowerSeries.constantCoeff (sawT_act k) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hA0]
  have hs := sawT_factor_spec (sawT_act k) h0
  have hc0 := congrArg (PowerSeries.coeff 0) hs
  have hc1 := congrArg (PowerSeries.coeff 1) hs
  rw [add_mul, one_mul, map_add, sawT_act_mul_coeff_zero, add_zero, map_add,
    sawT_Y, PowerSeries.coeff_C_mul, hA0, mul_zero, add_zero, PowerSeries.coeff_zero_one] at hc0
  rw [add_mul, one_mul, map_add, sawT_act_mul_coeff_one, map_add, sawT_Y,
    PowerSeries.coeff_C_mul, hA1, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hc0,
    PowerSeries.coeff_one] at hc1
  refine ⟨hc0, ?_⟩
  simp only [one_ne_zero, ↓reduceIte, zero_add, mul_one] at hc1
  linear_combination hc1


/-- The fold of the budget-two step through order one: over a duplicate-free list of directions
whose sites still carry the boosts `d`, the product gains `z (Y - 1) Σ Y^{d v}` over the free
neighbours `v`. -/
theorem tbnK_aux_c_fold_two (P : Finset Site) (d : Site → ℕ) (u : Site) :
    ∀ (L : List Site) (st : (Site → ℕ) × (ℤ[X])⟦X⟧), L.Nodup →
      (∀ δ ∈ L, st.1 (u + δ) = d (u + δ)) →
      PowerSeries.coeff 0 (L.foldl
        (fun (st : (Site → ℕ) × (ℤ[X])⟦X⟧) (δ : Site) ↦
          if u + δ ∈ insert u P then st
          else (Function.update st.1 (u + δ) (st.1 (u + δ) + 1),
            st.2 * sawT_factor (sawT_Rt 1 (insert u P) st.1 (u + δ)))) st).2 =
          PowerSeries.coeff 0 st.2 ∧
      PowerSeries.coeff 1 (L.foldl
        (fun (st : (Site → ℕ) × (ℤ[X])⟦X⟧) (δ : Site) ↦
          if u + δ ∈ insert u P then st
          else (Function.update st.1 (u + δ) (st.1 (u + δ) + 1),
            st.2 * sawT_factor (sawT_Rt 1 (insert u P) st.1 (u + δ)))) st).2 =
          PowerSeries.coeff 1 st.2 + PowerSeries.coeff 0 st.2 * ((X - 1) *
            (L.map fun δ ↦ if u + δ ∈ insert u P then 0 else (X : ℤ[X]) ^ d (u + δ)).sum)
  | [], st, _, _ => by simp
  | δ :: L, st, hnd, hst => by
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    by_cases hm : u + δ ∈ insert u P
    · simp only [hm, ↓reduceIte, zero_add]
      exact tbnK_aux_c_fold_two P d u L st hnd.2 fun δ' h' ↦ hst δ' (List.mem_cons_of_mem δ h')
    · simp only [hm, ↓reduceIte]
      have hδ := hst δ List.mem_cons_self
      have ih := tbnK_aux_c_fold_two P d u L
        (Function.update st.1 (u + δ) (st.1 (u + δ) + 1),
          st.2 * sawT_factor (sawT_Rt 1 (insert u P) st.1 (u + δ))) hnd.2 (fun δ' h' ↦ by
            have hne : u + δ' ≠ u + δ := fun h ↦ hnd.1 (add_left_cancel h ▸ h')
            dsimp only
            rw [Function.update_of_ne hne]
            exact hst δ' (List.mem_cons_of_mem δ h'))
      obtain ⟨hf0, hf1⟩ := tbnK_aux_c_factor_act (d (u + δ))
      rw [ih.1, ih.2, tbnK_Rt_one, hδ, tbnK_aux_c_coeff_one_mul, PowerSeries.coeff_mul,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hf0, hf1]
      refine ⟨mul_one _, ?_⟩
      ring

/-- (M3b) Budget two in closed form:
`R ≡ z Y^{d u} (1 + z (Y - 1) Σ_{v free neighbour} Y^{d v})` modulo `z^3`. -/
theorem tbnK_Rt_two (P : Finset Site) (d : Site → ℕ) (u : Site) :
    PowerSeries.coeff 0 (sawT_Rt 2 P d u) = 0 ∧
      PowerSeries.coeff 1 (sawT_Rt 2 P d u) = X ^ d u ∧
      PowerSeries.coeff 2 (sawT_Rt 2 P d u) = X ^ d u * (X - 1) *
        (sawT_dirs.map fun δ ↦ if u + δ ∈ insert u P then 0 else (X : ℤ[X]) ^ d (u + δ)).sum := by
  obtain ⟨h0, h1⟩ := tbnK_aux_c_fold_two P d u sawT_dirs (d, 1) sawT_dirs_nodup
    fun _ _ ↦ rfl
  simp only [sawT_Rt_succ, sawT_coeff_cut, show (0 : ℕ) < 1 + 2 by norm_num,
    show (1 : ℕ) < 1 + 2 by norm_num, show (2 : ℕ) < 1 + 2 by norm_num, ↓reduceIte]
  refine ⟨sawT_act_mul_coeff_zero _ _, ?_, ?_⟩
  · rw [sawT_step, sawT_act_mul_coeff_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0,
      PowerSeries.coeff_zero_one, mul_one]
  · rw [sawT_step, tbnK_aux_c_coeff_succ_act, h1, PowerSeries.coeff_zero_one,
      PowerSeries.coeff_one]
    simp only [one_ne_zero, ↓reduceIte, zero_add, one_mul]
    ring

end Ising3D
