/- Reading edition
Constructs weight projectors as Lagrange interpolation polynomials in ad h and bounds
their entrywise valuations using nonarchimedean estimates on integers and factorials,
establishing the good reduction bound.
-/

import Mathlib
import P.PureShimura.P.PadicLieGroupUnipotentApproximationFramework

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix
open Polynomial

section Auxiliary12
variable {K : Type} [Field K] (v : Val K)

theorem val_natCast_le_one5 (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih => push_cast; exact (v.add7 _ _).trans (max_le ih (by simp))

theorem val_intCast_le_one (m : ℤ) : v.ν (m : K) ≤ 1 := by
  cases m with
  | ofNat k => simpa using val_natCast_le_one5 v k
  | negSucc k => simp only [Int.cast_negSucc, AbsoluteValue.map_neg]; exact_mod_cast val_natCast_le_one5 v (k + 1)

theorem val_factorial_le_val {N : ℕ} {m : ℤ} (h0 : m ≠ 0) (h1 : m.natAbs ≤ N) : v.ν (N.factorial : K) ≤ v.ν (m : K) := by
  have d : m ∣ (N.factorial : ℤ) :=
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 h0) h1))
  obtain ⟨k, hk⟩ := d
  have : (N.factorial : K) = (m : K) * (k : K) := by exact_mod_cast congrArg (Int.cast : ℤ → K) hk
  rw [this, map_mul]
  exact (mul_le_mul_of_nonneg_left (val_intCast_le_one v k) (v.ν.nonneg _)).trans (mul_one _).le

variable {n : ℕ} (L : LieLattice2 n)

theorem val_killing_det_le_one3 : v.ν (killingMatrix2 L K).det ≤ 1 := by
  have e : (killingMatrix2 L K).det = (((killingMatrix2 L ℤ).det : ℤ) : K) := (Int.cast_det (killingMatrix2 L ℤ)).symm
  rw [e]; exact val_intCast_le_one v _

theorem bounds_of_withinBounds {c : ℕ} {b : ℝ} (ok : withinBounds L v c b) : 1 ≤ b ∧ ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 * c → 1 ≤ b * v.ν (m : K) := by
  have h1 := ok.2
  rw [map_mul] at h1
  have a := val_killing_det_le_one3 v L
  have f := val_natCast_le_one5 v (2 * c).factorial
  have a0 := v.ν.nonneg (killingMatrix2 L K).det
  have hFactNonneg := v.ν.nonneg ((2 * c).factorial : K)
  have bp : 0 < b := by
    by_contra hb; push_neg at hb
    nlinarith [mul_nonneg hFactNonneg a0]
  refine ⟨?_, fun m h0 hm => ?_⟩
  · nlinarith [mul_le_one₀ f a0 a]
  · have := val_factorial_le_val v h0 hm
    nlinarith [mul_le_mul_of_nonneg_right this a0, mul_le_mul_of_nonneg_left a (v.ν.nonneg (m : K))]

theorem matBound_ad2 {r : ℝ} {x : Vec2 n K} (hrZeroCond : 0 ≤ r) (hx : logT v r x) : RationalPeriodMap v r (ad L K x) := fun p q => by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact nu_sum_le _ hrZeroCond fun i _ => by
    rw [map_mul]; exact (mul_le_mul (hx i) (val_intCast_le_one v _) (v.ν.nonneg _) hrZeroCond).trans (mul_one r).le


theorem matBound_sub3 {r : ℝ} {A B : SquareMatrix n K} (a : RationalPeriodMap v r A) (b : RationalPeriodMap v r B) : RationalPeriodMap v r (A - B) := fun p q => by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (v.add7 _ _).trans (max_le (a p q) (by rw [AbsoluteValue.map_neg]; exact b p q))

variable [CharZero K]

theorem matBound_lagrange_factor {b : ℝ} (b1 : 1 ≤ b) {A : SquareMatrix n K} (hA : RationalPeriodMap v b A) {i j : ℤ}
    (hinv : 1 ≤ b * v.ν (((i - j : ℤ)) : K)) :
    RationalPeriodMap v (b * b) (aeval A (C ((((i - j : ℤ) : ℚ))⁻¹) * (X - C (((j : ℤ) : ℚ))))) := by
  have exists_injective_family_of_distinct_fibers : (0 : ℝ) ≤ b := by linarith
  have hp : 0 < v.ν (((i - j : ℤ)) : K) := by
    by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg (((i - j : ℤ)) : K)]
  rw [map_mul, map_sub, aeval_C, aeval_C, aeval_X]
  refine RationalPeriodMap.mul ?_ (matBound_sub3 v hA ?_) exists_injective_family_of_distinct_fibers exists_injective_family_of_distinct_fibers
  · intro p q
    rw [algebraMap_matrix_apply]
    split_ifs
    · rw [map_inv₀, map_intCast, map_inv₀]
      calc (v.ν (((i - j : ℤ)) : K))⁻¹ = (v.ν (((i - j : ℤ)) : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν (((i - j : ℤ)) : K))⁻¹ * (b * v.ν (((i - j : ℤ)) : K)) :=
          mul_le_mul_of_nonneg_left hinv (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    · simp; exact exists_injective_family_of_distinct_fibers
  · intro p q
    rw [algebraMap_matrix_apply]
    split_ifs
    · rw [map_intCast]; exact (val_intCast_le_one v j).trans b1
    · simp; exact exists_injective_family_of_distinct_fibers

theorem matBound_aeval_prod {r : ℝ} (hrZeroCond : 0 ≤ r) (A : SquareMatrix n K) (s : Finset ℤ) (f : ℤ → ℚ[X])
    (h : ∀ j ∈ s, RationalPeriodMap v r (aeval A (f j))) : RationalPeriodMap v (r ^ s.card) (aeval A (∏ j ∈ s, f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (entryBound_one : RationalPeriodMap v 1 (1 : SquareMatrix n K))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, Finset.card_insert_of_notMem ha, pow_succ']
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hrZeroCond (pow_nonneg hrZeroCond _)

theorem aeval_mulVec_eigen4 {A : SquareMatrix n K} {μ : K} {y : Vec2 n K} (hy : A *ᵥ y = μ • y) (p : ℚ[X]) :
    aeval A p *ᵥ y = aeval μ p • y := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, hp, hq, add_smul]
  · rw [pow_succ, ← mul_assoc, map_mul (aeval A) (C a * X ^ k) X, aeval_X, ← mulVec_mulVec, hy, mulVec_smul, ih,
      map_mul (aeval μ) (C a * X ^ k) X, aeval_X, smul_smul, mul_comm]

def lagrangeSelector (I T : Finset ℤ) : ℚ[X] := ∑ i ∈ T, ∏ j ∈ I.erase i, (C ((((i - j : ℤ) : ℚ))⁻¹) * (X - C (((j : ℤ) : ℚ))))

theorem aeval_lagrangeSelector (I T : Finset ℤ) (hT : T ⊆ I) {i : ℤ} (hi : i ∈ I) :
    aeval ((i : ℤ) : K) (lagrangeSelector I T) = if i ∈ T then 1 else 0 := by
  classical
  simp only [lagrangeSelector, map_sum, map_prod, map_mul, map_sub, aeval_C, aeval_X, map_inv₀, map_intCast]
  split_ifs with hNotMem47
  · rw [Finset.sum_eq_single i]
    · refine Finset.prod_eq_one fun j hj => ?_
      have hj' : j ≠ i := (Finset.mem_erase.1 hj).1
      have : ((i - j : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 (Ne.symm hj'))
      rw [← Int.cast_sub]; exact inv_mul_cancel₀ this
    · intro b _ hb
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hb, hi⟩) (by simp)
    · intro h; exact absurd hNotMem47 h
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hb' : b ≠ i := fun e => hNotMem47 (e ▸ hb)
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hb', hi⟩) (by simp)

theorem eq_zero_of_weight_out_of_range {c : ℕ} {h : Vec2 n K} (hz : residualTerm2 L c h) {i : ℤ} (hi : i ∉ Set.Icc (-(c : ℤ)) c) {y : Vec2 n K}
    (hy : y ∈ wt L h i) : y = 0 := by
  have ind := Module.End.eigenspaces_iSupIndep (ad L K h).mulVecLin
  have d := ind.disjoint_biSup (x := (i : K)) (y := (Int.cast : ℤ → K) '' Set.Icc (-(c : ℤ)) c) (by
    rintro ⟨j, hj, e⟩; exact hi (Int.cast_injective e ▸ hj))
  rw [iSup_image] at d
  have e : (⨆ j ∈ Set.Icc (-(c : ℤ)) c, Module.End.eigenspace (ad L K h).mulVecLin (j : K)) = ⊤ := hz
  rw [e, disjoint_top] at d
  have : y ∈ (⊥ : Submodule K (Vec2 n K)) := d ▸ hy
  simpa using this

end Auxiliary12

theorem good_reduction_bound_holds2 : GoodReductionBound2 := by
  intro c
  refine ⟨4 * c, fun n L K _ _ v b ok h hz hb S => ?_⟩
  classical
  obtain ⟨b1, hinv⟩ := bounds_of_withinBounds v L ok
  have exists_injective_family_of_distinct_fibers : (0 : ℝ) ≤ b := by linarith
  have hA : RationalPeriodMap v b (ad L K h) := matBound_ad2 v L exists_injective_family_of_distinct_fibers hb
  refine ⟨aeval (ad L K h) (lagrangeSelector (Finset.Icc (-(c : ℤ)) c) ((Finset.Icc (-(c : ℤ)) c).filter (· ∈ S))),
    Polynomial.aeval_mem_adjoin_singleton ℚ _, ?_, ?_⟩
  · rw [lagrangeSelector, map_sum]
    refine Finset.sum_induction _ (RationalPeriodMap v (b ^ (4 * c))) (fun _ _ p q => p.add q) (fun _ _ => by simp [pow_nonneg exists_injective_family_of_distinct_fibers])
      fun i hi => ?_
    have hiMem : i ∈ Finset.Icc (-(c : ℤ)) c := (Finset.mem_filter.1 hi).1
    have card : ((Finset.Icc (-(c : ℤ)) c).erase i).card = 2 * c := by
      rw [Finset.card_erase_of_mem hiMem, Int.card_Icc]; omega
    have := matBound_aeval_prod v (mul_nonneg exists_injective_family_of_distinct_fibers exists_injective_family_of_distinct_fibers) (ad L K h) ((Finset.Icc (-(c : ℤ)) c).erase i) _ fun j hj => by
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      have hjIcc := Finset.mem_Icc.1 (Finset.mem_erase.1 hj).2
      have hiIcc := Finset.mem_Icc.1 hiMem
      exact matBound_lagrange_factor v b1 hA (hinv (i - j) (sub_ne_zero.2 (Ne.symm hji)) (by omega))
    rwa [card, ← sq, ← pow_mul, show 2 * (2 * c) = 4 * c by ring] at this
  · intro i y hy
    by_cases hI : i ∈ Finset.Icc (-(c : ℤ)) c
    · have hy' : ad L K h *ᵥ y = ((i : ℤ) : K) • y := by simpa using Module.End.mem_eigenspace_iff.1 hy
      rw [aeval_mulVec_eigen4 hy', aeval_lagrangeSelector _ _ (Finset.filter_subset  _ _) hI]
      constructor
      · intro hs; rw [if_pos (Finset.mem_filter.2 ⟨hI, hs⟩), one_smul]
      · intro hs; rw [if_neg (fun m => hs (Finset.mem_filter.1 m).2), zero_smul]
    · have : y = 0 := eq_zero_of_weight_out_of_range L hz (by simpa using hI) hy
      subst this; simp

end PureShimura2.PadicLevelBounds
