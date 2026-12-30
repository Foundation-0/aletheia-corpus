import AbcConjecture.NumberFields.RelativeDiscriminant.Descent
import AbcConjecture.NumberFields.RelativeDiscriminant.CoefficientHeight.Invariance
import AbcConjecture.NumberFields.RelativeDiscriminant.CoefficientHeight.CharpolyRoots
import AbcConjecture.NumberFields.RelativeDiscriminant.CoefficientHeight.LocalGlobal
import AbcConjecture.NumberFields.RelativeDiscriminant.CoefficientHeight.LocalBounds

namespace AbcNumberFields.Relative
open Polynomial NumberField Module Height Height.AdmissibleAbsValues
open AbcVojtaHyperbolicity (ht)

namespace CoeffHeight

theorem ht_le_of_mulHeight₁_le {K : Type} [Field K] [NumberField K] {ι : Type} (s : Finset ι) (y : ι → K) (x : K)
    {C : ℝ} (hC : 0 < C) (e : ℕ) (h : mulHeight₁ x ≤ C ^ totalWeight K * ∏ i ∈ s, mulHeight₁ (y i) ^ e) :
    ht x ≤ Real.log C + e * ∑ i ∈ s, ht (y i) := by
  have hw : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have hlog : Real.log (mulHeight₁ x) ≤ totalWeight K * Real.log C + e * ∑ i ∈ s, Real.log (mulHeight₁ (y i)) := by
    have hpos : ∀ i ∈ s, 0 < mulHeight₁ (y i) ^ e := fun i _ => pow_pos (mulHeight₁_pos _) e
    refine (Real.log_le_log (mulHeight₁_pos x) h).trans (le_of_eq ?_)
    rw [Real.log_mul (pow_pos hC _).ne' (Finset.prod_pos hpos).ne', Real.log_pow,
      Real.log_prod (fun i hi => (hpos i hi).ne'), Finset.mul_sum]
    simp only [Real.log_pow]
  have hht : ∀ z : K, ht z = Real.log (mulHeight₁ z) / finrank ℚ K := fun z => rfl
  have key : Real.log C + e * ∑ i ∈ s, ht (y i) =
      (totalWeight K * Real.log C + e * ∑ i ∈ s, Real.log (mulHeight₁ (y i))) / finrank ℚ K := by
    simp only [hht, totalWeight_eq_finrank, ← Finset.sum_div]
    field_simp
  rw [key, hht]
  exact div_le_div_of_nonneg_right hlog hw.le

end CoeffHeight

open CoeffHeight in
theorem coefficientHeight : CoefficientHeight := by
  intro k F _ _ _ _ _ d x₀ hd
  classical
  set p : k[X] := (Algebra.lmul k F x₀).charpoly with hp
  have hmonic : p.Monic := LinearMap.charpoly_monic _
  have hdeg : p.natDegree = d := by rw [hp, LinearMap.charpoly_natDegree, hd]
  have hd0 : 0 < d := hd ▸ finrank_pos
  have hcoef : ∀ l : Fin d, charCoeff k d x₀ l = p.coeff l := fun l => rfl
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  constructor
  ·
    set a : Fin d → F := fun l => algebraMap k F (charCoeff k d x₀ l) with ha
    have hroot : x₀ ^ d + ∑ l, a l * x₀ ^ (l : ℕ) = 0 := by
      have h0 := Algebra.aeval_self_charpoly_lmul (R := k) x₀
      rw [← hp, aeval_eq_sum_range, hdeg, Finset.sum_range_succ, ← hdeg, hmonic.coeff_natDegree, hdeg, one_smul,
        ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i • x₀ ^ i)] at h0
      rw [← h0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def]
      rfl
    have hH : mulHeight₁ x₀ ≤ (d : ℝ) ^ totalWeight F * ∏ l ∈ Finset.univ, mulHeight₁ (a l) ^ 1 := by
      refine mulHeight₁_le_of_local Finset.univ a x₀ d 1 (Nat.cast_nonneg d) (fun v _ => ?_) (fun v hv => ?_)
      · simpa only [pow_one] using max_abv_root_le v hd0 a x₀ hroot
      · simpa only [pow_one] using max_abv_root_le_of_isNonarchimedean (isNonarchimedean v hv) a x₀ hroot
    have h := ht_le_of_mulHeight₁_le Finset.univ a x₀ (Nat.cast_pos.mpr hd0) 1 hH
    have hinv : ∀ l, ht (a l) = ht (charCoeff k d x₀ l) := fun l => ht_ringHom (algebraMap k F) _
    simp only [hinv, Nat.cast_one, one_mul] at h
    have hld : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hd0)).trans (by linarith)
    linarith
  ·
    intro e P hP
    set L := p.SplittingField
    have : FiniteDimensional ℚ L := Module.Finite.trans k L
    have : NumberField L := ⟨⟩
    have hsplit : (p.map (algebraMap k L)).Splits := SplittingField.splits p
    set S := (p.map (algebraMap k L)).roots with hS
    have hprod : p.map (algebraMap k L) = (S.map fun t => X - C t).prod :=
      hsplit.eq_prod_roots_of_monic (hmonic.map _)
    have hcard : Multiset.card S = d := by
      rw [← hdeg, ← natDegree_map (f := algebraMap k L)]
      exact splits_iff_card_roots.mp hsplit
    set r : Fin S.toList.length → L := S.toList.get with hr
    have hSr : Finset.univ.val.map r = S := by
      rw [Fin.univ_val_map, hr, List.ofFn_get, Multiset.coe_toList]
    have hι : Fintype.card (Fin S.toList.length) = d := by rw [Fintype.card_fin, Multiset.length_toList, hcard]
    have hrroot : ∀ i, ht (r i) = ht x₀ := fun i => by
      refine ht_eq_of_isRoot_minpoly (k := k) x₀ (r i) (isRoot_minpoly_of_isRoot_charpoly (k := k) x₀ (r i) ?_)
      have hm : r i ∈ S := Multiset.mem_toList.mp (List.get_mem _ _)
      exact (mem_roots (hmonic.map (algebraMap k L)).ne_zero).mp hm
    set y : Fin d → L := fun l => algebraMap k L (charCoeff k d x₀ l) with hy
    have hyS : ∀ l : Fin d, y l = (-1) ^ (d - l) * (Finset.univ.val.map r).esymm (d - l) := fun l => by
      have h := congrArg (fun q => Polynomial.coeff q l) hprod
      simp only [coeff_map] at h
      show algebraMap k L (p.coeff l) = _
      rw [h, Multiset.prod_X_sub_C_coeff S (by rw [hcard]; exact l.2.le), hcard, hSr]
    have habs : ∀ (v : AbsoluteValue L ℝ) (l : Fin d), v (y l) = v ((Finset.univ.val.map r).esymm (d - l)) :=
      fun v l => by rw [hyS, v.map_mul, v.map_pow, v.map_neg, v.map_one, one_pow, one_mul]
    set N : ℝ := ∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ) with hN
    have hN2 : max N 1 ≤ 2 ^ e := max_le (by rw [hN]; exact_mod_cast hP.2) (one_le_pow₀ (by norm_num))
    have hval : MvPolynomial.aeval y P = algebraMap k L (MvPolynomial.aeval (charCoeff k d x₀) P) := by
      exact (MvPolynomial.comp_aeval_apply (charCoeff k d x₀) (algebraMap k L).toIntAlgHom P).symm
    have hH : mulHeight₁ (MvPolynomial.aeval y P) ≤ (max N 1 * 2 ^ (d * e)) ^ totalWeight L *
        ∏ i ∈ Finset.univ, mulHeight₁ (r i) ^ e := by
      refine mulHeight₁_le_of_local Finset.univ r _ _ e (by positivity) (fun v _ => ?_) (fun v hv => ?_)
      · have hB : ∀ l, max (v (y l)) 1 ≤ 2 ^ d * ∏ i, max (v (r i)) 1 := fun l => by
          have h := max_abv_esymm_le v r (d - l)
          rw [hι] at h
          rw [habs]
          exact h
        have hB1 : (1 : ℝ) ≤ 2 ^ d * ∏ i, max (v (r i)) 1 := by
          have h1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
          have h2 : (1 : ℝ) ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun i _ => le_max_right _ _
          nlinarith
        refine (max_abv_aeval_le v P hP.1 y _ hB1 hB).trans (le_of_eq ?_)
        rw [mul_pow, ← pow_mul, Finset.prod_pow, mul_assoc]
      · have hna := isNonarchimedean v hv
        have hB : ∀ l, max (v (y l)) 1 ≤ ∏ i, max (v (r i)) 1 := fun l => by
          rw [habs]
          exact max_abv_esymm_le_of_isNonarchimedean hna r _
        have hB1 : (1 : ℝ) ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun i _ => le_max_right _ _
        refine (max_abv_aeval_le_of_isNonarchimedean hna P hP.1 y _ hB1 hB).trans (le_of_eq ?_)
        rw [Finset.prod_pow]
    have h := ht_le_of_mulHeight₁_le Finset.univ r _ (by positivity) e hH
    rw [hval, ht_ringHom] at h
    simp only [hrroot, Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul] at h
    have hlogC : Real.log (max N 1 * 2 ^ (d * e)) ≤ e + d * e := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h1 : Real.log (max N 1) ≤ e * Real.log 2 := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hN2
      push_cast
      nlinarith [Real.log_pos (one_lt_two : (1 : ℝ) < 2), (Nat.cast_nonneg e : (0 : ℝ) ≤ e),
        mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    have hht : 0 ≤ ht x₀ := div_nonneg (zero_le_logHeight₁ x₀) (Nat.cast_nonneg _)
    have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    nlinarith [mul_nonneg he hht, mul_nonneg (mul_nonneg he hht) (by linarith : (0 : ℝ) ≤ d - 1),
      mul_nonneg he (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - d), mul_nonneg (mul_nonneg he hht) (by linarith : (0 : ℝ) ≤ d)]

end AbcNumberFields.Relative
