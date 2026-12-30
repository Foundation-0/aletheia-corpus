import AbcConjecture.NumberFields.CurveHeightBound.NonVacuity
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.NormMap

namespace AbcNumberFields.D
open Polynomial

private theorem sextic_monic : sexticCurve.Monic := monic_X_pow_sub_C _ two_ne_zero

private theorem sextic_natDegree : sexticCurve.natDegree = 2 := natDegree_X_pow_sub_C

private theorem coeff_coeffwisePderiv_eq {K : Type} [Field K] (i : Fin 2) (G : (BinaryFormRing K)[X]) (n : ℕ) :
    (dv i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  unfold dv
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

private theorem sextic_coeff (n : ℕ) : sexticCurve.coeff n =
    if n = 2 then 1 else if n = 0 then -(MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6) else 0 := by
  simp only [sexticCurve, coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> first | omega | simp_all

private theorem derivCombination_sexticCurve : fD sexticCurve 1 0 0 = C (-(6 * MvPolynomial.X 0 ^ 5) : BinaryFormRing ℚ) := by
  ext n : 1
  simp only [fD, map_one, one_mul, map_zero, zero_mul, add_zero, coeff_coeffwisePderiv_eq, coeff_C, sextic_coeff]
  split_ifs <;> subst_vars <;> simp_all [Derivation.leibniz_pow]

private theorem res_C (c : BinaryFormRing ℚ) : res sexticCurve (C c) = c ^ 2 := by
  unfold res
  rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq,
    Algebra.norm_algebraMap_of_basis (AdjoinRoot.powerBasis' sextic_monic).basis, Fintype.card_fin,
    AdjoinRoot.powerBasis'_dim, sextic_natDegree]

private theorem eval_res_derivative :
    MvPolynomial.eval ![0, 1] (res sexticCurve (derivative sexticCurve)) = 4 := by
  unfold res
  rw [norm_mk_map (MvPolynomial.eval ![(0 : ℚ), 1]) sextic_monic]
  have hmap : sexticCurve.map (MvPolynomial.eval ![(0 : ℚ), 1]) = X ^ 2 - C (-1 : ℚ) := by
    simp [sexticCurve]
  have hdmap : (derivative sexticCurve).map (MvPolynomial.eval ![(0 : ℚ), 1]) = C 2 * X := by
    rw [← derivative_map, hmap]
    simp
    rw [one_add_one_eq_two]
    exact (map_ofNat C 2).symm
  rw [hmap, hdmap]
  have hP : (X ^ 2 - C (-1 : ℚ)).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hP0 : (X ^ 2 - C (-1 : ℚ)) ≠ 0 := hP.ne_zero
  have hdim : (AdjoinRoot.powerBasis hP0).dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  have hroot : Algebra.norm ℚ (AdjoinRoot.root (X ^ 2 - C (-1 : ℚ))) = 1 := by
    have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis hP0)
    rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hP0, hP.leadingCoeff, inv_one, map_one, mul_one, hdim] at h
    rw [h]
    simp
  have hfin : Module.finrank ℚ (AdjoinRoot (X ^ 2 - C (-1 : ℚ))) = 2 := by
    rw [(AdjoinRoot.powerBasis hP0).finrank, hdim]
  rw [map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
    hroot, hfin]
  norm_num

theorem dataInhabited : DataInhabited := by
  refine ⟨by norm_num, le_rfl, ⟨sextic_monic, sextic_natDegree, ?_⟩, MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_⟩
  · intro i hi
    rw [sextic_coeff]
    interval_cases i
    · rw [ite_eq_right (by norm_num), ite_eq_left rfl]
      exact ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 6).sub (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) 6)).neg
    · rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      exact MvPolynomial.isHomogeneous_zero (Fin 2) ℚ _
    · rw [ite_eq_left rfl]
      exact MvPolynomial.isHomogeneous_one (Fin 2) ℚ
  ·
    set Qb := AlgebraicClosure ℚ
    have hG : sexticCurve.map (MvPolynomial.map (algebraMap ℚ Qb)) =
        X ^ 2 - C ((MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) Qb)) := by
      simp [sexticCurve]
    rw [hG]
    have hmon : (X ^ 2 - C ((MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) Qb))).Monic :=
      monic_X_pow_sub_C _ two_ne_zero
    by_contra hn
    obtain ⟨c₁, c₂, h0, h1⟩ := (hmon.not_irreducible_iff_exists_add_mul_eq_coeff natDegree_X_pow_sub_C).1 hn
    simp only [coeff_sub, coeff_X_pow, coeff_C] at h0 h1
    norm_num at h0 h1
    have hc : c₂ = -c₁ := by linear_combination -h1
    subst hc
    have hsq : (MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) Qb) = c₁ * c₁ := by
      linear_combination -h0
    let ψ : MvPolynomial (Fin 2) Qb →+* Qb[X] := (MvPolynomial.aeval (![X, 1] : Fin 2 → Qb[X])).toRingHom
    have hψ := congrArg ψ hsq
    simp only [map_sub, map_pow, map_mul] at hψ
    have hX0 : ψ (MvPolynomial.X 0) = X := by simp [ψ]
    have hX1 : ψ (MvPolynomial.X 1) = 1 := by simp [ψ]
    rw [hX0, hX1, one_pow] at hψ
    have hsf : Squarefree (X ^ 6 - C (1 : Qb)) :=
      (separable_X_pow_sub_C (1 : Qb) (by norm_num) one_ne_zero).squarefree
    have hu : IsUnit (ψ c₁) := hsf _ ⟨1, by rw [map_one, ← hψ, mul_one]⟩
    have hdeg := natDegree_eq_zero_of_isUnit (hψ ▸ hu.mul hu : IsUnit (X ^ 6 - (1 : Qb[X])))
    rw [← map_one C, natDegree_X_pow_sub_C] at hdeg
    exact absurd hdeg (by norm_num)
  ·
    intro h hΔ hΦ
    rw [derivCombination_sexticCurve, res_C] at hΦ
    have hΦ' : h ∣ MvPolynomial.X 0 ^ 10 := by
      have h36 : (-(6 * MvPolynomial.X 0 ^ 5) : BinaryFormRing ℚ) ^ 2 = MvPolynomial.C (36 : ℚ) * MvPolynomial.X 0 ^ 10 := by
        rw [map_ofNat]; ring
      rw [h36] at hΦ
      have hu36 : IsUnit (MvPolynomial.C (36 : ℚ) : BinaryFormRing ℚ) :=
        IsUnit.of_mul_eq_one (MvPolynomial.C (1 / 36 : ℚ)) (by rw [← map_mul]; norm_num)
      exact (hu36.dvd_mul_left).1 hΦ
    obtain ⟨i, hi, u, hu⟩ := (dvd_prime_pow MvPolynomial.X_prime 10).1 hΦ'
    have hh0 : h ≠ 0 := by
      rintro rfl
      have := zero_dvd_iff.1 hΦ'
      exact pow_ne_zero 10 (MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2)) this
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hdeg : h.totalDegree + (u : BinaryFormRing ℚ).totalDegree = 0 := by
        rw [← MvPolynomial.totalDegree_mul_of_isDomain hh0 u.ne_zero, hu, pow_zero,
          MvPolynomial.totalDegree_one]
      omega
    · exfalso
      have hX : (MvPolynomial.X 0 : BinaryFormRing ℚ) ∣ res sexticCurve (derivative sexticCurve) := by
        refine dvd_trans ?_ hΔ
        refine ⟨MvPolynomial.X 0 ^ (i - 1) * ((u⁻¹ : (BinaryFormRing ℚ)ˣ) : BinaryFormRing ℚ), ?_⟩
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos, ← hu, mul_assoc, Units.mul_inv, mul_one]
      have := map_dvd (MvPolynomial.eval ![(0 : ℚ), 1]) hX
      rw [eval_res_derivative] at this
      simp at this

end AbcNumberFields.D
