/- Reading edition
Uses inverse linear substitutions that preserve total degree to derive the rational sector
dichotomy from transformation and quantitative estimates.
-/

module
public import P.Arithmetic.S.SectorPackingReductionFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.sourceSectorPacking
open MvPolynomial ArithmeticCore.Deduction2.BinaryValues2

private theorem total_degree_aeval_linear_le3 (L : Fin 2 → BinaryPolynomial2) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (g : BinaryPolynomial2) : (aeval L g).totalDegree ≤ g.totalDegree := by
  conv_lhs => rw [g.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hL i)

private def inverseLinearSubstitution (a b : ℚ) : BinaryPolynomial2 →ₐ[ℚ] BinaryPolynomial2 := aeval ![C a⁻¹ * (X 0 + C b * X 1), X 1]

private def inverseShearHom (a b : ℚ) : BinaryPolynomial2 →ₐ[ℚ] BinaryPolynomial2 := aeval ![C a * X 0 - C b * X 1, X 1]

private theorem inverse_shear_comp_shear {a b : ℚ} (ha : a ≠ 0) :
    (inverseShearHom a b).comp (inverseLinearSubstitution a b) = AlgHom.id ℚ BinaryPolynomial2 := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp [inverseLinearSubstitution, inverseShearHom, ← C_mul, ← mul_assoc, ha]
  · simp [inverseLinearSubstitution, inverseShearHom]

private theorem shear_comp_inverse_shear {a b : ℚ} (ha : a ≠ 0) :
    (inverseLinearSubstitution a b).comp (inverseShearHom a b) = AlgHom.id ℚ BinaryPolynomial2 := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp [inverseLinearSubstitution, inverseShearHom]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
    ring
  · simp [inverseLinearSubstitution, inverseShearHom]

private theorem inverse_shear_coord_degree_le_one (a b : ℚ) (i : Fin 2) :
    (![C a * X 0 - C b * X 1, X 1] i : BinaryPolynomial2).totalDegree ≤ 1 := by
  fin_cases i
  · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp))
      ((totalDegree_mul _ _).trans (by simp)))
  · simp

theorem rational_sector_dichotomy_of_shear : RationalSectorDichotomyReduction := by
  intro hT hM f q hq hfDegGeThree
  set a : ℚ := (q.num : ℚ) with haDef
  set b : ℚ := (q.den : ℚ) with hbDef2
  have ha : 0 < a := by rw [haDef]; exact_mod_cast Rat.num_pos.mpr hq
  have hb : 0 < b := by rw [hbDef2]; exact_mod_cast q.den_pos
  have hqEq : q = a / b := (Rat.num_div_den q).symm
  let σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2 := AlgEquiv.ofAlgHom (inverseLinearSubstitution a b) (inverseShearHom a b)
    (shear_comp_inverse_shear ha.ne') (inverse_shear_comp_shear ha.ne')
  have hTransformApply : ∀ z, automorphismPointMap σ z = (a⁻¹ * (z.1 + b * z.2), z.2) := by
    intro z
    simp [σ, automorphismPointMap, ev, inverseLinearSubstitution]
  have h0 : automorphismPointMap σ 0 = 0 := by rw [hTransformApply]; simp
  have hpre : automorphismPointMap σ ⁻¹' slopeSector q = firstQuadrant := by
    ext z
    simp only [Set.mem_preimage, hTransformApply, slopeSector, firstQuadrant, Set.mem_ofPred_eq]
    have key : ((z.2 : ℝ) ≤ (q : ℝ) * ((a⁻¹ * (z.1 + b * z.2) : ℚ) : ℝ)) ↔ 0 ≤ z.1 := by
      rw [← Rat.cast_mul, Rat.cast_le, hqEq]
      have e : a / b * (a⁻¹ * (z.1 + b * z.2)) = z.1 / b + z.2 := by
        field_simp
      rw [e, le_add_iff_nonneg_left]
      exact ⟨fun h => by simpa [hb.ne'] using mul_nonneg h hb.le, fun h => div_nonneg h hb.le⟩
    rw [key]
    tauto
  have hsurj : Function.Surjective (automorphismPointMap σ) := (hT σ f firstQuadrant h0).2.1.2
  have hImageEq : automorphismPointMap σ '' firstQuadrant = slopeSector q := by rw [← hpre, Set.image_preimage_eq _ hsurj]
  have hint : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ,
      automorphismPointMap σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z
    refine ⟨(q.num * z.1 - q.den * z.2, z.2), ?_⟩
    rw [hTransformApply]
    ext
    · simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, haDef, hbDef2]
      field_simp
      ring
    · rfl
  have hDegreeGe : 3 ≤ (σ f).totalDegree := by
    refine hfDegGeThree.trans ?_
    calc f.totalDegree = (inverseShearHom a b (inverseLinearSubstitution a b f)).totalDegree := by
          rw [← AlgHom.comp_apply, inverse_shear_comp_shear ha.ne', AlgHom.id_apply]
      _ ≤ (inverseLinearSubstitution a b f).totalDegree :=
          total_degree_aeval_linear_le3 _ (inverse_shear_coord_degree_le_one a b) _
  rcases hM (σ f) hDegreeGe with h | h
  · left
    rw [← hImageEq]
    exact (hT σ f firstQuadrant h0).2.2.2.2.2.2 hint h
  · right
    exact (hT σ f (slopeSector q) h0).2.2.2.2.2.1 (by rwa [hpre])

end ArithmeticCore.Deduction2.sourceSectorPacking
