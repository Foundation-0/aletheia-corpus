/- Reading edition
Shows that specializing a bivariate polynomial through a residue map either preserves a
curve model or, after factorization or failure of the curve hypothesis, admits no model
outside a finite exceptional set.
-/

module
public import P.Consequences.C.CurveSpecializationAndHeightReductions
public import P.Arithmetic.N.NonModelLocusInUniversalFamily
public import P.Arithmetic.A.AlgebraicWitnessOnModelCharts

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Polynomial IntermediateField ArithmeticCore.HankelDeterminantsAndCurves ArithmeticCore.V

namespace ModelDichotomyOfBaseChange

section Point
variable {k F : Type} [Field k] [Field F] (z : RationalPoint2 k F)

theorem val_coe (u : z.A) : z.val u = z.φ u := by
  simp [RationalPoint2.val]

theorem specializePolynomial_map_subtype (B : z.A[X]) : specializePolynomial z (B.map z.A.subtype) = B.map z.φ := by
  ext j
  simp only [specializePolynomial, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, coeff_map]
  split_ifs with h
  · exact val_coe z _
  · have h0 : B.coeff j = 0 := Subtype.val_injective (by simpa using h)
    rw [h0, map_zero]

theorem spec_map_subtype (T : z.A[X][X]) : spec z (T.map (mapRingHom z.A.subtype)) = T.map (mapRingHom z.φ) := by
  ext1 j
  simp only [spec, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, coeff_map,
    coe_mapRingHom]
  split_ifs with h
  · exact specializePolynomial_map_subtype z _
  · have h0 : T.coeff j = 0 := map_injective _ Subtype.val_injective (by simpa using h)
    rw [h0, Polynomial.map_zero]

theorem spec_natDegree_le (G : k[X][X]) : (spec z G).natDegree ≤ G.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp i hi)

variable {z} {S : Finset k} (hS : ∀ s ∈ S, s ≠ 0) (hA : ∀ s ∈ S, s ∈ z.A) (hinv : ∀ s ∈ S, s⁻¹ ∈ z.A)

include hA in
theorem exists_lift_of_coeffs_subset [DecidableEq k] {T : k[X][X]} (hT : AlgebraicWitnessChart.coeffSet4 T ⊆ S) :
    ∃ T' : z.A[X][X], T'.map (mapRingHom z.A.subtype) = T :=
  AlgebraicWitnessChart.exists_lift_of_coeffs_subset _ T fun j i => by
    by_cases h0 : (T.coeff j).coeff i = 0
    · exact ⟨0, by rw [map_zero, h0]⟩
    · exact ⟨⟨_, hA _ (hT (AlgebraicWitnessChart.mem_bivariate_coeffs_of_ne_zero h0))⟩, rfl⟩

include hA in
theorem nonempty_lift_int [DecidableEq k] {p : k[X]} (hp : AlgebraicWitnessChart.coeffSet4 (C p) ⊆ S) :
    ∃ p' : z.A[X], p'.map z.A.subtype = p := by
  obtain ⟨T, hT⟩ := exists_lift_of_coeffs_subset hA hp
  refine ⟨T.coeff 0, ?_⟩
  have := congrArg (fun T => T.coeff 0) hT
  simpa [coeff_map] using this

include hS hinv in
theorem frobenius_pair_ne_zero {u : z.A} (hu : (u : k) ∈ S) : z.φ u ≠ 0 := by
  have h1 : u * ⟨_, hinv _ hu⟩ = 1 := Subtype.ext (by simpa using mul_inv_cancel₀ (hS _ hu))
  intro h0
  have := congrArg z.φ h1
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

include hS hinv in
theorem leadingCoeff_spec_ne_zero [DecidableEq k] {p : k[X]} {p' : z.A[X]} (h : p'.map z.A.subtype = p) (hp : p ≠ 0)
    (hsub : AlgebraicWitnessChart.coeffSet4 (C p) ⊆ S) : z.φ p'.leadingCoeff ≠ 0 := by
  apply frobenius_pair_ne_zero hS hinv
  have hl : (p'.leadingCoeff : k) = p.leadingCoeff := by
    rw [← h, leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  rw [hl]
  have hmem := AlgebraicWitnessChart.mem_bivariate_coeffs_of_ne_zero (P := C p) (j := 0) (i := p.natDegree)
    (by rw [coeff_C_zero]; exact leadingCoeff_ne_zero.mpr hp)
  rw [coeff_C_zero] at hmem
  exact hsub hmem

include hS hinv in
theorem leading_leadingCoeff_spec_ne_zero [DecidableEq k] {T : k[X][X]} {T' : z.A[X][X]}
    (h : T'.map (mapRingHom z.A.subtype) = T) (hT : T ≠ 0) (hsub : AlgebraicWitnessChart.coeffSet4 T ⊆ S) :
    z.φ T'.leadingCoeff.leadingCoeff ≠ 0 := by
  apply frobenius_pair_ne_zero hS hinv
  have hl : (T'.leadingCoeff.leadingCoeff : k) = T.leadingCoeff.leadingCoeff := by
    rw [← h, leadingCoeff_map_of_injective (map_injective _ Subtype.val_injective), coe_mapRingHom,
      leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  rw [hl]
  exact hsub (AlgebraicWitnessChart.mem_bivariate_coeffs_of_ne_zero (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hT)))

end Point

theorem map_ne_zero_of_leadingCoeff {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) {p : R[X]}
    (h : f p.leadingCoeff ≠ 0) : p.map f ≠ 0 := fun h0 => h (by rw [leadingCoeff, ← coeff_map, h0, coeff_zero])

theorem mem_and_inv_mem_of_model {k F : Type} [Field k] [Field F] [DecidableEq k] {z : RationalPoint2 k F} {S : Finset k}
    (h : HasFiniteFieldModel z (S ∪ S.image (·⁻¹))) : (∀ s ∈ S, s ∈ z.A) ∧ ∀ s ∈ S, s⁻¹ ∈ z.A :=
  ⟨fun s hs => h.1 s (Finset.mem_union_left _ hs),
    fun _ hs => h.1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))⟩

theorem exists_triangular_factorization {k : Type} [Field k] (G : k[X][X]) (hpos : 0 < G.natDegree)
    (hirr : ¬ Irreducible (G.map (algebraMap k[X] (FractionRing k[X])))) :
    ∃ (A B : k[X][X]) (d : k[X]), d ≠ 0 ∧ 0 < A.natDegree ∧ 0 < B.natDegree ∧ A * B = C d * G := by
  set ψ := algebraMap k[X] (FractionRing k[X]) with hψ
  have hinj : Function.Injective ψ := IsFractionRing.injective _ _
  have hS : ∀ s : FractionRing k[X], ∃ m ∈ nonZeroDivisors k[X], ψ m * s ∈ Set.range ψ := by
    intro s
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors k[X]) s
    exact ⟨b, b.2, a, by rw [mul_comm]; exact hab.symm⟩
  have hGDeg : (G.map ψ).natDegree = G.natDegree := natDegree_map_eq_of_injective hinj G
  have hunit : ¬ IsUnit (G.map ψ) := fun h => by
    rw [natDegree_eq_zero_of_isUnit h] at hGDeg; omega
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, G.map ψ = a * b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
    rw [irreducible_iff] at hirr; push Not at hirr; exact hirr hunit
  have hP0 : G.map ψ ≠ 0 := fun h => by rw [h, natDegree_zero] at hGDeg; omega
  have ha0 : a ≠ 0 := by rintro rfl; exact hP0 (by rw [hab, zero_mul])
  have hbNe20 : b ≠ 0 := by rintro rfl; exact hP0 (by rw [hab, mul_zero])
  obtain ⟨α, hα, hA⟩ := NonModelLocusWitness.exists_mul_mem_lifts _ _ hS a
  obtain ⟨β, hβ, hB⟩ := NonModelLocusWitness.exists_mul_mem_lifts _ _ hS b
  obtain ⟨A, hA⟩ := (mem_lifts _).1 hA
  obtain ⟨B, hB⟩ := (mem_lifts _).1 hB
  have hADeg : A.natDegree = a.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj A, hA,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hα))]
  have hBDeg : B.natDegree = b.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj B, hB,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hβ))]
  refine ⟨A, B, α * β, mul_ne_zero (nonZeroDivisors.ne_zero hα) (nonZeroDivisors.ne_zero hβ),
    hADeg ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit ha0 ha),
    hBDeg ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit hbNe20 hb), ?_⟩
  apply map_injective _ hinj
  rw [Polynomial.map_mul, Polynomial.map_mul, hA, hB, Polynomial.map_C, hab, map_mul, C_mul]
  ring

open AlgebraicWitnessChart in
theorem no_model_after_spec_of_factor {k : Type} [Field k] {G A B : k[X][X]} {d : k[X]} (hd : d ≠ 0) (hA : 0 < A.natDegree)
    (hB : 0 < B.natDegree) (hAB : A * B = C d * G) : ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F]
      (z : RationalPoint2 k F), HasFiniteFieldModel z Γ → ∀ (K : Type) [Field K] [Algebra F K] (t y : K), IsCurveFunctionField F K →
        ¬ importedIsModel (spec z G) t y := by
  classical
  set S := coeffSet4 A ∪ coeffSet4 B ∪ coeffSet4 (C d) ∪ coeffSet4 G with hSDef
  have hS : ∀ s ∈ S, s ≠ 0 := by
    intro s hs
    simp only [hSDef, Finset.mem_union] at hs
    rcases hs with ((h | h) | h) | h <;> exact ne_zero_of_mem_bivariate_coeffs h
  refine ⟨S ∪ S.image (·⁻¹), fun F _ _ z hz K _ _ t y _ hM => ?_⟩
  obtain ⟨hMem206, hinv⟩ := mem_and_inv_mem_of_model hz
  have hsA : coeffSet4 A ⊆ S := fun s hs => by simp [hSDef, hs]
  have hsB : coeffSet4 B ⊆ S := fun s hs => by simp [hSDef, hs]
  have hDCoeffs : coeffSet4 (C d) ⊆ S := fun s hs => by simp [hSDef, hs]
  have hsG : coeffSet4 G ⊆ S := fun s hs => by simp [hSDef, hs]
  obtain ⟨A', hA'⟩ := exists_lift_of_coeffs_subset hMem206 hsA
  obtain ⟨B', hB'⟩ := exists_lift_of_coeffs_subset hMem206 hsB
  obtain ⟨d', hd'⟩ := nonempty_lift_int hMem206 hDCoeffs
  obtain ⟨G', hG'⟩ := exists_lift_of_coeffs_subset hMem206 hsG
  have hFirstMap : Function.Injective (Polynomial.map z.A.subtype) := map_injective _ Subtype.val_injective
  have hinj : Function.Injective (Polynomial.map (mapRingHom z.A.subtype)) := map_injective _ hFirstMap
  have hProdEq43 : A' * B' = C d' * G' := hinj (by
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, hA', hB', hd', hG', hAB])
  rw [← hG', spec_map_subtype] at hM
  have hAPrimeDeg : A'.natDegree = A.natDegree := by rw [← hA', natDegree_map_eq_of_injective hFirstMap]
  have hBPrimeDeg : B'.natDegree = B.natDegree := by rw [← hB', natDegree_map_eq_of_injective hFirstMap]
  exact NonModelLocusWitness.not_model_of_factorization z.φ hProdEq43 (hAPrimeDeg ▸ hA) (hBPrimeDeg ▸ hB)
    (leadingCoeff_spec_ne_zero hS hinv hd' hd hDCoeffs)
    (leading_leadingCoeff_spec_ne_zero hS hinv hA' (ne_zero_of_natDegree_gt hA) hsA)
    (leading_leadingCoeff_spec_ne_zero hS hinv hB' (ne_zero_of_natDegree_gt hB) hsB) t y hM

open AlgebraicWitnessChart in
theorem no_model_after_spec_of_not_curve {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}
    (hM : importedIsModel G t y) (hnc : ¬ IsCurveFunctionField k K) : ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F]
      (z : RationalPoint2 k F), HasFiniteFieldModel z Γ → ∀ (K' : Type) [Field K'] [Algebra F K'] (t' y' : K'), IsCurveFunctionField F K' →
        ¬ importedIsModel (spec z G) t' y' := by
  classical
  obtain ⟨x, hxAlg, hxNotBase⟩ : ∃ x : K, IsAlgebraic k x ∧ ∀ c, algebraMap k K c ≠ x := by
    by_contra hcon
    push Not at hcon
    exact hnc ⟨⟨t, hM.transcendental, finiteDimensional_of_model hM⟩, hcon⟩
  obtain ⟨μ, hμ0, hMuRoot⟩ := hxAlg
  obtain ⟨P, b, hbNe20, hPdeg, hPx⟩ := exists_bounded_model_fraction hM x
  obtain ⟨E, Q, hENeZero, hModelEq⟩ := model_dvd_after_clearing_denominators hM (H := integralTransform μ P b μ.natDegree)
    (by rw [eval_integralTransform μ P b le_rfl hPx, hMuRoot, mul_zero])
  have hPb : ∀ c, P ≠ C (C c * b) := by
    rintro c rfl
    apply hxNotBase c
    have hb' := aeval_ne_zero_of_transcendental9 hM.transcendental hbNe20
    rw [eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C] at hPx
    exact mul_right_cancel₀ hb' (hPx.trans (mul_comm _ _))
  obtain ⟨j, i, hw⟩ := exists_nonzero_coefficient_minor hbNe20 hPb
  set S := coeffSet4 P ∪ coeffSet4 (C b) ∪ coeffSet4 (C μ) ∪ coeffSet4 (C E) ∪ coeffSet4 Q ∪ coeffSet4 G ∪
    {coefficientMinor P b j i b.natDegree} with hSDef
  have hS : ∀ s ∈ S, s ≠ 0 := by
    intro s hs
    simp only [hSDef, Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with (((((h | h) | h) | h) | h) | h) | h
    all_goals first
      | exact ne_zero_of_mem_bivariate_coeffs h
      | (subst h; exact hw)
  refine ⟨S ∪ S.image (·⁻¹), fun F _ _ z hz K' _ _ t' y' hTY hM' => ?_⟩
  obtain ⟨hMem206, hinv⟩ := mem_and_inv_mem_of_model hz
  have hsP : coeffSet4 P ⊆ S := fun s hs => by simp [hSDef, hs]
  have hBCoeffs : coeffSet4 (C b) ⊆ S := fun s hs => by simp [hSDef, hs]
  have hsμ : coeffSet4 (C μ) ⊆ S := fun s hs => by simp [hSDef, hs]
  have hECoeffs : coeffSet4 (C E) ⊆ S := fun s hs => by simp [hSDef, hs]
  have hQCoeffs : coeffSet4 Q ⊆ S := fun s hs => by simp [hSDef, hs]
  have hsG : coeffSet4 G ⊆ S := fun s hs => by simp [hSDef, hs]
  obtain ⟨P', hP'⟩ := exists_lift_of_coeffs_subset hMem206 hsP
  obtain ⟨Q', hQ'⟩ := exists_lift_of_coeffs_subset hMem206 hQCoeffs
  obtain ⟨G', hG'⟩ := exists_lift_of_coeffs_subset hMem206 hsG
  obtain ⟨b', hb'⟩ := nonempty_lift_int hMem206 hBCoeffs
  obtain ⟨μ', hμ'⟩ := nonempty_lift_int hMem206 hsμ
  obtain ⟨E', hELift⟩ := nonempty_lift_int hMem206 hECoeffs
  have hFirstMap : Function.Injective (Polynomial.map z.A.subtype) := map_injective _ Subtype.val_injective
  have hinj : Function.Injective (Polynomial.map (mapRingHom z.A.subtype)) := map_injective _ hFirstMap
  have hProdEq43 : C E' * integralTransform μ' P' b' μ.natDegree = G' * Q' := by
    apply hinj
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, integralTransform_map, coe_mapRingHom, hELift, hμ', hP', hb', hG', hQ',
      hModelEq]
  rw [← hG', spec_map_subtype] at hM'
  have hEMapNe := map_ne_zero_of_leadingCoeff _ (leadingCoeff_spec_ne_zero hS hinv hELift hENeZero hECoeffs)
  have hBMapNe := map_ne_zero_of_leadingCoeff _ (leadingCoeff_spec_ne_zero hS hinv hb' hbNe20 hBCoeffs)
  have hMuMapNe := map_ne_zero_of_leadingCoeff _ (leadingCoeff_spec_ne_zero hS hinv hμ' hμ0 hsμ)
  have hGMapNe := map_ne_zero_of_leadingCoeff _
    (leading_leadingCoeff_spec_ne_zero hS hinv hG' (ne_zero_of_natDegree_gt hM.natDegree_pos) hsG)
  have hGDegMap : (G'.map (mapRingHom z.φ)).natDegree = G.natDegree := by
    rw [natDegree_map_of_leadingCoeff_ne_zero _ hGMapNe, ← hG',
      natDegree_map_eq_of_injective (by rw [coe_mapRingHom]; exact hFirstMap)]
  have hMapEq : C (E'.map z.φ) * integralTransform (μ'.map z.φ) (P'.map (mapRingHom z.φ)) (b'.map z.φ) μ.natDegree =
      G'.map (mapRingHom z.φ) * Q'.map (mapRingHom z.φ) := by
    have := congrArg (Polynomial.map (mapRingHom z.φ)) hProdEq43
    rwa [Polynomial.map_mul, Polynomial.map_mul, map_C, integralTransform_map, coe_mapRingHom] at this
  have hEvalEq := congrArg (fun T => T.eval₂ (aeval t').toRingHom y') hMapEq
  simp only [eval₂_mul, eval₂_C, hM'.root, zero_mul] at hEvalEq
  have hbt := aeval_ne_zero_of_transcendental9 hM'.transcendental hBMapNe
  set x' := (P'.map (mapRingHom z.φ)).eval₂ (aeval t').toRingHom y' / aeval t' (b'.map z.φ)
  have hx' : (P'.map (mapRingHom z.φ)).eval₂ (aeval t').toRingHom y' = aeval t' (b'.map z.φ) * x' :=
    (mul_div_cancel₀ _ hbt).symm
  have hMuDegLe : (μ'.map z.φ).natDegree ≤ μ.natDegree :=
    natDegree_map_le.trans (by rw [← hμ', natDegree_map_eq_of_injective Subtype.val_injective])
  rw [eval_integralTransform _ _ _ hMuDegLe hx'] at hEvalEq
  have hMuMapRoot : aeval x' (μ'.map z.φ) = 0 := by
    rcases mul_eq_zero.mp hEvalEq with h | h
    · exact absurd h (aeval_ne_zero_of_transcendental9 hM'.transcendental hEMapNe)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ hbt)
      · exact h
  obtain ⟨c, hc⟩ := hTY.2 x' ⟨μ'.map z.φ, hMuMapNe, hMuMapRoot⟩
  have hPDiffZero : P'.map (mapRingHom z.φ) - C (C c * b'.map z.φ) = 0 := by
    apply eq_zero_of_natDegree_lt hM'
    · calc (P'.map (mapRingHom z.φ) - C (C c * b'.map z.φ)).natDegree
          ≤ max (P'.map (mapRingHom z.φ)).natDegree (C (C c * b'.map z.φ)).natDegree := natDegree_sub_le _ _
        _ = (P'.map (mapRingHom z.φ)).natDegree := by rw [natDegree_C, max_eq_left (Nat.zero_le _)]
        _ ≤ P'.natDegree := natDegree_map_le
        _ = P.natDegree := by rw [← hP', natDegree_map_eq_of_injective hFirstMap]
        _ < G.natDegree := hPdeg
        _ = (G'.map (mapRingHom z.φ)).natDegree := hGDegMap.symm
    · rw [eval₂_sub, eval₂_C, hx', ← hc]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C]
      ring
  have hmem : ((coefficientMinor P' b' j i b.natDegree : z.A) : k) ∈ S := by
    rw [show ((coefficientMinor P' b' j i b.natDegree : z.A) : k) = z.A.subtype (coefficientMinor P' b' j i b.natDegree) from rfl,
      ← coefficient_minor_map, hP', hb']
    simp [hSDef]
  apply frobenius_pair_ne_zero hS hinv hmem
  rw [← coefficient_minor_map, sub_eq_zero.mp hPDiffZero, coefficient_minor_constant_mul]

end ModelDichotomyOfBaseChange

open ModelDichotomyOfBaseChange in
theorem model_dichotomy_of_base_change : ModelDichotomyOfBaseChange := by
  intro _ k _ _ G
  by_cases hc : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), IsCurveFunctionField k K ∧ importedIsModel G t y
  · exact Or.inl hc
  refine Or.inr ?_
  rcases Nat.eq_zero_or_pos G.natDegree with h0 | hpos
  · refine ⟨∅, fun F _ _ z _ K _ _ t y _ hM => ?_⟩
    have := spec_natDegree_le z G
    have := hM.natDegree_pos
    omega
  by_cases hirr : Irreducible (G.map (algebraMap k[X] (FractionRing k[X])))
  · obtain ⟨K, _, _, t, y, hM⟩ := NonModelLocusWitness.exists_model_of_irreducible G hpos hirr
    exact no_model_after_spec_of_not_curve hM fun hC => hc ⟨K, _, _, t, y, hC, hM⟩
  · obtain ⟨A, B, d, hd, hA, hB, hAB⟩ := exists_triangular_factorization G hpos hirr
    exact no_model_after_spec_of_factor hd hA hB hAB

end ArithmeticResults.Curves2
