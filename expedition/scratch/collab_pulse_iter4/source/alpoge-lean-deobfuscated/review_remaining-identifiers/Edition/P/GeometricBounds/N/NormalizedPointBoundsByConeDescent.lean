/- Reading edition
Combines cone valuation estimates with weighted rescaling and containment of the generated
field to derive a normalized point section bound.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.C.ConeValuationsAndCoefficientDescent

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

namespace normalized_bound_from_cone_descent

theorem comap_valuation_le_iff4 {K L : Type} [Field K] [Field L] (φ : K →+* L) (O : ValuationSubring L)
    (x y : K) : (O.comap φ).valuation x ≤ (O.comap φ).valuation y ↔
      O.valuation (φ x) ≤ O.valuation (φ y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨φ a, ValuationSubring.mem_comap.1 a.2⟩, by simp [← ha]⟩
  · rintro ⟨b, hb⟩
    by_cases hy : y = 0
    · subst hy
      have h0 : φ x = 0 := by rw [← hb]; simp
      have hx : x = 0 := (map_eq_zero φ).1 h0
      exact ⟨0, by simp [hx]⟩
    · have hyNeZero : φ y ≠ 0 := (map_ne_zero φ).2 hy
      have hxy : φ (x / y) = b := by rw [map_div₀, ← hb, mul_div_cancel_right₀ _ hyNeZero]
      refine ⟨⟨x / y, ValuationSubring.mem_comap.2 (hxy ▸ b.2)⟩, ?_⟩
      exact div_mul_cancel₀ x hy

theorem valuation_eq_one_of_mem_of_inv_mem5 {K : Type} [Field K] (O : ValuationSubring K) {x : K} (h1 : x ∈ O)
    (h2 : x⁻¹ ∈ O) (hx : x ≠ 0) : O.valuation x = 1 := by
  have hu : IsUnit (⟨x, h1⟩ : O) :=
    IsUnit.of_mul_eq_one (⟨x⁻¹, h2⟩ : O) (Subtype.ext (by simp [hx]))
  simpa using (ValuationSubring.valuation_eq_one_iff O ⟨x, h1⟩).1 hu

theorem aeval_comp_eq_map_aeval4 {L L' : Type} [CommRing L] [CommRing L'] (φ : L →+* L') {N : ℕ}
    (y : Fin N → L) (p : MvPolynomial (Fin N) ℤ) : aeval (φ ∘ y) p = φ (aeval y p) := by
  have h := MvPolynomial.comp_aeval_apply y φ.toIntAlgHom p
  simpa [Function.comp_def] using h.symm

theorem aeval_int_mem_valuation_subring6 {K : Type} [Field K] (O : ValuationSubring K) {N : ℕ}
    (p : MvPolynomial (Fin N) ℤ) {y : Fin N → K} (hy : ∀ i, y i ∈ O) : aeval y p ∈ O := by
  have h := aeval_comp_eq_map_aeval4 O.toSubring.subtype (fun i => (⟨y i, hy i⟩ : O.toSubring)) p
  have h2 : (O.toSubring.subtype ∘ fun i => (⟨y i, hy i⟩ : O.toSubring)) = y := rfl
  rw [h2] at h
  rw [h]
  exact (aeval (fun i => (⟨y i, hy i⟩ : O.toSubring)) p).2

theorem scale_scale (Q : System) {L : Type} [Field L] (μ ν : L) (y : Fin Q.N → L) :
    Q.scale_transfer_props μ (Q.scale_transfer_props ν y) = Q.scale_transfer_props (μ * ν) y := by
  funext p
  simp only [System.scale_transfer_props, mul_zpow]
  ring

theorem map_weighted_scale (Q : System) {K L : Type} [Field K] [Field L] (φ : K →+* L) (μ : K)
    (y : Fin Q.N → K) : φ ∘ Q.scale_transfer_props μ y = Q.scale_transfer_props (φ μ) (φ ∘ y) := by
  funext p
  simp [System.scale_transfer_props, map_zpow₀]

theorem scale_one (Q : System) {L : Type} [Field L] (y : Fin Q.N → L) :
    Q.scale_transfer_props (1 : L) y = y := by
  funext p
  simp [System.scale_transfer_props]

theorem cone_condition_of_rescaled_chart (hScaling4 : SystemScalingProperties) {Q : System} (hBoxEst4 : Q.BoxEstimates) {n : ℕ} {X : DifferentialField n}
    (R : EulerExtension X) {x : Fin Q.N → X.K} (hPoint4 : Q.IsPoint2 x) (hSplit7 : Q.IsSplitAlong x)
    (O : ValuationSubring R.Ω) (hQ : ∀ q : ℚ, (q : R.Ω) ∈ O) {a : X.K} (ha : a ≠ 0)
    (hw : O.valuation (R.u * algebraMap X.K R.Ω a) = 1) {z : Fin Q.r × (Fin Q.N → X.K)}
    (hz : z ∈ Q.forms2 x) (hint : ∀ p, algebraMap X.K R.Ω (Q.scale_transfer_props a⁻¹ z.2 p) ∈ O) {l : Fin Q.q}
    (hδ : O.valuation (algebraMap X.K R.Ω (aeval (Q.scale_transfer_props a⁻¹ z.2) (Q.δ z.1 l))) = 1) :
    Q.Good (Q.cone2 R x) O := by
  set ρ := algebraMap X.K R.Ω with hρ
  have hu0 : R.u ≠ 0 := R.free.ne_zero
  have hμ : ρ a⁻¹ ≠ 0 := by simp [ha]
  obtain ⟨hScaleFst, -, h3⟩ := hScaling4 Q X.K R.Ω ρ x (ρ a⁻¹) hBoxEst4 hPoint4 hμ
  obtain ⟨-, hInvScale, -⟩ := h3 hSplit7
  have heq1 : Q.scale_transfer_props (ρ a⁻¹) (ρ ∘ z.2) = ρ ∘ Q.scale_transfer_props a⁻¹ z.2 := (map_weighted_scale Q ρ a⁻¹ z.2).symm
  have hConeMem : (z.1, ρ ∘ Q.scale_transfer_props a⁻¹ z.2) ∈ Q.forms2 (Q.scale_transfer_props (ρ a⁻¹) (ρ ∘ x)) := by
    rw [hInvScale, ← heq1]
    exact ⟨z, hz, rfl⟩
  have hValWOne : O.valuation (Q.W : R.Ω) = 1 := by
    have hWNeZero : (Q.W : R.Ω) ≠ 0 := by exact_mod_cast hBoxEst4.weights.1.ne'
    apply valuation_eq_one_of_mem_of_inv_mem5 O _ _ hWNeZero
    · exact_mod_cast hQ (Q.W : ℚ)
    · simpa using hQ ((Q.W : ℚ)⁻¹)
  obtain ⟨-, hunit⟩ := hBoxEst4.unit R.Ω _ O hScaleFst hValWOne _ hConeMem (fun p => hint p)
    ⟨l, by simpa [aeval_comp_eq_map_aeval4] using hδ⟩
  obtain ⟨l', hl'⟩ := hunit _ hw
  obtain ⟨-, -, hScaleLast⟩ := hScaling4 Q X.K R.Ω ρ x R.u hBoxEst4 hPoint4 hu0
  obtain ⟨-, hMulScale, -⟩ := hScaleLast hSplit7
  have hScaleMul : Q.scale_transfer_props (R.u * ρ a) (ρ ∘ Q.scale_transfer_props a⁻¹ z.2) = Q.scale_transfer_props R.u (ρ ∘ z.2) := by
    rw [← heq1, scale_scale, mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]
  refine ⟨(z.1, Q.scale_transfer_props R.u (ρ ∘ z.2)), ?_, ?_, l', ?_⟩
  · show _ ∈ Q.forms2 (Q.scale_transfer_props R.u (ρ ∘ x))
    rw [hMulScale]
    exact ⟨z, hz, rfl⟩
  · intro p
    show Q.scale_transfer_props R.u (ρ ∘ z.2) p ∈ O
    rw [← hScaleMul, ← ValuationSubring.valuation_le_one_iff]
    simp only [System.scale_transfer_props]
    rw [map_mul, map_zpow₀, hw, one_zpow, one_mul, ValuationSubring.valuation_le_one_iff]
    exact hint p
  · show O.valuation (aeval (Q.scale_transfer_props R.u (ρ ∘ z.2)) (Q.δ z.1 l')) = 1
    rw [← hScaleMul]
    exact hl'

theorem cone_gen_le_rescaled_closure {Q : System} {n : ℕ} {X : DifferentialField n} (R : EulerExtension X) (x : Fin Q.N → X.K) {a : X.K}
    (ha : a ≠ 0) (S : Set X.K) (hS : ∀ p, Q.scale_transfer_props a⁻¹ x p ∈ S) : ∀ y ∈ gen (Q.cone2 R x),
      y ∈ Subfield.closure (insert (R.u * algebraMap X.K R.Ω a) (algebraMap X.K R.Ω '' S)) := by
  intro y hy
  rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hy
  refine (Subfield.closure_le.2 ?_) hy
  have ha' : algebraMap X.K R.Ω a ≠ 0 := by simpa using ha
  rintro _ (⟨q, rfl⟩ | ⟨p, rfl⟩)
  · rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  · set T := insert (R.u * algebraMap X.K R.Ω a) (algebraMap X.K R.Ω '' S) with hT
    have hmem := Subfield.mul_mem (Subfield.closure T)
      (Subfield.zpow_mem (Subfield.closure T)
        (Subfield.subset_closure (Set.mem_insert _ _)) (Q.wt p))
      (Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (hS p))))
    rw [SetLike.mem_coe]
    convert hmem using 1
    simp only [System.cone2, System.scale_transfer_props, Function.comp_apply, map_mul, map_zpow₀, map_inv₀,
      mul_zpow, inv_zpow]
    field_simp

end normalized_bound_from_cone_descent

theorem normalized_bound_from_cone_descent : NormalizedBoundFromConeDescent := by
  intro hEval hBoundExists hValuationLe hGroundFamily hOver selection_of_step_error hScaling4 hIdem Q n c j X x hBoxEst4 hRatCase hAuxPolynomial
  obtain ⟨R⟩ := hBoundExists n X
  have hAuxPoly := hAuxPolynomial
  obtain ⟨hPoint4, hSplit7, -, ⟨p₀, hpZeroSpec, hp0Aux⟩, -⟩ := hAuxPoly
  set ρ := algebraMap X.K R.Ω with hρ
  set J := j * Q.valuationExponent c with hIndexJ
  set M := j * Q.valuationExponent c + (n + 5) * Q.E + 1 with hM
  have hu0 : R.u ≠ 0 := R.free.ne_zero
  obtain ⟨hWNeZero, hWeightsSnd, hdisc⟩ := hBoxEst4.weights
  obtain ⟨f, hfProp, hfZMultiples, hfLocal⟩ := hIdem Q n c j (n + 5) X R x hBoxEst4 hRatCase hAuxPolynomial
  obtain ⟨scaledPoint, hScaledMem, hScaledVal⟩ := hScaling4 Q X.K R.Ω ρ x R.u hBoxEst4 hPoint4 hu0
  obtain ⟨-, -, hScaleCone⟩ := hScaledVal hSplit7
  have hcone : Q.cone2 R x = Q.scale_transfer_props R.u (ρ ∘ x) := rfl
  have hPowBaseOne : Q.pow x p₀ = 1 := by simp [System.pow, hpZeroSpec, hp0Aux]
  set g := R.u ^ (J + (n + 5) * Q.W) * f with hg
  have hValCrit : ∀ O : ValuationSubring R.Ω, (∀ a, ρ a ∈ O) →
      (R.u ∈ O → g ∈ O) ∧ (R.u ∉ O → g / R.u ^ ((n + 3) * Q.W) ∈ O) := by
    intro O hO
    have hQ : ∀ q : ℚ, (q : R.Ω) ∈ O := fun q => by simpa using hO q
    obtain ⟨ξ, -, hNotUnit6, hξ⟩ := hfLocal O hQ
    obtain ⟨l, hl⟩ := hPoint4.2
    have hbase := (hBoxEst4.point X.K x hPoint4).1
    have hδ1 : O.valuation (ρ (aeval x (Q.δ Q.base l))) = 1 :=
      normalized_bound_from_cone_descent.valuation_eq_one_of_mem_of_inv_mem5 O (hO _) (by rw [← map_inv₀]; exact hO _) ((map_ne_zero ρ).2 hl)
    have hMemO20 : placeVolumeSum R.D ξ ∈ O := by
      refine hOver n X R O ξ hO (fun hu1 => hNotUnit6 ?_)
      refine normalized_bound_from_cone_descent.cone_condition_of_rescaled_chart hScaling4 hBoxEst4 R hPoint4 hSplit7 O hQ one_ne_zero (by simp [hu1]) hbase
        (fun p => hO _) (l := l) ?_
      rw [inv_one, normalized_bound_from_cone_descent.scale_one]
      exact hδ1
    have hBelowOne : Q.ImportedBelow x (O.comap ρ) 1 := by
      refine hBoxEst4.below X.K x _ hPoint4 (fun q => ValuationSubring.mem_comap.2 (hO _))
        ⟨(Q.base, x), hbase, fun p => ValuationSubring.mem_comap.2 (hO _), l, ?_⟩
      exact normalized_bound_from_cone_descent.valuation_eq_one_of_mem_of_inv_mem5 _ (ValuationSubring.mem_comap.2 (hO _))
        (ValuationSubring.mem_comap.2 (hO _)) hl
    have hConeBelow : Q.ImportedBelow (Q.cone2 R x) O R.u := by
      have h := hScaleCone O 1 hBelowOne
      rw [map_one, mul_one] at h
      exact h
    have hΛ : O.valuation (placeVolumeSum R.D ξ) ≤ 1 := (O.valuation_le_one_iff _).2 hMemO20
    have hpc : ∀ q, O.valuation (Q.pow (Q.cone2 R x) q) ≤ O.valuation R.u ^ Q.W := by
      intro q
      rw [hcone, hScaledMem, map_mul, map_pow]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hO _))
    have hg1 : ∀ B, 1 ≤ B → (∀ q, O.valuation (Q.pow (Q.cone2 R x) q) ≤ B) →
        O.valuation g ≤ B ^ (n + 3) := by
      intro B hB1 hValBound24
      have h := hξ R.u hConeBelow B hB1 hValBound24 p₀
      have hGEq : R.u ^ J * (Q.pow (Q.cone2 R x) p₀ ^ (n + 5) * f) = g := by
        rw [hcone, hScaledMem, hPowBaseOne, map_one, mul_one, hg]
        ring
      rw [hGEq] at h
      exact le_trans h (mul_le_of_le_one_right' (pow_le_one' hΛ _))
    constructor
    · intro hu
      have hu1 : O.valuation R.u ≤ 1 := (O.valuation_le_one_iff _).2 hu
      have h := hg1 1 le_rfl (fun q => le_trans (hpc q) (pow_le_one' hu1 _))
      rw [one_pow] at h
      exact (O.valuation_le_one_iff _).1 h
    · intro hu
      have hu1 : 1 ≤ O.valuation R.u :=
        le_of_lt (lt_of_not_ge (fun h => hu ((O.valuation_le_one_iff _).1 h)))
      have h := hg1 (O.valuation R.u ^ Q.W) (one_le_pow_of_one_le' hu1 _) hpc
      rw [← pow_mul, ← map_pow, mul_comm Q.W (n + 3)] at h
      obtain ⟨t, ht⟩ := (ValuationSubring.valuation_le_iff O _ _).1 h
      rw [← ht, mul_div_cancel_right₀ _ (pow_ne_zero _ hu0)]
      exact t.2
  obtain ⟨P, hPdeg, hPSpec⟩ := (selection_of_step_error X.K R.Ω R.u R.free).2 R.top g ((n + 3) * Q.W) hValCrit
  have hg0 : g ≠ 0 := mul_ne_zero (pow_ne_zero _ hu0) hfZMultiples
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hPSpec
    exact hg0 hPSpec.symm
  set i' := P.natDegree with hi'
  set cc := P.leadingCoeff with hcc
  have hccNeZero : cc ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP0
  have hiPrimeLe : i' ≤ (n + 3) * Q.W := hPdeg
  set i := (n + 3) * Q.W - i' with hi
  have hii : i + i' = (n + 3) * Q.W := Nat.sub_add_cancel hiPrimeLe
  have hTranscendental : ∀ a : X.K, a ≠ 0 → Transcendental X.K (R.u * ρ a) := by
    intro a ha
    have h := R.free.aeval (Polynomial.C a * Polynomial.X)
      (by rw [Polynomial.natDegree_C_mul_X a ha]; norm_num)
      (by rw [Polynomial.leadingCoeff_C_mul_X]; exact mem_nonZeroDivisors_of_ne_zero ha)
    have he : Polynomial.aeval R.u (Polynomial.C a * Polynomial.X) = R.u * ρ a := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm]
    rwa [he] at h
  have hres : ∀ a : X.K, a ≠ 0 →
      Polynomial.aeval (R.u * ρ a) (P.comp (Polynomial.C a⁻¹ * Polynomial.X)) = g := by
    intro a ha
    have ha' : ρ a ≠ 0 := (map_ne_zero ρ).2 ha
    rw [Polynomial.aeval_comp]
    have h : Polynomial.aeval (R.u * ρ a) (Polynomial.C a⁻¹ * Polynomial.X) = R.u := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show ρ a⁻¹ * (R.u * ρ a) = R.u
      rw [map_inv₀]
      field_simp
    rw [h, hPSpec]
  have core : ∀ (a : X.K) (O' : ValuationSubring R.Ω), a ≠ 0 → (∀ q : ℚ, (q : R.Ω) ∈ O') →
      IsGaussUnit X.K O' (R.u * ρ a) → Q.ImportedBelow (Q.cone2 R x) O' (R.u * ρ a) → ∀ p p',
      ∃ ξ : Fin (n + 1) → R.Ω, (∀ i, ξ i ∈ gen (Q.cone2 R x)) ∧
        (Q.Good (Q.cone2 R x) O' → ∀ i, O'.valuation (ξ i) = 1) ∧
        O'.valuation (ρ (Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W)) ≤
          O'.valuation (placeVolumeSum R.D ξ) ^ (M * Q.W) := by
    intro a O' ha hQ' hG hB p p'
    obtain ⟨ξ, hUnit26, hNotUnit6, hξ⟩ := hfLocal O' hQ'
    refine ⟨ξ, hUnit26, hNotUnit6, ?_⟩
    have : Nonempty (Fin Q.N) := ⟨p₀⟩
    obtain ⟨maxIdx, hps⟩ := Finite.exists_max (fun p => O'.valuation (ρ (Q.pow x p)))
    set Y := O'.valuation (ρ (Q.pow x maxIdx)) with hY
    have hYGeOne : 1 ≤ Y := by
      have h := hps p₀
      rw [hPowBaseOne, map_one, map_one] at h
      exact h
    have hw1 : O'.valuation (R.u * ρ a) = 1 := hG.1
    set B := O'.valuation (Q.pow (Q.cone2 R x) maxIdx) with hBAux
    have hValMulB : O'.valuation (ρ (a ^ Q.W)) * B = Y := by
      rw [hBAux, hcone, hScaledMem, ← map_mul]
      have he : ρ (a ^ Q.W) * (R.u ^ Q.W * ρ (Q.pow x maxIdx)) =
          (R.u * ρ a) ^ Q.W * ρ (Q.pow x maxIdx) := by
        rw [map_pow]
        ring
      rw [he, map_mul, map_pow, hw1, one_pow, one_mul]
    have hValBound24 : ∀ q, O'.valuation (Q.pow (Q.cone2 R x) q) ≤ B := by
      intro q
      rw [hBAux, hcone, hScaledMem, hScaledMem, map_mul, map_mul]
      exact mul_le_mul_right (hps q) _
    have hB1 : 1 ≤ B := by
      obtain ⟨q, hqMem, hq⟩ := hB _ (hBoxEst4.point R.Ω _ scaledPoint).1
      rw [map_zpow₀, hw1, one_zpow] at hq
      refine le_trans ?_ (hValBound24 q)
      have hDiscQ := hdisc q hqMem
      simp only [System.pow, hDiscQ, ↓reduceIte, map_pow]
      exact one_le_pow_of_one_le' hq _
    have h1 := hξ _ hB B hB1 hValBound24 maxIdx
    set Λ := O'.valuation (placeVolumeSum R.D ξ) with hΛ
    have hGComp := hG.2 (P.comp (Polynomial.C a⁻¹ * Polynomial.X)) i'
    rw [hres a ha, Polynomial.comp_C_mul_X_coeff] at hGComp
    have hScaledEq : (R.u * ρ a) ^ J * (Q.pow (Q.cone2 R x) maxIdx ^ (n + 5) * f) =
        ρ (a ^ J * Q.pow x maxIdx ^ (n + 5)) * g := by
      rw [hcone, hScaledMem, hg, map_mul, map_pow, map_pow]
      ring
    rw [hScaledEq, map_mul] at h1
    have h2 : O'.valuation (ρ (a ^ J * Q.pow x maxIdx ^ (n + 5))) *
        O'.valuation (ρ (P.coeff i' * a⁻¹ ^ i')) ≤ B ^ (n + 3) * Λ ^ M :=
      le_trans (mul_le_mul_right hGComp _) h1
    have h3 := mul_le_mul_right h2 (O'.valuation (ρ (a ^ Q.W)) ^ (n + 3))
    set T := O'.valuation (ρ (a ^ (J + i) * cc)) with hT
    have hPowEq : (a ^ Q.W) ^ (n + 3) * a⁻¹ ^ i' = a ^ i := by
      rw [← pow_mul, show Q.W * (n + 3) = i + i' by rw [hii]; ring, pow_add, mul_assoc, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]
    have hProdEq : (a ^ Q.W) ^ (n + 3) * ((a ^ J * Q.pow x maxIdx ^ (n + 5)) * (P.coeff i' * a⁻¹ ^ i')) =
        Q.pow x maxIdx ^ (n + 3) * (Q.pow x maxIdx ^ 2 * (a ^ (J + i) * cc)) := by
      calc _ = Q.pow x maxIdx ^ (n + 5) * a ^ J * P.coeff i' * ((a ^ Q.W) ^ (n + 3) * a⁻¹ ^ i') := by
            ring
        _ = _ := by
            rw [hPowEq, hcc, Polynomial.leadingCoeff]
            ring
    have hL : O'.valuation (ρ (a ^ Q.W)) ^ (n + 3) *
        (O'.valuation (ρ (a ^ J * Q.pow x maxIdx ^ (n + 5))) *
        O'.valuation (ρ (P.coeff i' * a⁻¹ ^ i'))) = Y ^ (n + 3) * (Y ^ 2 * T) := by
      have h := congrArg (fun t => O'.valuation (ρ t)) hProdEq
      simp only [map_mul, map_pow] at h
      simp only [hY, hT, map_mul, map_pow]
      exact h
    have hR : O'.valuation (ρ (a ^ Q.W)) ^ (n + 3) * (B ^ (n + 3) * Λ ^ M) =
        Y ^ (n + 3) * Λ ^ M := by
      rw [← mul_assoc, ← mul_pow, hValMulB]
    rw [hL, hR] at h3
    have hYPowPos : 0 < Y ^ (n + 3) := pow_pos (lt_of_lt_of_le zero_lt_one hYGeOne) _
    have h4 : Y ^ 2 * T ≤ Λ ^ M := (mul_le_mul_iff_of_pos_left hYPowPos).1 h3
    have hTLe2 : T ≤ Λ ^ M := le_trans (le_mul_of_one_le_left' (one_le_pow_of_one_le' hYGeOne 2)) h4
    have hPowProductEq : Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W =
        Q.pow x p * Q.pow x p' * (a ^ (J + i) * cc) * (a ^ (J + i) * cc) ^ (Q.W - 1) := by
      rw [mul_assoc _ (a ^ (J + i) * cc), mul_pow_sub_one hWNeZero.ne', mul_pow, ← pow_mul, mul_assoc]
    rw [hPowProductEq, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, map_mul, map_pow, ← hT]
    calc _ ≤ (Y * Y * T) * (Λ ^ M) ^ (Q.W - 1) :=
          mul_le_mul' (mul_le_mul_left (mul_le_mul' (hps p) (hps p')) _) (pow_le_pow_left' hTLe2 _)
      _ ≤ Λ ^ M * (Λ ^ M) ^ (Q.W - 1) := by
          refine mul_le_mul_left ?_ _
          exact (by rw [sq] : Y * Y * T = Y ^ 2 * T).trans_le h4
      _ = Λ ^ (M * Q.W) := by rw [mul_pow_sub_one hWNeZero.ne', ← pow_mul]
  refine ⟨i, cc ^ Q.W, Nat.sub_le _ _, pow_ne_zero _ hccNeZero, ?_, ?_⟩
  · intro a ha
    set K0 := gen (Q.scale_transfer_props a⁻¹ x) with hK0
    have hmem : ∀ p, Q.scale_transfer_props a⁻¹ x p ∈ (K0.toSubfield : Set X.K) :=
      fun p => IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
    have hd : ((Q.wt p₀).toNat : ℤ) = Q.wt p₀ := Int.toNat_of_nonneg hpZeroSpec.le
    set d := (Q.wt p₀).toNat with hDegreeLe
    have hdDvdW : d ∣ Q.W := by
      have h := hWeightsSnd p₀ hpZeroSpec.ne'
      rw [← hd] at h
      exact Int.natCast_dvd_natCast.1 h
    have hWDvdJ : Q.W ∣ J := dvd_mul_of_dvd_right (by unfold System.valuationExponent; exact dvd_mul_right _ _) j
    have hGenMem := normalized_bound_from_cone_descent.cone_gen_le_rescaled_closure R x ha _ hmem
    have hud : R.u ^ d ∈ gen (Q.cone2 R x) := by
      have h : Q.cone2 R x p₀ = R.u ^ d := by
        rw [hcone]
        simp only [System.scale_transfer_props, Function.comp_apply, hp0Aux, map_one, mul_one]
        rw [← hd, zpow_natCast]
      rw [← h]
      exact IntermediateField.subset_adjoin _ _ ⟨p₀, rfl⟩
    have hUPowMem : R.u ^ (J + (n + 5) * Q.W) ∈ gen (Q.cone2 R x) := by
      obtain ⟨m, hm⟩ : d ∣ J + (n + 5) * Q.W :=
        dvd_add (hdDvdW.trans hWDvdJ) (dvd_mul_of_dvd_right hdDvdW _)
      rw [hm, pow_mul]
      exact pow_mem hud _
    have hg' : g ∈ Subfield.closure (insert (R.u * ρ a) (ρ '' (K0.toSubfield : Set X.K))) :=
      Subfield.mul_mem _ (hGenMem _ hUPowMem) (hGenMem _ hfProp)
    have hK0Prop := (selection_of_step_error X.K R.Ω _ (hTranscendental a ha)).1 K0.toSubfield _
      (by rw [hres a ha]; exact hg') i'
    rw [Polynomial.comp_C_mul_X_coeff, IntermediateField.mem_toSubfield] at hK0Prop
    have haPowD : a ^ d ∈ K0 := by
      have h : (a ^ d)⁻¹ ∈ K0 := by
        have h := hmem p₀
        simp only [System.scale_transfer_props, hp0Aux, mul_one, ← hd, zpow_natCast, inv_pow] at h
        exact h
      have h2 := K0.inv_mem h
      rwa [inv_inv] at h2
    have haPowW : a ^ Q.W ∈ K0 := by
      obtain ⟨m, hm⟩ := hdDvdW
      rw [hm, pow_mul]
      exact pow_mem haPowD _
    have he : cc ^ Q.W = (P.coeff i' * a⁻¹ ^ i') ^ Q.W * (a ^ Q.W) ^ i' := by
      rw [hcc, Polynomial.leadingCoeff, mul_pow, mul_assoc, ← pow_mul, ← pow_mul, inv_pow,
        mul_comm i' Q.W, inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
    rw [he]
    exact mul_mem (pow_mem hK0Prop _) (pow_mem haPowW _)
  intro p p'
  refine ⟨?_, ?_⟩
  · intro O a ha hValuationRing4 hOSub
    obtain ⟨O', hc, hG⟩ := hValuationLe X.K R.Ω (R.u * ρ a) O (hTranscendental a ha)
    have hQ' : ∀ q : ℚ, (q : R.Ω) ∈ O' := by
      intro q
      have h : (q : X.K) ∈ O'.comap ρ := by
        rw [hc]
        simpa using hValuationRing4.1 q
      simpa using ValuationSubring.mem_comap.1 h
    have hB : Q.ImportedBelow (Q.cone2 R x) O' (R.u * ρ a) := hScaleCone O' a (by rw [hc]; exact hOSub)
    obtain ⟨ξ, hUnit26, -, hξ⟩ := core a O' ha hQ' hG hB p p'
    obtain ⟨u, u'', -, hF⟩ := hGroundFamily n X X (RingHom.id _) R a O' (by simp) ha hG
      (by rw [RingHom.comp_id, hc]; exact hValuationRing4)
    have hMemO20 := (hF ξ (fun k => by
      have h := normalized_bound_from_cone_descent.cone_gen_le_rescaled_closure R x ha Set.univ (fun _ => trivial) _ (hUnit26 k)
      simpa [Set.image_univ] using h)).1
    refine ⟨u, ?_⟩
    have h : O'.valuation (ρ (Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W)) ≤
        O'.valuation (ρ (placeVolumeSum X.D u)) ^ (M * Q.W) :=
      le_trans hξ (pow_le_pow_left' (by simpa using hMemO20) _)
    show O.valuation _ ≤ O.valuation _ ^ _
    rw [← hc, ← map_pow, normalized_bound_from_cone_descent.comap_valuation_le_iff4]
    simpa [map_pow] using h
  · intro Y ι a z l x' z' b hGAux hb O hValuationRing4 hORel
    obtain ⟨hYProp, ha, hz, hx', hz', hExtraSpec⟩ := hGAux
    obtain ⟨targetSet, hTargetSpec⟩ := ((hEval n X).1 Y ι hYProp).2.2.2 O
    obtain ⟨O', hc, hG⟩ := hValuationLe X.K R.Ω (R.u * ρ a) targetSet (hTranscendental a ha)
    have hcomp : O'.comap (ρ.comp ι) = O := by rw [← ValuationSubring.comap_comap, hc, hTargetSpec]
    have hMapsInto : ∀ y : Y.K, y ∈ O → ρ (ι y) ∈ O' := by
      intro y hy
      rw [← hcomp] at hy
      exact ValuationSubring.mem_comap.1 hy
    have hQ' : ∀ q : ℚ, (q : R.Ω) ∈ O' := fun q => by simpa using hMapsInto _ (hORel.1 q)
    have hZMem : ∀ p, z' p ∈ O := fun p => by simpa using hORel.2 p.succ
    have hInvDeltaMem : (aeval z' (Q.δ z.1 l))⁻¹ ∈ O := by simpa using hORel.2 0
    have hEvalDeltaMem : aeval z' (Q.δ z.1 l) ∈ O := normalized_bound_from_cone_descent.aeval_int_mem_valuation_subring6 O (Q.δ z.1 l) hZMem
    have hScaleInvEq : Q.scale_transfer_props a⁻¹ z.2 = ι ∘ z' := hz'.symm
    have hPropAtTarget : Q.Good (Q.cone2 R x) O' := by
      refine normalized_bound_from_cone_descent.cone_condition_of_rescaled_chart hScaling4 hBoxEst4 R hPoint4 hSplit7 O' hQ' ha hG.1 hz (l := l) ?_ ?_
      · intro q
        rw [hScaleInvEq]
        exact hMapsInto _ (hZMem q)
      · rw [hScaleInvEq, normalized_bound_from_cone_descent.aeval_comp_eq_map_aeval4]
        refine normalized_bound_from_cone_descent.valuation_eq_one_of_mem_of_inv_mem5 O' (hMapsInto _ hEvalDeltaMem) ?_ ?_
        · rw [← map_inv₀, ← map_inv₀]
          exact hMapsInto _ hInvDeltaMem
        · exact (map_ne_zero _).2 ((map_ne_zero _).2 hExtraSpec)
    have hB1 := hBoxEst4.below R.Ω _ O' scaledPoint hQ' hPropAtTarget
    have hB : Q.ImportedBelow (Q.cone2 R x) O' (R.u * ρ a) := by
      intro w hw
      obtain ⟨q, hq, h⟩ := hB1 w hw
      refine ⟨q, hq, ?_⟩
      rw [map_zpow₀, hG.1]
      rw [map_zpow₀, map_one] at h
      exact h
    obtain ⟨ξ, hUnit26, hNotUnit6, hξ⟩ := core a O' ha hQ' hG hB p p'
    obtain ⟨u, u', hu', hF⟩ := hGroundFamily n X Y ι R a O' hYProp ha hG (by rw [hcomp]; exact hValuationRing4)
    have hMemO20 := (hF ξ (fun k => by
      have h := normalized_bound_from_cone_descent.cone_gen_le_rescaled_closure R x ha (Set.range ι)
        (fun q => ⟨x' q, congrFun hx' q⟩) _ (hUnit26 k)
      rwa [← Set.range_comp] at h)).2 (hNotUnit6 hPropAtTarget)
    refine ⟨u', fun k => ?_, ?_⟩
    · have h := hu' k
      rw [← hcomp]
      apply le_antisymm
      · rw [← (ValuationSubring.valuation _).map_one, normalized_bound_from_cone_descent.comap_valuation_le_iff4]
        simpa using h.le
      · rw [← (ValuationSubring.valuation _).map_one, normalized_bound_from_cone_descent.comap_valuation_le_iff4]
        simpa using h.ge
    · have h : O'.valuation (ρ (ι b)) ≤ O'.valuation (ρ (ι (placeVolumeSum Y.D u'))) ^ (M * Q.W) := by
        rw [hb]
        exact le_trans hξ (pow_le_pow_left' hMemO20 _)
      show O.valuation _ ≤ O.valuation _ ^ _
      rw [← hcomp, ← map_pow, normalized_bound_from_cone_descent.comap_valuation_le_iff4]
      simpa [map_pow] using h

end ArithmeticCore.MilnorWood2.Cone
