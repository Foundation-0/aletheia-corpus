/- Reading edition
Uses infinitesimal differences to prove that differential evaluations respect subtraction,
detect vanishing coordinate derivatives, and agree across normalized projective charts.
-/

module
public import P.Consequences.D.DualNumberEvaluationAndPointEquivalence
public import P.Consequences.D.DualNumberMapsAndChartSubtraction

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial TrivSqZeroExt InfinitesimalFormExistence

namespace CotangentRealizationReduction
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : ProjectiveGroupFunctor ρ)
  {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {e : Fin (r + 1) → k}
  {c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}

theorem chart_rep_derivation_difference (hContained : T.DescribesInfinitesimalDifference o e c) {P : T.CoordinateFamily L} {b : Fin (r + 1)} {x : Fin (r + 1) → L}
    (hP : T.FieldInequalityAt P b x) (D : Derivation k L L) :
    T.FieldInequalityAt (T.map (derivationDualHom D) P - T.map (inlAlgHom k L L) P) o
      fun a => inl (algebraMap k L (e a)) + inr (∑ l, aeval x (c a b l) * D (x l)) :=
  hContained L b x (fun l => D (x l)) _ _ (T.mapsTo3 _ hP) (T.mapsTo3 _ hP)

theorem differential_value_sub (h0 : T.FieldInequalityAt (0 : T.CoordinateFamily k) o e) (ht : T.AdditiveAtIdentity o e) (hContained : T.DescribesInfinitesimalDifference o e c)
    {P Q : T.CoordinateFamily L} {b₁ b₂ b₃ : Fin (r + 1)} {x y z : Fin (r + 1) → L} (hx : T.FieldInequalityAt P b₁ x) (hy : T.FieldInequalityAt Q b₂ y)
    (hz : T.FieldInequalityAt (P - Q) b₃ z) (a : Fin (r + 1)) (D : Derivation k L L) :
    ∑ l, aeval z (c a b₃ l) * D (z l) =
      ∑ l, aeval x (c a b₁ l) * D (x l) - ∑ l, aeval y (c a b₂ l) * D (y l) := by
  have h1 := identity_chart_sub_of_additive T h0 ht (chart_rep_derivation_difference T hContained hx D) (chart_rep_derivation_difference T hContained hy D)
  have h2 := chart_rep_derivation_difference T hContained hz D
  have h3 : T.map (derivationDualHom D) (P - Q) - T.map (inlAlgHom k L L) (P - Q) =
      T.map (derivationDualHom D) P - T.map (inlAlgHom k L L) P - (T.map (derivationDualHom D) Q - T.map (inlAlgHom k L L) Q) := by
    rw [map_sub, map_sub]
    abel
  rw [h3] at h2
  simpa using congrArg TrivSqZeroExt.snd (congrFun (chart_coords_unique T h2 h1) a)

theorem deriv_eq_zero_of_values_eq_zero (h0 : T.FieldInequalityAt (0 : T.CoordinateFamily k) o e) (hContained : T.DescribesInfinitesimalDifference o e c) {P : T.CoordinateFamily L}
    {b : Fin (r + 1)} {x : Fin (r + 1) → L} (hP : T.FieldInequalityAt P b x) (D : Derivation k L L)
    (hD : ∀ a, ∑ l, aeval x (c a b l) * D (x l) = 0) (l : Fin (r + 1)) : D (x l) = 0 := by
  have h1 := chart_rep_derivation_difference T hContained hP D
  have h2 : T.map (derivationDualHom D) P - T.map (inlAlgHom k L L) P = 0 :=
    eq_of_chart_coords_eq T h1 (zero_chart_base_change T h0 (DualNumber L)) (by funext a; simp [hD, algebraMap_eq_inl'])
  rw [sub_eq_zero] at h2
  have h4 := T.mapsTo3 (inlAlgHom k L L) hP
  rw [← h2] at h4
  have h3 := chart_coords_unique T (T.mapsTo3 (derivationDualHom D) hP) h4
  simpa [derivation_dual_hom_apply] using congrArg TrivSqZeroExt.snd (congrFun h3 l)

theorem normalized_sum_eq_on_overlap (hρ : Homogeneous2 ρ) (hT : ∀ j, T.IsChartIndex j) (hContained : T.DescribesInfinitesimalDifference o e c)
    {x y : Fin (r + 1) → L} (hxy : ArithmeticCore.Specialization16.IsTangentData ρ x y) {b b' : Fin (r + 1)} (hb : x b ≠ 0)
    (hb' : x b' ≠ 0) (a : Fin (r + 1)) :
    ∑ l, aeval ((x b)⁻¹ • x) (c a b l) * ((y l * x b - x l * y b) / x b ^ 2) =
      ∑ l, aeval ((x b')⁻¹ • x) (c a b' l) * ((y l * x b' - x l * y b') / x b' ^ 2) := by
  obtain ⟨-, hxySpec⟩ := hxy
  let Z : Fin (r + 1) → DualNumber L := fun l => inl (x l) + inr (y l)
  have hZVanish : ∀ i, aeval Z (ρ i) = 0 := fun i => by
    rw [aeval_dual_number_eq_sum, (hxySpec i).1, (hxySpec i).2]
    simp
  let s : Fin (r + 1) → DualNumber L := fun j => inl (x j)⁻¹ + inr (-y j / x j ^ 2)
  have hs : ∀ j, x j ≠ 0 → s j * Z j = 1 := fun j hj => by
    ext
    · simp [s, Z, hj]
    · simp only [s, Z, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, smul_eq_mul, op_smul_eq_mul,
        snd_one]
      field_simp
      ring
  have hSmulZ : ∀ j, x j ≠ 0 →
      s j • Z = fun l => inl (((x j)⁻¹ • x) l) + inr ((y l * x j - x l * y j) / x j ^ 2) := fun j hj => by
    funext l
    ext
    · simp [s, Z]
    · simp only [s, Z, Pi.smul_apply, smul_eq_mul, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
        op_smul_eq_mul, snd_inl, snd_inr]
      field_simp
      ring
  have hSmulZVanish : ∀ j i, aeval (s j • Z) (ρ i) = 0 := fun j i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [aeval_smul_of_homogeneous hd, hZVanish, mul_zero]
  obtain ⟨P, hP⟩ := T.exists_point_of_chart_solution (x := s b • Z) (hT b) (by simpa using hs b hb) (hSmulZVanish b)
  have hw : (s b' * Z b) * (s b • Z) b' = 1 := by
    calc (s b' * Z b) * (s b • Z) b' = (s b * Z b) * (s b' * Z b') := by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = 1 := by rw [hs b hb, hs b' hb', one_mul]
  have hP' : T.FieldInequalityAt P b' (s b' • Z) := by
    have h := T.smul (hT b') hP hw
    have hSmulZScale : (s b' * Z b) • s b • Z = s b' • Z := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (s b' * Z l) * hs b hb
    rwa [hSmulZScale] at h
  have hu : ∀ i, aeval ((x b)⁻¹ • x) (ρ i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [aeval_smul_of_homogeneous hd, (hxySpec i).1, mul_zero]
  obtain ⟨Q, hQ⟩ := T.exists_point_of_chart_solution (x := (x b)⁻¹ • x) (hT b) (by simp [hb]) hu
  have hQx : T.Has2 Q x := by simpa [smul_smul, hb] using has_const_smul T (has_of_chart_coordinates T hQ) hb
  have hQ' := PolynomialSubtractionLawExistence.chart_rep_of_normalize T hQx (hT b') hb'
  have e1 := hContained L b ((x b)⁻¹ • x) (fun l => (y l * x b - x l * y b) / x b ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← hSmulZ b hb]; exact hP) (T.mapsTo3 _ hQ)
  have e2 := hContained L b' ((x b')⁻¹ • x) (fun l => (y l * x b' - x l * y b') / x b' ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← hSmulZ b' hb']; exact hP') (T.mapsTo3 _ hQ')
  simpa using congrArg TrivSqZeroExt.snd (congrFun (chart_coords_unique T e1 e2) a)

theorem normalized_sum_eq_logValue {M : ℕ} {coeffs23 : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hc : ∀ l, (coeffs23 l).IsHomogeneous M) (hRelation47 : ∑ l, coeffs23 l * X l = 0) {x y : Fin (r + 1) → L} {b : Fin (r + 1)}
    (hb : x b ≠ 0) :
    ∑ l, aeval ((x b)⁻¹ • x) (coeffs23 l) * ((y l * x b - x l * y b) / x b ^ 2) = logValue2 M coeffs23 ∅ b x y := by
  have h1 : ∑ l, aeval x (coeffs23 l) * x l = 0 := by simpa using congrArg (aeval x) hRelation47
  have h2 : ∀ l, aeval ((x b)⁻¹ • x) (coeffs23 l) * ((y l * x b - x l * y b) / x b ^ 2) =
      aeval x (coeffs23 l) * y l / x b ^ (M + 1) - y b / x b ^ (M + 2) * (aeval x (coeffs23 l) * x l) := fun l => by
    rw [aeval_smul_of_homogeneous (hc l), inv_pow]
    field_simp
    ring
  simp only [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_zero, sub_zero, ← Finset.sum_div, logValue2]
  simp

end CotangentRealizationReduction
end ArithmeticResults.LogCotangent2
