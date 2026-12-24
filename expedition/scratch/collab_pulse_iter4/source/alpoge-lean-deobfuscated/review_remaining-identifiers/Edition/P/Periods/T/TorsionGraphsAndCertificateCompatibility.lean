/- Reading edition
Combines homogeneous descriptions of a linear equivalence and its inverse with torsion and
Galois compatibility to relate two standard certificates.
-/

import P.Periods.P.ProjectiveCoordinatesAndTorsionIndices

namespace PeriodLatticeRealization

open Transcendence.K Matrix AbelianVarietyGalois MvPolynomial ThetaEmbeddedCover

variable {K : ComplexSubfield} {e : AlgNumbers →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
  {Y : ThetaEmbeddedCover g q m C (Invariant2 (e '' K))} {Y' : ThetaEmbeddedCover g q m' C' (Invariant2 (e '' K))} {c : ThetaCertificate g k m}
  {c' : ThetaCertificate g k m'}

private theorem exists_linear_solution_descent2 {R R' κ I : Type} [Field R] [Field R'] [Fintype κ] (φ : R →+* R') (P : I → Prop)
    (A : κ → I → R) (r : κ → R) {x : κ → R'} (hx : ∀ i, P i → ∑ j, x j * φ (A j i) = 0)
    (h : ∑ j, x j * φ (r j) ≠ 0) : ∃ y : κ → R, (∀ i, P i → ∑ j, y j * A j i = 0) ∧ ∑ j, y j * r j ≠ 0 := by
  by_contra! ne
  refine h ((diagonalEqualizer.K.Determinant4.linear_relations_map_iff φ P A _).2 (fun y hy => ?_) x hx)
  simpa only [map_sum, map_mul, map_zero] using congrArg φ (ne y hy)

private theorem sum_mul_indicator_fst_eq {R α β : Type} [Field R] [Fintype α] [DecidableEq α] [Fintype β] (x : α × β → R) (i : α)
    (f : β → R) : ∑ j, x j * (if j.1 = i then f j.2 else 0) = ∑ μ, x (i, μ) * f μ := by
  simp [Fintype.sum_prod_type_right]

private theorem certificate_denominator_ne_zero2 (k₀ : k ≠ 0) : certificateDenominator g k ≠ 0 := by
  unfold certificateDenominator relationDegree2
  positivity

private theorem exists_residue_decomposition {s : ℕ} (hs : s ≠ 0) (x : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (l : LayeredIndex (Fin g) s) (t : (Fin g → ℤ) × (Fin g → ℤ)), PiIExponential.up l = x + s • t := by
  have := NeZero.mk hs
  obtain ⟨r, hr⟩ := PiIExponential.reduce2 (m := s) x
  obtain ⟨t, ht⟩ := hr 0
  rw [show PiIExponential.up (0 : LayeredIndex (Fin g) s) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  exact ⟨r, -t, by rw [ht, smul_neg, add_neg_cancel_right]⟩

private theorem certificate_point_eq_scaled_shift (l : CertificatePoint g k) :
    certificatePoint l = ((16 * certificateDenominator g k : ℕ) : ℝ)⁻¹ • localShiftPoint (PiIExponential.up l) := by
  rw [certificatePoint, scaledShiftPoint, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem exists_double_certificate_index (k₀ : k ≠ 0) (l : CertificatePoint g k) : ∃ l' : CertificatePoint g k,
    (∃ t, PiIExponential.up l' = 2 • (PiIExponential.up l + (8 * k * certificateDenominator g k) • t)) ∧ ∀ {m C} [AddCommGroup C] {Γ}
      (Y : ThetaEmbeddedCover g q m C Γ), q ∣ k → Y.cover.map (certificatePoint l') = Y.cover.map (2 • certificatePoint l) := by
  obtain ⟨l', t, h⟩ := exists_residue_decomposition (s := 16 * k * certificateDenominator g k)
    (by have := certificate_denominator_ne_zero2 (g := g) k₀; positivity) (2 • PiIExponential.up l)
  refine ⟨l', ⟨t, ?_⟩, fun Y hq => ?_⟩
  · rw [h, smul_add, smul_smul, ← mul_assoc, ← mul_assoc, show 2 * 8 = 16 from rfl]
  · rw [cover_certificate_point_of_congr k₀ hq h, certificate_point_eq_scaled_shift, two_smul, two_smul, PiIExponential.latticePoint_add, smul_add]

variable {U : V (Fin g) ≃ₗ[ℝ] V (Fin g)}

private theorem ThetaEmbeddedCover.IsCompatibleLift2.congr {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.IsCompatibleLift2 Y' U) {a b : V (Fin g)}
    (e : Y.cover.map a = Y.cover.map b) : Y'.cover.map (U a) = Y'.cover.map (U b) := by
  rw [← sub_eq_zero, ← map_sub] at e ⊢
  rw [← map_sub]
  exact h.kernel _ e

private theorem ThetaEmbeddedCover.IsCompatibleLift2.torsion_map {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.IsCompatibleLift2 Y' U) {a : V (Fin g)} {r : ℕ}
    (e : r • Y.cover.map a = 0) : r • Y'.cover.map (U a) = 0 := by
  rw [← map_nsmul] at e ⊢
  rw [← map_nsmul]
  exact h.kernel _ e

variable (Y Y') in
private def certificatePairGraph (k : ℕ) (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Set (CertificatePoint g k × CertificatePoint g k) :=
  {p | (16 * certificateDenominator g k) • Y.cover.map (certificatePoint p.1) = 0 ∧
    Y'.cover.map (U (certificatePoint p.1)) = Y'.cover.map (certificatePoint p.2)}

private theorem swap_preimage_torsion_graph (h : Y.IsCompatibleLift2 Y' U) (h' : Y'.IsCompatibleLift2 Y U.symm) :
    Prod.swap ⁻¹' certificatePairGraph Y Y' k U = certificatePairGraph Y' Y k U.symm := Set.ext fun _ =>
  ⟨fun hp => ⟨hp.2 ▸ h.torsion_map hp.1, by simpa using (h'.congr hp.2).symm⟩,
    fun hp => ⟨hp.2 ▸ h'.torsion_map hp.1, by simpa using (h.congr hp.2).symm⟩⟩

private theorem torsion_graph_of_homogeneous_map (v : c.IsValidCertificate2 K n) (dvd : q ∣ k) (t : Y.RealizesCertificateValues e c) (t' : Y'.RealizesCertificateValues e c')
    {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.IsCompatibleLift2 Y' U) (equations3 : ∃ G, Y.ValuesConjugate Y' d (Y.correspondenceGraph Y' U) G) :
    c.RelationWitness c' q d (certificatePairGraph Y Y' k U) := by
  have k₀ := v.ne_zero
  have M₀ := certificate_denominator_ne_zero2 (g := g) k₀
  refine ⟨fun l ⟨x, hx⟩ => ?_, ?_⟩
  · have z : (16 * certificateDenominator g k) • Y.cover.map (certificatePoint l) = 0 := by
      rw [← map_nsmul, certificate_point_eq_scaled_shift, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity), hx,
        show localShiftPoint (q • x) = q • localShiftPoint x from map_nsmul (latticeHom g) q x]
      exact Y.cover.exponent x
    obtain ⟨l', hl'⟩ := exists_certificate_index_of_torsion k₀ dvd (h.torsion_map z)
    exact ⟨l', z, hl'.symm⟩
  obtain ⟨G, hG, ⟨i₀, h₀⟩, send⟩ := equations3
  choose w hw using fun i => exists_monomial_expansion3 (hG i)
  have := NeZero.mk (show 16 * k * certificateDenominator g k ≠ 0 by positivity)
  have origin : ∀ i, Y.coord10 0 i = e (c.origin i) := fun i => by
    rw [← (v.zero 0 rfl).1 i, ← t.coord10, certificate_point_eq_scaled_shift, show PiIExponential.up (0 : CertificatePoint g k) = 0 from rfl,
      PiIExponential.latticePoint_zero, smul_zero]
  obtain ⟨y, hy, y₀⟩ := exists_linear_solution_descent2 e (fun z : _ × Fin m' × Fin m' => z.1 ∈ certificatePairGraph Y Y' k U)
    (fun (j : Fin m' × (Fin d → Fin m)) z =>
      (if j.1 = z.2.1 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.2 z.1.2 else 0) -
        if j.1 = z.2.2 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.1 z.1.2 else 0)
    (fun j => if j.1 = i₀ then ∏ s, c.origin (j.2 s) else 0) (x := fun j => w j.1 j.2)
    (fun ⟨p, i, j⟩ hp => by
      obtain ⟨a, ha⟩ := send (certificatePoint p.1) (certificatePoint p.2) ⟨_, Prod.ext rfl hp.2⟩
      simp only [hw, t.coord10, t'.coord10] at ha
      simp only [map_sub, apply_ite e, map_zero, map_mul, map_prod, mul_sub, Finset.sum_sub_distrib]
      rw [sum_mul_indicator_fst_eq _ i fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value j p.2),
        sum_mul_indicator_fst_eq _ j fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value i p.2)]
      simp only [← mul_assoc, ← Finset.sum_mul, ha]
      ring)
    (by
      simp only [apply_ite e, map_zero, map_prod, ← origin]
      rwa [sum_mul_indicator_fst_eq _ i₀ fun μ : Fin d → Fin m => ∏ s, Y.coord10 0 (μ s), ← hw])
  refine ⟨fun i μ => y (i, μ), ⟨i₀, by rwa [sum_mul_indicator_fst_eq _ i₀ fun μ : Fin d → Fin m => ∏ s, c.origin (μ s)] at y₀⟩,
    fun p hp i j => ?_⟩
  have z := hy (p, i, j) hp
  simp only [mul_sub, Finset.sum_sub_distrib] at z
  rw [sum_mul_indicator_fst_eq _ i fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value j p.2,
    sum_mul_indicator_fst_eq _ j fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value i p.2, sub_eq_zero] at z
  simpa only [← mul_assoc, ← Finset.sum_mul] using z

private theorem affine_compatible_of_action (t : Y.RealizesCertificateValues e c) {s : RingAut AlgNumbers} {σ : AbelianVarietyGalois.Invariant2 (e '' K)}
    (hσ : ∀ a, σ.1 (e a) = e (s a)) {l l' : CertificatePoint g k}
    (h : Y.action σ (Y.cover.map (certificatePoint l)) = Y.cover.map (certificatePoint l')) : c.AffineCompatible s l l' := by
  obtain ⟨a, ha⟩ := action_eq_iff_proportional.1 h
  simp only [t.coord10, hσ] at ha
  exact fun i j => e.injective (by rw [map_mul, map_mul, ha, ha, mul_right_comm])

theorem ThetaCertificate.compatible_of_linear_equiv (v : c.IsValidCertificate2 K n) (v' : c'.IsValidCertificate2 K n') (dvd : q ∣ k) (t : Y.RealizesCertificateValues e c)
    (t' : Y'.RealizesCertificateValues e c') {U : V (Fin g) ≃ₗ[ℝ] V (Fin g)} (h : Y.IsCompatibleLift2 Y' U) (h' : Y'.IsCompatibleLift2 Y U.symm)
    (equations3 : ∃ G, Y.ValuesConjugate Y' d (Y.correspondenceGraph Y' U) G) (hMatchSymm : ∃ G, Y'.ValuesConjugate Y d (Y'.correspondenceGraph Y U.symm) G) :
    c.HasCorrespondence c' K q d := by
  have k₀ := v.ne_zero
  have M₀ := certificate_denominator_ne_zero2 (g := g) k₀
  have := NeZero.mk (show 16 * k * certificateDenominator g k ≠ 0 by positivity)
  refine ⟨certificatePairGraph Y Y' k U, ⟨0, ?_, rfl, rfl⟩, fun p hp => ?_, fun s p hp => ?_, torsion_graph_of_homogeneous_map v dvd t t' h equations3, ?_⟩
  · have z : certificatePoint (0 : CertificatePoint g k) = 0 := by
      rw [certificate_point_eq_scaled_shift, show PiIExponential.up (0 : CertificatePoint g k) = 0 from rfl, PiIExponential.latticePoint_zero, smul_zero]
    simp [certificatePairGraph, z]
  · obtain ⟨l, h₁, h₂⟩ := exists_double_certificate_index (q := q) k₀ p.1
    obtain ⟨l', k₁, k₂⟩ := exists_double_certificate_index (q := q) k₀ p.2
    refine ⟨(l, l'), ⟨?_, ?_⟩, h₁, k₁⟩
    · rw [h₂ Y dvd, map_nsmul, smul_comm, hp.1, smul_zero]
    · rw [h.congr (h₂ Y dvd), k₂ Y' dvd, map_nsmul, map_nsmul, map_nsmul, hp.2]
  · obtain ⟨σ, hσ⟩ := ThetaArithmetic.T.extend_field_aut_to_complex e s.1
    let τ : AbelianVarietyGalois.Invariant2 (e '' K) := ⟨σ, by
      rintro _ ⟨z, hz, rfl⟩
      rw [hσ, s.2 z hz]⟩
    have z : (16 * certificateDenominator g k) • Y.action τ (Y.cover.map (certificatePoint p.1)) = 0 := by
      rw [← map_nsmul, hp.1, map_zero]
    obtain ⟨l, hl⟩ := exists_certificate_index_of_torsion k₀ dvd z
    obtain ⟨l', hl'⟩ := exists_certificate_index_of_torsion k₀ dvd (h.torsion_map (hl ▸ z))
    have act := h.action τ (16 * certificateDenominator g k) _ _ (by positivity) ((map_nsmul _ _ _).trans hp.1) hl.symm
    exact ⟨(l, l'), ⟨hl ▸ z, hl'.symm⟩, affine_compatible_of_action t hσ hl.symm,
      affine_compatible_of_action t' hσ (by rw [← hp.2, act, hl'])⟩
  · rw [swap_preimage_torsion_graph h h']
    exact torsion_graph_of_homogeneous_map v' dvd t' t h' hMatchSymm

end PeriodLatticeRealization
