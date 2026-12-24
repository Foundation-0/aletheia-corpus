/- Reading edition
Relates certificate points to scaled shifts of characteristics, shows they respect
doubling and Galois actions, and transfers certificate correspondences to image sets of
covering maps.
-/

import P.Periods.P.ProjectiveCoordinatesAndTorsionIndices

namespace PeriodLatticeRealization

open Transcendence.K Matrix AbelianVarietyGalois MvPolynomial ThetaEmbeddedCover

variable {K : ComplexSubfield} {e : AlgNumbers →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
  {Y : ThetaEmbeddedCover g q m C (Invariant2 (e '' K))} {Y' : ThetaEmbeddedCover g q m' C' (Invariant2 (e '' K))} {c : ThetaCertificate g k m}
  {c' : ThetaCertificate g k m'}

theorem ThetaCertificate.IsCertificateCorrespondence.symm {S} (h : c.IsCertificateCorrespondence c' K q d S) : c'.IsCertificateCorrespondence c K q d (Prod.swap ⁻¹' S) := by
  obtain ⟨⟨p, hp, z₁, z₂⟩, double, bounded_images_form_sublattice, forward, backward⟩ := h
  refine ⟨⟨p.swap, hp, z₂, z₁⟩, fun p hp => ?_, fun s p hp => ?_, backward, forward⟩
  · obtain ⟨p', hp', u, v⟩ := double _ hp
    exact ⟨p'.swap, hp', v, u⟩
  · obtain ⟨p', hp', u, v⟩ := bounded_images_form_sublattice s _ hp
    exact ⟨p'.swap, hp', v, u⟩

private theorem certificate_point_eq_scaled_shift (l : CertificatePoint g k) :
    certificatePoint l = ((16 * certificateDenominator g k : ℕ) : ℝ)⁻¹ • localShiftPoint (PiIExponential.up l) := by
  rw [certificatePoint, scaledShiftPoint, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem certificatePoint_eq_zero {l : CertificatePoint g k} (h : PiIExponential.up l = 0) : certificatePoint l = 0 := by
  rw [certificate_point_eq_scaled_shift, h, PiIExponential.latticePoint_zero, smul_zero]

private theorem map_certificatePoint_double (k₀ : k ≠ 0) (hq : q ∣ k) {l l' : CertificatePoint g k}
    (h : ∃ t, PiIExponential.up l' = 2 • (PiIExponential.up l + (8 * k * certificateDenominator g k) • t)) :
    Y.cover.map (certificatePoint l') = 2 • Y.cover.map (certificatePoint l) := by
  obtain ⟨t, h⟩ := h
  rw [cover_certificate_point_of_congr k₀ hq (x := 2 • PiIExponential.up l) (t := t) (by rw [h, smul_add, smul_smul]; congr 2; ring), ← map_nsmul,
    certificate_point_eq_scaled_shift, smul_comm 2, show localShiftPoint (2 • PiIExponential.up l) = 2 • localShiftPoint (PiIExponential.up l) from map_nsmul (latticeHom g) 2 _]

private theorem action_map_certificatePoint (t : Y.RealizesCertificateValues e c) {σ : AbelianVarietyGalois.Invariant2 (e '' K)} {s : RingAut AlgNumbers}
    (hs : ∀ x, σ.1 (e x) = e (s x)) {l l' : CertificatePoint g k} (h : c.AffineCompatible s l l') :
    Y.action σ (Y.cover.map (certificatePoint l)) = Y.cover.map (certificatePoint l') :=
  action_eq_iff_proportional.2 ((exists_scalar_iff_cross_mul_eq (point_coordinates_ne_zero _)).2 fun i j => by
    simp only [t.coord10, hs, ← map_mul, h i j])

private theorem isDense_of_divisible_points {R : ℕ} (k₀ : k ≠ 0) (dvd : q * q * R.factorial ∣ k) {S : Set C}
    (h : ∀ l : CertificatePoint g k, (∃ t, PiIExponential.up l = q • t) → Y.cover.map (certificatePoint l) ∈ S) : Y.IsDense R S := by
  intro r hr Q hQ zero a
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  have M₀ : certificateDenominator g k ≠ 0 := by
    unfold certificateDenominator relationDegree2
    positivity
  have := NeZero.mk (mul_ne_zero (mul_ne_zero (by decide : 16 ≠ 0) k₀) M₀)
  obtain ⟨u, hu⟩ := dvd
  have hM : certificateDenominator g k = q * (16 * q * R.factorial * (u * relationDegree2 g (16 * k))) := by
    rw [certificateDenominator]
    nth_rw 1 [hu]
    ring
  suffices (fun x => eval (Y.ψ · x) Q) = 0 from congrFun this (16 • a)
  by_contra F₀
  obtain ⟨l, hl⟩ := (IsWeightedAutomorphic.eval (w := 1) (x := fun x i => Y.ψ i x)
    (fun i => (Y.coverSpec.isTheta i).isSection2) hQ).exists_torsion_ne_zero Y.cover.siegelProof (Even.mul_right (by decide) q)
    (right_ne_zero_of_mul (hM ▸ M₀)) (dvd_mul_right _ _) hr F₀
  obtain ⟨b, hb⟩ := PiIExponential.reduce2 (m := 16 * k * certificateDenominator g k) (q • l)
  obtain ⟨l', hl'⟩ := hb 0
  have hb : PiIExponential.up b = q • l + (16 * k * certificateDenominator g k) • (-l') := by
    rw [zero_add b, show PiIExponential.up (0 : CertificatePoint g k) = 0 by ext <;> simp [PiIExponential.up], zero_add, natCast_zsmul] at hl'
    rw [hl', smul_neg, add_neg_cancel_right]
  have := zero _ (cover_certificate_point_of_congr (Y := Y) k₀ hq hb ▸ h b (hq.elim fun v hvSpec => ⟨l + (16 * v * certificateDenominator g k) • (-l'), by
    rw [hb, smul_add, smul_smul]
    nth_rw 1 [hvSpec]
    congr 2
    ring⟩))
  refine hl (Eq.trans ?_ this)
  have q₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Y.cover.ne_zero
  congr 2
  funext i
  rw [coord10, show localShiftPoint (q • l) = q • localShiftPoint l from map_nsmul (latticeHom g) q l, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, scaledShiftPoint, hM]
  congr 2
  push_cast
  field_simp

theorem ThetaCertificate.IsCertificateCorrespondence.certificate_correspondence_image {S} (h : c.IsCertificateCorrespondence c' K q d S) (v : c.IsValidCertificate2 K n)
    (dvd : q * q * (densityDegreeBound g q d).factorial ∣ k) (t : Y.RealizesCertificateValues e c) (t' : Y'.RealizesCertificateValues e c') :
    Y.IsGoodCorrespondence Y' d ((fun p => (Y.cover.map (certificatePoint p.1), Y'.cover.map (certificatePoint p.2))) '' S) := by
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  obtain ⟨⟨o, ho, z₁, z₂⟩, double, bounded_images_form_sublattice, ⟨hPart, G, ⟨i₀, G₀⟩, hG⟩, -⟩ := h
  refine ⟨⟨o, ho, by simp [certificatePoint_eq_zero, z₁, z₂]⟩, ?_, fun σ => ?_, isDense_of_divisible_points v.ne_zero dvd fun l hl => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', u, w⟩ := double p hp
    exact ⟨p', hp', Prod.ext (map_certificatePoint_double v.ne_zero hq u) (map_certificatePoint_double v.ne_zero hq w)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs⟩ := ThetaArithmetic.T.exists_restriction_to_algebraic e (K := K) (σ := σ.1) fun x hx => σ.2 _ ⟨x, hx, rfl⟩
    obtain ⟨p', hp', u, w⟩ := bounded_images_form_sublattice ⟨s.1, s.2⟩ p hp
    exact ⟨p', hp', Prod.ext (action_map_certificatePoint t hs u).symm (action_map_certificatePoint t' hs w).symm⟩
  · obtain ⟨l', hl'⟩ := hPart l hl
    exact ⟨_, ⟨_, hl', rfl⟩, rfl⟩
  choose Q hQ value using fun i => exists_homogeneous_of_weighted_sum fun μ => e (G i μ)
  have table (l i) : eval (Y.coord10 (certificatePoint l)) (Q i) = e (∑ μ, G i μ * ∏ t, c.value (μ t) l) := by
    simp only [value, t.coord10, map_sum, map_mul, map_prod]
  refine ⟨Q, hQ, ⟨i₀, ?_⟩, ?_⟩
  · rw [← certificatePoint_eq_zero z₁, table]
    simpa only [(v.zero _ z₁).1, map_ne_zero] using G₀
  rintro a a' ⟨p, hp, q⟩
  obtain ⟨κ, hκ⟩ := cover_eq_iff_proportional.1 (Prod.ext_iff.1 q).1.symm
  obtain ⟨κ', hκ'⟩ := cover_eq_iff_proportional.1 (Prod.ext_iff.1 q).2
  obtain ⟨u, hu⟩ := (exists_scalar_iff_cross_mul_eq (x := fun i => eval (Y.coord10 (certificatePoint p.1)) (Q i))
    (Y'.point_coordinates_ne_zero (certificatePoint p.2))).2 fun i j => by
      simp only [table, t'.coord10, ← map_mul, hG p hp i j]
  refine ⟨κ ^ d * (u * κ'), fun i => ?_⟩
  rw [show Y.coord10 a = _ from _root_.funext hκ, eval_smul_of_isHomogeneous13 (hQ i), hu, hκ']
  ring

end PeriodLatticeRealization
