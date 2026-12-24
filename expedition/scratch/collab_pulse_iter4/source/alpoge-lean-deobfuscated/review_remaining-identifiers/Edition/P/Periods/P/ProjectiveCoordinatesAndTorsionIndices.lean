/- Reading edition
Characterizes equality and conjugacy of covered points by proportional coordinates and
shows that certificate indices represent every point annihilated by the prescribed
multiple.
-/

import P.Periods.T.ThetaCertificateCorrespondences

namespace PeriodLatticeRealization

open Transcendence.K Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : ThetaEmbeddedCover g q m C Γ} {Y' : ThetaEmbeddedCover g q m' C' Γ}

noncomputable def ThetaCoverData.ofTrivialAction {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (q₀ : q ≠ 0) (j : V (Fin g) →+ C)
    (jet_block_map_eq_top : Function.Surjective j) (integral : ∀ a, j a = 0 → ∃ l, a = localShiftPoint l) (exponent : ∀ l, j (q • localShiftPoint l) = 0) :
    ThetaCoverData g q C ⊥ where
  Ω := Ω
  map := j
  action := 1
  siegelProof := h
  ne_zero := q₀
  surjective := jet_block_map_eq_top
  integral := integral
  exponent := exponent
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨thetaChar Ω, h.holomorphic, fun l hl => ?_, fun n _ => ⟨.id, 1, fun a _ => ⟨?_, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    · obtain ⟨l, rfl⟩ := integral l hl
      rw [show 16 • localShiftPoint l = localShiftPoint (16 • l) from (map_nsmul (latticeHom g) 16 l).symm]
      refine (h.translate_lattice_thetaChar _).trans ?_
      rw [Even.neg_one_zpow, one_smul]
      rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
      exact Even.mul_right (by decide) _
    · rfl

theorem exists_scalar_iff_cross_mul_eq {R ι : Type} [Field R] {x y : ι → R} (h : y ≠ 0) :
    (∃ c, ∀ i, x i = c * y i) ↔ ∀ i j, x i * y j = x j * y i := by
  refine ⟨fun ⟨c, hc⟩ i j => by rw [hc, hc, mul_right_comm], fun k => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact ⟨x j / y j, fun i => by rw [div_mul_eq_mul_div, ← k, mul_div_cancel_right₀ _ hj]⟩

theorem eval_smul_of_isHomogeneous13 {ι : Type} {Q : MvPolynomial ι ℂ} (h : Q.IsHomogeneous d) (c : ℂ) (x : ι → ℂ) :
    eval (fun i => c * x i) Q = c ^ d * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have e : ∑ v ∈ s.support, s v = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem exists_homogeneous_of_weighted_sum (w : (Fin d → Fin m) → ℂ) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d ∧
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) :=
  ⟨∑ μ, MvPolynomial.C (w μ) * ∏ t, X (μ t), IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _, fun x => by simp⟩

theorem exists_monomial_expansion3 {Q : MvPolynomial (Fin m) ℂ} (h : Q.IsHomogeneous d) : ∃ w : (Fin d → Fin m) → ℂ,
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) := by
  obtain ⟨w, rfl⟩ := PolyIntegerPoints.exists_monomial_expansion4 _ Q h
  exact ⟨w, fun x => by simp⟩

theorem certificate_denominator_ne_zero (k₀ : k ≠ 0) : certificateDenominator g k ≠ 0 := by
  unfold certificateDenominator relationDegree2
  positivity

namespace ThetaEmbeddedCover

theorem point_coordinates_ne_zero (a : V (Fin g)) : Y.coord10 a ≠ 0 := by
  obtain ⟨f, Λ, h⟩ := Y.coverSpec.exists_importedModel
  obtain ⟨c, -, hc⟩ := h.value a
  exact right_ne_zero_of_smul (hc.symm.trans_ne (h.embeds.ne_zero _))

theorem cover_eq_iff_proportional {a b : V (Fin g)} :
    Y.cover.map a = Y.cover.map b ↔ ∃ c : ℂ, ∀ i, Y.coord10 a i = c * Y.coord10 b i := by
  obtain ⟨f, Λ, h⟩ := Y.coverSpec.exists_importedModel
  obtain ⟨P, hP⟩ := Y.cover.siegelProof.exists_differential_equiv_rat
  obtain ⟨s, s₀, hs⟩ := h.value a
  obtain ⟨t, t₀, ht⟩ := h.value b
  rw [← sub_eq_zero, ← map_sub, ← h.mem_iff, ← hP, map_sub, hP, ← h.embeds.fibre, hs, ht]
  refine ⟨fun ⟨c, hc⟩ => ⟨s⁻¹ * (c * t), fun i => ?_⟩, fun ⟨c, hc⟩ => ⟨s * c * t⁻¹, funext fun i => ?_⟩⟩
  · rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ s₀]
    exact congrFun hc i
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel_left₀ t₀, mul_assoc]
    exact congrArg _ (hc i)

theorem action_eq_iff_proportional {σ : Γ} {a b : V (Fin g)} : Y.action σ (Y.cover.map a) = Y.cover.map b ↔
    ∃ c : ℂ, ∀ i, σ.1 (Y.coord10 a i) = c * Y.coord10 b i := by
  refine ⟨Y.conjugate σ a b, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨a', ha⟩ := Y.cover.surjective (Y.action σ (Y.cover.map a))
  obtain ⟨t, ht⟩ := Y.conjugate σ a a' ha.symm
  have t₀ : t ≠ 0 := fun z => point_coordinates_ne_zero a (funext fun i =>
    (map_eq_zero σ.1).1 ((ht i).trans (by rw [z, zero_mul])))
  exact ha.symm.trans (cover_eq_iff_proportional.2 ⟨t⁻¹ * c, fun i => by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ t₀]
    exact (ht i).symm.trans (hc i)⟩)

noncomputable def certificatePoint (l : CertificatePoint g k) : V (Fin g) := (16 : ℝ)⁻¹ • scaledShiftPoint (certificateDenominator g k) (PiIExponential.up l)

theorem RealizesCertificateValues.coord10 {e : AbelianVarietyGalois.AlgNumbers →+* ℂ} {c : ThetaCertificate g k m} (h : Y.RealizesCertificateValues e c) (l i) :
    Y.coord10 (certificatePoint l) i = e (c.value i l) :=
  (congrArg (Y.ψ i) (nsmul_inv_cast_smul (n := 16) (by decide) _)).trans (h i l)

theorem cover_certificate_point_of_congr (k₀ : k ≠ 0) (hq : q ∣ k) {l : CertificatePoint g k} {x t}
    (h : PiIExponential.up l = x + (16 * k * certificateDenominator g k) • t) :
    Y.cover.map (certificatePoint l) = Y.cover.map (((16 * certificateDenominator g k : ℕ) : ℝ)⁻¹ • localShiftPoint x) := by
  obtain ⟨r, rfl⟩ := hq
  have M₀ : (certificateDenominator g (q * r) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (certificate_denominator_ne_zero k₀)
  have e : certificatePoint l = ((16 * certificateDenominator g (q * r) : ℕ) : ℝ)⁻¹ • localShiftPoint x + r • q • localShiftPoint t := by
    rw [certificatePoint, scaledShiftPoint, h, PiIExponential.latticePoint_add, show localShiftPoint (_ • t) = _ • localShiftPoint t from map_nsmul (latticeHom g) _ _]
    push_cast
    match_scalars <;> field_simp
  rw [e, map_add, map_nsmul, Y.cover.exponent, smul_zero, add_zero]

theorem exists_certificate_index_of_torsion (k₀ : k ≠ 0) (hq : q ∣ k) {P : C} (h : (16 * certificateDenominator g k) • P = 0) :
    ∃ l : CertificatePoint g k, Y.cover.map (certificatePoint l) = P := by
  have M₀ := certificate_denominator_ne_zero (g := g) k₀
  have := NeZero.mk (show 16 * k * certificateDenominator g k ≠ 0 by positivity)
  obtain ⟨a, rfl⟩ := Y.cover.surjective P
  obtain ⟨x, hx⟩ := Y.cover.integral _ ((map_nsmul _ _ a).trans h)
  obtain ⟨l, hl⟩ := PiIExponential.reduce2 (m := 16 * k * certificateDenominator g k) x
  obtain ⟨t, ht⟩ := hl 0
  rw [show PiIExponential.up (0 : CertificatePoint g k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  refine ⟨l, (cover_certificate_point_of_congr k₀ hq (x := x) (t := -t) (by rw [ht, smul_neg, add_neg_cancel_right])).trans ?_⟩
  rw [← hx, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by positivity))]

end ThetaEmbeddedCover

end PeriodLatticeRealization
