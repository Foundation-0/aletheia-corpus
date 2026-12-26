/- Reading edition
Transfers torsion fixation to a lattice action and realizes invariant homogeneous systems
as projective coordinates on an isomorphic abelian variety.
-/

import P.Periods.G.GoodReductionAndThetaIntegrality
import P.Periods.P.PeriodScalingAndInvariantThetaSystems
import P.Periods.P.PolarizationAndPeriodCovers
import P.Periods.T.TorsionGaloisActionOnModels
import P.Periods.T.ThetaTranslateSpanAndModelExistence
import P.Periods.P.PeriodMatricesAndGaloisHomomorphisms

namespace PeriodLatticeRealization

open AbelianVarietyGalois Transcendence.K CategoryTheory AlgebraicGeometry Matrix

variable {K : ComplexSubfield} [NumberField K] {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g k : ℕ} {ι : Type} {F : UniformizationData A e g}
  {X : ThetaCoverData g k (CoordinateFamily A (e.comp (algebraMap K AlgNumbers))) (AbelianVarietyGalois.Invariant2 (e '' K))}

private theorem UniformizationData.IsUniformizedBy.action_fixed_of_galois_torsion_fixed (cover : F.IsUniformizedBy X) {σ : AbelianVarietyGalois.Invariant2 (e '' K)} {s : absoluteGaloisGroup K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : GeometricPoint2 A, n • P = 0 → s • P = P) {y}
    (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨P, rfl⟩ : ∃ P, CoordinateFamily.map A e rfl P = y :=
    Hypotheses.exists_geometric_torsion_lift (A := diagonalEqualizer.stepFiber.model5 A) (Hypotheses.torsion_card_of_geometric_torsion Torsion5.geometric_divisibility_and_torsion) rfl n₀ hy
  refine CoordinateFamily.ext ?_
  conv_rhs => rw [← h P (Hypotheses.map_injective_of_field (diagonalEqualizer.stepFiber.model5 A) e rfl
    ((map_nsmul (CoordinateFamily.map A e rfl) n P).trans (hy.trans (map_zero (CoordinateFamily.map A e rfl)).symm)))]
  rw [cover.2]
  change specMap2 (σ.1 : ℂ →+* ℂ) ≫ specMap2 e ≫ P.schemeHom = specMap2 e ≫ specMap2 (s.1 : AlgNumbers →+* AlgNumbers) ≫ P.schemeHom
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (specMap2 · ≫ P.schemeHom) (RingHom.ext hs)

private theorem UniformizationData.IsUniformizedBy.exists_charts_of_invariant_system [Fintype ι] (cover : F.IsUniformizedBy X) {ψ : ι → V (Fin g) → ℂ}
    (s : X.IsAdapted5 ψ) : ∃ (B : AbelianVariety3 K) (c : importedCharts B.X ι) (u : V (Fin g) →+ CoordinateFamily B (e.comp (algebraMap K AlgNumbers))),
      Isomorphic2 A B ∧ Function.Surjective u ∧ ∀ a, c.IsChartCoordinates (u a).schemeHom (ψ · (16 • a)) := by
  obtain ⟨f, Λ, h⟩ := s.exists_importedModel
  have hAlgebraic (i) (n : ℕ) (x) (n₀ : n ≠ 0) (hx : X.map (n • x) = 0) : IsAlgebraic ℚ (ψ i x) := by
    obtain ⟨m, y, hy⟩ := mem_base_of_galois_fixed 1 e.fieldRange (x := ψ i x) fun σ hσ => ((s.galois_one
      ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ _ ⟨z, rfl⟩⟩ i).eval_eq_of_fixed_torsion n₀ (fun y => cover.action_fixed_of_galois_torsion_fixed (s := 1)
        (fun z => hσ _ ⟨z, rfl⟩) (by positivity) fun P _ => one_smul _ P) hx).symm
    rw [one_pow, pow_one] at hy
    exact hy ▸ ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).algHom e.toRatAlgHom
  have tor := h.tor (e := e) hAlgebraic
  obtain ⟨B, c, u, hu⟩ := tor.exists_abelian_variety_uniformization K fun σ hσ =>
    h.exists_galois_action_on_torsion s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((exists_period_data_and_finite_fixers K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.uniformization2.1, F'.uniformization2.2, F'.uniformization2.3, F'.uniformization2.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.siegelProof.exists_differential_equiv_rat
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (remaining_condition X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.isAffineOpen_chart, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    u.comp P.toLinearEquiv.toAddMonoidHom, galois_descent_of_period_matrices.isomorphic_of_equivariant_period_equiv F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_)
      fun γ Q Q' z w fin hQ hQ' hw => ?_, hu.surj.comp P.surjective, fun a => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := ThetaArithmetic.T.exists_places_dvd_norm_prod_le e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.is_galois_of_algebraic_alg_closed (g := γ) hσ (hQ'.trans ha') _).2 (h.quadratic_packing_normal_form s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (CoordinateFamily.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change specMap2 (σ : ℂ →+* ℂ) ≫ specMap2 e ≫ Q.schemeHom = specMap2 e ≫ specMap2 (γ.1 : AlgNumbers →+* AlgNumbers) ≫ Q.schemeHom
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (specMap2 · ≫ Q.schemeHom) (RingHom.ext hσ)
  obtain ⟨d, d₀, hd⟩ := h.value a
  rw [← hP, ← inv_smul_eq_iff₀ d₀] at hd
  exact (hu.co (P a)).smul.2 ⟨Units.mk0 _ (inv_ne_zero d₀), hd.symm⟩

theorem exists_lattice_action_and_charts : ThetaProjectiveModelExists := fun K _ A e => by
  obtain ⟨F, k, X, cover⟩ := exists_period_cover A e
  obtain ⟨Y, law⟩ := X.exists_compatible_system
  have fix {σ : AbelianVarietyGalois.Invariant2 (e '' K)} {s : absoluteGaloisGroup K} (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0)
      (h : ∀ P : GeometricPoint2 A, n • P = 0 → s • P = P) (y) (hy : n • y = 0) : Y.action σ y = y := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (law.actionIff σ a a).2 (cover.action_fixed_of_galois_torsion_fixed hs n₀ h ?_)
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← withTensor_nsmul2, ← law.mem_iff]
    exact (QuotientAddGroup.eq_zero_iff _).1 hy
  refine ⟨k, Y, fun n n₀ => (Hypotheses.GeometricPointStabilizers.exists_common_finite_support (Hypotheses.GeometricPointStabilizers.finite_geometric_torsion Torsion5.geometric_divisibility_and_torsion (diagonalEqualizer.stepFiber.model5 A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E r hr ne good σ s hs frob j => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := ThetaArithmetic.T.exists_restriction_to_algebraic e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact fix (s := s) hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · let γ : absoluteGaloisGroup K := ⟨s, fun z hz => e.injective ((hs z).symm.trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
    exact fix (s := γ) hs (pow_ne_zero j hr.ne_zero) fun P => good γ ⟨E, frob⟩ _ P fun d => ne
      ((Nat.prime_dvd_prime_iff_eq E.prime.out hr).1 (E.prime.out.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1
        ((Hypotheses.CoordinateRankEmbedding.place_divides_iff_prime_dvd ⟨E.p, E.e, E.above⟩ _).1 d)))).symm
  rintro _ m ψ s₀ ⟨t, rfl⟩ form hFormSpec fixed
  have t₀ := right_ne_zero_of_mul s₀
  have t₁ : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 t₀
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨B, c, u, iso, hUSpec, co⟩ := UniformizationData.IsUniformizedBy.exists_charts_of_invariant_system (F := F) (X := X.scale_transfer_props t₀)
    ⟨⟨(t : ℂ)⁻¹ • N, by simp [N₀, t₀], fun a => (hN ((t : ℝ)⁻¹ • a)).trans (by
      rw [periodMap_smul, mulVec_smul, smul_mulVec, Complex.ofReal_inv, Complex.ofReal_natCast]
      rfl)⟩, act⟩ (law.invariant_system_of_spanning_sections t₀ form hFormSpec fixed)
  refine ⟨B, c, u.comp (nsmulAddMonoidHom t), iso, hUSpec.comp fun a => ⟨_, nsmul_inv_cast_smul t₀ a⟩, fun a => ?_⟩
  change c.IsChartCoordinates (u (t • a)).schemeHom _
  simpa only [← mul_smul 16 t, smul_comm _ (16 * t), nsmul_inv_cast_smul s₀] using co (t • a)

end PeriodLatticeRealization
