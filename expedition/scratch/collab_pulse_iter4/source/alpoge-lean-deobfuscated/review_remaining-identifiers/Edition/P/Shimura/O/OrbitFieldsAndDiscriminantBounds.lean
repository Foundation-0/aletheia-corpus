/- Reading edition
Uses finite Galois orbit and valuation hypotheses to bound extension degrees and
normalized logarithmic discriminants, then applies these bounds to transformed
coordinates.
-/

import P.SpecialSubvarieties.D.DiscriminantAndHeightComparisons
import P.Shimura.R.RootDiscriminantGrowthEstimates
import P.PureShimura.C.CongruenceCosetRepresentativesPart2
import P.SpecialPoints.A.AckermannIterationArithmetic

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.R.xLeft
open Matrix Filter Topology PureShimura2 PureShimura2.H PureShimura2.Z PureShimura2.Z.logT PureShimura2.Z.SizeAtMost2 IntermediateField NumberField
open Siegel2.F (AlgNumbers embed2)
open MixedShimura2.Special2 (projectiveHeight logRootDiscriminant2 ht coordinateRatio LaurentPoly WeightedTensor isInertConjugate IsInertiaOnAlgebraic HasBoundedDuplicationModel)
open Module (finrank)
open PureShimuraBounds2 (A flagWeightsSatisfy)
open PureShimuraBounds2.Z (scale2 A_apply_A)

theorem exists_orbit_field_discriminant_bound (hc : ShimuraComponentBounds.DiscriminantOfAdjoin) (wt : WeightedTensor) (f1 : ThetaMatrixArithmetic.pairedRowProduct) : ∀ (K : ComplexSubfield) [NumberField K] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
    (S : Finset (κ → ℂ)) (n : ℕ) (Q : ValuationSubring ℂ → Prop) (l : ℝ), S.card ≤ n →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (fun i => σ (ξ i)) ∈ S) → LaurentPoly K Q l →
    (∀ (O : ValuationSubring ℂ) (p : ℕ) (σ τ : ℂ ≃+* ℂ), p.Prime → O.valuation (p : ℂ) < 1 → IsInertiaOnAlgebraic O σ → (∀ i, IsAlgebraic ℚ (ξ i)) →
      (∀ a ∈ K, τ a = a) → (∀ i, τ (ξ i) = σ (ξ i)) → (¬ ∀ i, τ (ξ i) = ξ i) → Q O) →
    ∃ (k : ComplexSubfield) (_ : NumberField k), K ≤ k ∧ (∀ i, ξ i ∈ k) ∧ (finrank ℚ k : ℝ) ≤ finrank ℚ K * n ∧
      logRootDiscriminant2 k ≤ logRootDiscriminant2 K + 2 * (finrank ℚ k : ℝ) ^ 2 + n * l := by
  intro K _ κ _ ξ S n Q l hn hS hQ h
  classical
  obtain ⟨K', _, K0, K1, K2⟩ := f1 K κ ξ S hS
  have le : K ⊔ adjoin ℚ (Set.range ξ) ≤ K' := sup_le K0 (adjoin_le_iff.2 (Set.range_subset_iff.2 K2))
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI binaryEquiv : NumberField ↥(K ⊔ adjoin ℚ (Set.range ξ)) := {}
  have key := hc K _ κ ξ (S.filter (· ∈ HasBoundedDuplicationModel K ξ \ {ξ})) (fun _ => l) rfl
    (Set.ext fun v => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨And.right, fun a => ⟨by obtain ⟨⟨σ, s, rfl⟩, -⟩ := a; exact hS σ s, a⟩⟩)
    fun v m k' _ le' _ => mono_of_imp_at_finite_places wt (((wt K).2.2.2 k' Q l 0 (le_sup_left.trans le')).1 hQ) fun O p a b ⟨σ, i, e⟩ => by
      obtain ⟨⟨τ, s, rfl⟩, ne⟩ := (Finset.mem_filter.1 m).2
      exact h O p σ τ a b i (fun j => isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, K2 j⟩ : K'))) s (congrFun e)
        fun z => ne (funext z)
  refine ⟨_, binaryEquiv, le_sup_left, fun i => le_sup_right (a := K) (subset_adjoin _ _ ⟨i, rfl⟩), ?_, key.trans (add_le_add le_rfl ?_)⟩
  · exact_mod_cast (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
      (K1.trans (Nat.mul_le_mul_left _ hn))
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans hn)) (placeBound_nonneg hQ)

attribute [local irreducible] A
theorem exists_bounded_coordinate_field (wt : WeightedTensor) (f1 : ThetaMatrixArithmetic.pairedRowProduct) (r2 : InertiaImpliesRamifiedDiscriminant) (ga : GaloisActionOnDomainPoints) (fl : PureShimuraBounds2.K.boundedPrimitiveElementStatement) (fr : PureShimuraBounds2.Z.ValuativeCongruenceLevel) (hDescent8 : ShimuraComponentBounds.DiscriminantOfAdjoin) {D : Datum2} {C : D.ThetaFamilyData}
    {b M a : ℕ} {𝒜 : Fin (a + 1) → SquareMatrix D.n ℚ} (B : PureShimuraBounds2.ScaleAtLeast65536 b) (HasLinearLift : PureShimuraBounds2.Z.AdmissibleLevelData C b M 𝒜) {y} {k : ComplexSubfield} [NumberField k] {t : ℝ}
    (I : C.Support2 k y) (isGood : LaurentPoly k (errorSubspace C y) t) {x} (m : x ∈ D.X) (p : Siegel2.NonzeroScalarProportional (C.θ 3 y) (C.θ 3 x)) : ∃ (k' : ComplexSubfield) (_ : NumberField k'),
      (∀ c₀ j, etaOfScale C M 𝒜 c₀ x j ∈ k') ∧ (∀ z : ℂ, flagWeightsSatisfy b z → z ∈ k') ∧
        logRootDiscriminant2 k' + finrank ℚ k' ≤ A 32 b * (logRootDiscriminant2 k + t + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  have L := HasLinearLift.lv.1
  have hL := residue_zero_iff_exists_nsmul L
  have hN := fr D C b M a 𝒜 B HasLinearLift
  have z := HasLinearLift.sz.1
  obtain ⟨Δ, hDeltaCardLe, hΔ⟩ := exists_congruence_coset_reps D L.1
  replace hDeltaCardLe : Δ.card ≤ A 31 b := hDeltaCardLe.trans (PureShimuraBounds2.Setup6.scale2 (j := 30) B (PureShimuraBounds2.Setup6.scale2 (j := 29) B (PureShimuraBounds2.Setup6.standardProductBasis (by omega)) (PureShimuraBounds2.Setup6.standardProductBasis (by omega)))
    (PureShimuraBounds2.Setup6.standardProductBasis (by omega)))
  have hc := exists_orbit_field_discriminant_bound hDescent8 wt f1
  obtain ⟨-, -, ζ, ⟨P, P0, hPCondition, -, hP⟩, hZetaCondition, e, -, hExtensionBound⟩ := fl b {z | flagWeightsSatisfy b z} B fun _ => id
  rw [← e] at hExtensionBound
  haveI := adjoin.finiteDimensional (hZetaCondition.tower_top (A := ℚ))
  haveI : NumberField ℚ⟮ζ⟯ := {}
  replace hExtensionBound : (discr ℚ⟮ζ⟯).natAbs ≤ A 31 b := PureShimuraBounds2.Setup6.up (j := 1) (Nat.cast_le.1 ((Int.natCast_natAbs _).trans_le hExtensionBound.2))
  obtain ⟨S, cS, hS⟩ : ∃ S : Finset (Unit → ℂ), S.card ≤ A 31 b ∧ ∀ σ : ℂ ≃+* ℂ, (fun _ => σ ζ) ∈ S :=
    ⟨(P.aroots ℂ).toFinset.image fun z _ => z, Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (PureShimuraBounds2.Setup6.up hPCondition)))), fun σ => Finset.mem_image.2
        ⟨σ ζ, Multiset.mem_toFinset.2 (Polynomial.mem_aroots.2 ⟨P0, (Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toIntAlgHom _ P).trans
          (by rw [hP, map_zero])⟩), rfl⟩⟩
  have hDiscrAbsPos := Int.natAbs_pos.2 (discr_ne_zero ℚ⟮ζ⟯)
  have hLogNatNonneg : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  have v1 : ∀ (O : ValuationSubring ℂ) (q : ℕ), O.valuation (q : ℂ) ≤ 1 := fun O q => (O.valuation_le_one_iff _).2 (natCast_mem O q)
  obtain ⟨k₁, _, l1, hZetaMem, d1, hFieldBound⟩ := hc k Unit (fun _ => ζ) S _ _ _ cS (fun σ _ => hS σ) ((wt k).2.1 _ hDiscrAbsPos)
    fun O q σ τ qp v uniform_period_consequence2 _ _ e ne => by
      obtain ⟨u, hu⟩ := Int.natCast_dvd.1 (r2 _ q O σ qp v uniform_period_consequence2 ⟨_, mem_adjoin_simple_self ℚ _, fun z => ne fun i => (e i).trans z⟩)
      rw [hu, Nat.cast_mul, map_mul]
      exact (mul_le_of_le_one_right' (v1 O u)).trans_lt v
  have hFlagPointsMem : ∀ z : ℂ, flagWeightsSatisfy b z → z ∈ k₁ := fun z h => adjoin_simple_le_iff.2 (hZetaMem ()) (e.ge (subset_adjoin _ _ h))
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((first_index_card_le_two_pow_T C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k₁, σ b = b) → ∃ γ ∈ D.level2 3,
      Siegel2.F.GaloisRelated D.X (C.θ M) σ x (act2 γ x) ∧ ∀ c₀ j, σ (etaOfScale C M 𝒜 c₀ x j) = etaOfScale C M 𝒜 c₀ (act2 γ x) j := fun σ s => by
    have hBaseEstimate := s _ (hFlagPointsMem _ HasLinearLift.sz.2.1)
    have hIndexImage := s _ (l1 I.2.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := exists_mem_congruence_of_galois_fixed C L.1 hL hIndexImage hBaseEstimate m n1 fun i =>
      s _ (l1 (Set.mem_of_eq_of_mem (ratio_eq_of_proportional2 p c₁ i) (I.2.2.2 i c₁)))
    exact ⟨γ, g, (C.ex M σ L.1 hL hBaseEstimate).2 _ _ _ a1 a2, ga D C M _ 𝒜 σ x _ u L hIndexImage hBaseEstimate a1 a2⟩
  obtain ⟨k₂, binaryEquiv, hFieldInclusion, hEtaMem, d2, hExtensionBound2⟩ := hc k₁ _ (fun j : _ × _ => etaOfScale C M 𝒜 j.1 x j.2)
    (Δ.image fun δ j => etaOfScale C M 𝒜 j.1 (act2 δ x) j.2) _ _ _ (Finset.card_image_le.trans hDeltaCardLe)
    (fun σ s => by
      obtain ⟨γ, g, -, h⟩ := key σ s
      obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
      refine Finset.mem_image.2 ⟨δ, d1, funext fun j => ?_⟩
      rw [h, ← etaOfScale_congruence_invariant C L d3 (action_mem_domain2 d2 m), ← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, inv_mul_cancel_right])
    (or_add wt (((wt k).2.2.2 k₁ _ t 0 l1).1 isGood) ((wt k₁).2.1 _ (A 30 b).factorial_pos)) fun O q σ τ qp v uniform_period_consequence2 al s e ne => by_contra fun h' => by
      obtain ⟨γ, g, j, h⟩ := key τ s
      obtain ⟨s, s1, s2⟩ := exists_maximizer O ((C.base M L.1 hL).1.model.ne x m)
      have hNAtQ := hN q qp (not_le.1 fun l => h' (.inr ((v1 O _).lt_of_ne fun z =>
        v.ne (valuation_natCast_dvd O (Nat.dvd_factorial qp.pos l) z)))) O v x m γ g s
        (fun ⟨t, t1, t2, hTCondition⟩ => h' (.inl ⟨t, by simpa only [ratio_eq_of_proportional2 p] using t1, (ne_zero_iff_of_proportional3 p t).1 t2,
          by simpa only [ratio_eq_of_proportional2 p] using hTCondition⟩)) s1 ((theta_ne_zero_iff_of_translation j s).2 s1) fun i => ⟨s2 i, by
            rw [← aut_projEmbed_eq j, show τ (embed2 (C.θ M) s x i) = σ (embed2 (C.θ M) s x i) from e (s, .inl i)]
            exact uniform_period_consequence2 _ (al (s, .inl i)) (s2 i)⟩
      exact ne fun i => (h i.1 i.2).trans (congrFun (etaOfScale_congruence_invariant C L hNAtQ m i.1) i.2)
  have hANonneg : (0 : ℝ) ≤ A 31 b := Nat.cast_nonneg _
  have hMulLogLeSq : ∀ {q : ℕ}, q ≤ A 31 b → A 31 b * Real.log q ≤ A 31 b * A 31 b := fun h =>
    mul_le_mul_of_nonneg_left ((Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 h)) hANonneg
  refine ⟨k₂, binaryEquiv, fun c₀ j => hEtaMem (c₀, j), fun z h => hFieldInclusion (hFlagPointsMem z h), (ratio_scalar_descends zero_le_two hANonneg (hLogNatNonneg _) hANonneg (hLogNatNonneg _) (discriminantTerm_nonneg k) (placeBound_nonneg isGood) (one_le_finrank2 k)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) d1 d2 hFieldBound hExtensionBound2).trans (mul_le_mul_of_nonneg_right ?_
      (add_nonneg (add_nonneg (discriminantTerm_nonneg k) (placeBound_nonneg isGood)) (sq_nonneg _)))⟩
  have a1 := hMulLogLeSq hExtensionBound
  have a2 := hMulLogLeSq (PureShimuraBounds2.Setup6.toPoint2 (j := 30) B le_rfl)
  have a3 : ((A 31 b + 3 : ℕ) : ℝ) ^ 5 ≤ A 32 b := by
    exact_mod_cast (scale2 le_rfl (le_add_right (PureShimuraBounds2.Setup6.constantLift B (by decide)))).trans_eq (A_apply_A 1 31 b)
  push_cast at a3
  generalize (A 31 b : ℝ) = X at hANonneg a1 a2 a3 ⊢
  nlinarith [pow_nonneg hANonneg 2, pow_nonneg hANonneg 3, pow_nonneg hANonneg 4, pow_nonneg hANonneg 5]
end MixedShimura3.R.xLeft
