/- Reading edition
Combines geometric hypotheses, reduction, projection estimates, polynomial level bounds
and curve counting to establish uniform coordinate bounds for optimal subvarieties.
-/

import P.AdditionalResults.O.OptimalSubvarietyCountingBounds
import P.AdditionalResults.F.FieldsOfDefinitionAndOrbitComplexity
import P.AdditionalResults.G.GroupSaturationOfClosedSystems
import P.AdditionalResults.E.ExplicitNaturalNumberTowerBounds

set_option autoImplicit false
noncomputable section
namespace GrowthBounds
open Siegel2 Matrix Complex MvPolynomial Polynomial5
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem frameExistence2_of_isTrivialOn (f : IsTrivialOn) : frameExistence2 := by
  intro g M 𝒯 𝔉 c b C hl hG hA hb hM hm hc hParam hFiltrationMono hS hX hC Γ hΓ V hV
  classical
  have hMinConjHeight := f.bounded8 g M 𝒯 hl
  have hHomogeneousSpan := f.hSiegelLift g M 𝒯 hl hG
  have hno := (f.hFieldInput _ _ _ _ _ hMinConjHeight).1
  refine ⟨exists_field_of_definition hno ((f.dimEq2 g M 𝒯 hl Γ hΓ V).1 hV).1, fun δ D e K he hK hDelta => ?_⟩
  have hK' : negStep.HasBoundedFieldPresentation D K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
  have hlFirst := hl.1
  have hz : 0 < 2 * M ^ 2 := by positivity
  have hζ : seq2 M ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := by exact_mod_cast hlFirst.ne'
    rw [seq2, ex, ← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_two_pi_mul_I
    push_cast
    field_simp
  have hX' : ∀ d, ∀ p ∈ siegelProof g, F.BoundedAlgebraicDegree ⊥ d (thetaConstantAtLevel M p) → ∃ N ≤ b * d ^ b, HasSpecialLevel M (pointSpecialClosure M p) N := fun d p hp hd => by
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hX d p hp hd
    exact ⟨n, h4, (((f.reduction_spec g _ 𝒯 hl).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩
  have hcard : Fintype.card (LayeredIndex g M) = M ^ (2 * g) := by simp [two_mul]
  obtain ⟨u, u1, hLeMul, hTripleDiffZero, u4, hComparison, hSix⟩ := HeightBounds13.exists_common_bound_sq_le_slot_degree hb hM hm
  have hbPos : 0 < b := by omega
  have hnum := fun e (he : 0 < e) => HeightBounds13.exists_bounded_power_thresholds (C := (diagonal_equalizer_stable g M).index * C (δ + 1) (2 * (8 * e * b)) * b)
    (c := C (δ + 1) (16 * b * e) + 1) hbPos he hK'.scaled_adjoint_product_nonneg hz (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((subgroup_index_le f.hSecondAux2 f.hLTwo hl).trans u1) hLeMul) (Nat.le_succ _)) hTripleDiffZero u4 hComparison
  have hO := fun e (he : 0 < e) => counting_bound_of_uniformization (δ := δ + 1) (n := 8 * e * b) f hl hA hParam hFiltrationMono hS hbPos (by positivity) hC
  obtain ⟨d₀, n₀, a1, -, a3, hIterAckFour, hAckFiveSucc⟩ := hnum e he
  obtain ⟨d₁, -, -, hTagCapacity, hIndexCardLe, -⟩ := hnum 1 one_pos
  have hBound := negStep.optimal_family_card_le f hMinConjHeight hHomogeneousSpan hz hζ hK' hDelta hbPos hX' (hO e he) a3 a1 hIterAckFour
  rw [hcard] at hBound
  have hω := HeightBounds13.real_le_of_pow_le he (hAckFiveSucc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (HeightBounds13.pow_sixteen_mul_pow_five_le hSix (Nat.succ_pos _)) _)))
  have hfin : {W | F.Optimal2 (siegelProof g) (F.coordForm (thetaConstantAtLevel M)) (IsSpecialSet (diagonal_equalizer_stable g M)) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (M ^ (2 * g) + 1) ^ (M ^ (2 * g) + 3) + 1)
    have := hBound s fun W hW => h1 hW
    omega
  obtain ⟨-, -, hidx, -, hTransform, hinv, -, -⟩ := f.hSecondAux2 g M 𝒯 hl
  have hq := fun W' => FixedField.exists_optimal_lift_of_saturated (a := fun (γ : SubFamily g) τ => act2 γ.1 τ) (W' := W') (f.dimEq2 g M 𝒯 hl Γ hΓ) f.hNSucc hno
    (fun τ hτ => ⟨arithmetic_action_one3 f.hLTwo τ, fun γ _ => ⟨arithmeticAction_mem_of_terms f.hLTwo γ hτ, fun δ _ => arithmetic_action_mul3 f.hLTwo δ γ hτ⟩⟩)
    (fun W hW => ⟨translates_finite f.hLTwo hidx hinv Γ hW, fun γ _ => hTransform γ W hW⟩)
    (fun S hS γ _ => (f.reduction_spec g M 𝒯 hl).2.1 S hS γ) (special_iff_exists_level_special f.hLTwo hl hΓ)
    (f.hDyadicTheta _ _ _ _ _ _ _ _ _ hMinConjHeight hHomogeneousSpan).1 hV
  have hsub : {W | Optimal2 (forms2 Γ) Γ V W} ⊆ orbitSet Γ '' {W | F.Optimal2 (siegelProof g) (F.coordForm (thetaConstantAtLevel M)) (IsSpecialSet (diagonal_equalizer_stable g M)) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, le_trans (Nat.cast_le.2 ?_) hω, fun W' hW' => ⟨fun j => ?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (hBound _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (CoordinateFamily g)), ∀ W, W ∈ s ↔ F.Optimal2 (siegelProof g) (F.coordForm (thetaConstantAtLevel M)) (IsSpecialSet (diagonal_equalizer_stable g M)) V W ∧
        F.dim (siegelProof g) (F.coordForm (thetaConstantAtLevel M)) W = dim (forms2 Γ) W' :=
      ⟨hfin.toFinset.filter fun W => F.dim (siegelProof g) (F.coordForm (thetaConstantAtLevel M)) W = dim (forms2 Γ) W', fun W =>
        Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose! P p1 p2 hStep16 using fun W hW =>
      (negStep.optimal_relations_and_special_bound f hMinConjHeight hHomogeneousSpan hz hζ hK' hDelta hbPos hX' (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
    choose! k k1_2 k2 using fun W hW => (p2 W hW).1
    refine ⟨_, ∏ W ∈ s, P W, hω, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, ?_, IsHomogeneous.prod s P k k2⟩,
      PrimeFiltrationFamily.coeff_prod_mem (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
    · rw [hcard] at k1_2
      exact (Finset.sum_le_card_nsmul _ _ _ k1_2).trans (Nat.mul_le_mul_right _ (hBound s fun W hW => ((hs W).1 hW).1))
    · obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (hStep16 W ((hs W).2 ⟨h1, h3⟩) τ h2)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, hNSpec⟩ := (negStep.optimal_relations_and_special_bound f hMinConjHeight hHomogeneousSpan hz hζ hK' hDelta hbPos hX' (hO 1 one_pos) hIndexCardLe h1 rfl).2
    refine ⟨_, h3 _ h4, complexity_bound_of_orbit_count f hl hΓ (fun τ hτ => (hParam τ hτ).imp fun _ => hFiltrationMono _) hS hNSpec ?_⟩
    exact_mod_cast (HeightBounds13.bound_mul_sq_le_pow hbPos hK'.scaled_adjoint_product_nonneg (Nat.succ_pos _) hLeMul hTripleDiffZero hTagCapacity h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (HeightBounds13.pow_sixteen_mul_pow_five_le hSix (Nat.succ_pos _))) _)

end GrowthBounds
