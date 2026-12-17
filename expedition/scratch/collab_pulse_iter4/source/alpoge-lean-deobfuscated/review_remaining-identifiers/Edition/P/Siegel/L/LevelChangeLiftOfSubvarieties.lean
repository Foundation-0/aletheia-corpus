/- Reading edition
Uses basic properties of the arithmetic group action and saturation under level subgroups
to lift a closed subset at level M to a finer level M′. The lift keeps the same dimension
and log-determinant defect.
-/

import Mathlib
import P.AdditionalResults.U.UnlikelyIntersectionStatements
import P.Siegel.G.GroupClosedSetsViaThetaForms
import P.Siegel.A.ArithmeticQuotientIrreducibleLifts
import P.Siegel.R.ReductionAndMetricComparisonStatements
set_option autoImplicit false

open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace Siegel2.AnalyticInputs2

variable {g : ℕ}

private theorem castRat_mul (A B : MatrixFamily g ℤ) : intToRat (A * B) = intToRat A * intToRat B := by
  simpa [intToRat] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

private theorem action_one5 (hL2 : GramDeterminantBounds) (τ : CoordinateFamily g) : act2 (1 : SubFamily g).1 τ = τ := by
  rw [(hL2 g).1, show intToRat ((1 : SubFamily g) : MatrixFamily g ℤ) = 1 by simp [intToRat]]
  exact ((hL2 g).2.2.1 τ).1

private theorem action_mem (hL2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 γ.1 τ ∈ siegelProof g := by
  obtain ⟨hq, hDeg16, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (hDeg16 γ).1).2 τ hτ).1

private theorem action_mul8 (hL2 : GramDeterminantBounds) (δ γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (δ * γ).1 τ = act2 δ.1 (act2 γ.1 τ) := by
  obtain ⟨hq, hDeg16, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, castRat_mul]
  exact ((hα _ (hDeg16 γ).1).2 τ hτ).2.2 _ (hDeg16 δ).1

private theorem action_neg4 (hL2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (-γ.1) τ = act2 γ.1 τ := by
  obtain ⟨hq, hDeg16, h1, hα⟩ := hL2 g
  have hm : (-1 : MatrixFamily g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : intToRat (-γ.1) = -1 * intToRat γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (hDeg16 γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

private theorem saturation_saturation_sub (hL2 : GramDeterminantBounds) {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hl : GradingRep g M 𝒯)
    {Γ : Subgroup (SubFamily g)} (hΓ : diagonal_equalizer_stable g M ≤ Γ) {D : Set (CoordinateFamily g)} (hD : D ⊆ siegelProof g) :
    orbitSet Γ (orbitSet (diagonal_equalizer_stable g M) D) = orbitSet Γ D := by
  ext
  constructor
  · rintro ⟨γ, hγ, _, ⟨δ, hδ, τ, hτ, rfl⟩, rfl⟩
    exact ⟨γ * δ, mul_mem hγ (hΓ hδ), τ, hτ, (action_mul8 hL2 γ δ (hD hτ)).symm⟩
  · rintro ⟨γ, hγ, τ, hτ, rfl⟩
    exact ⟨γ, hγ, τ, ⟨1, one_mem _, τ, hτ, (action_one5 hL2 τ).symm⟩, rfl⟩

private theorem finite_orbit_images (hL2 : GramDeterminantBounds) {M : ℕ} (hst : (diagonal_equalizer_stable g M).FiniteIndex)
    (hinv : ∀ W, Closed2 (thetaForms M) W → orbitSet (diagonal_equalizer_stable g M) W = W) (Γ : Subgroup (SubFamily g))
    {W : Set (CoordinateFamily g)} (hW : Closed2 (thetaForms M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => act2 γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ siegelProof g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ diagonal_equalizer_stable g M, (fun τ => act2 s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ diagonal_equalizer_stable g M, (fun τ => act2 s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨act2 (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show act2 s.1 (act2 (s⁻¹).1 τ) = τ
    rw [← action_mul8 hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, action_one5 hL2]
  have := hst
  refine (Set.finite_range fun q : SubFamily g ⧸ diagonal_equalizer_stable g M => (fun τ => act2 q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (diagonal_equalizer_stable g M) γ
  refine ⟨(γ : SubFamily g ⧸ diagonal_equalizer_stable g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => action_mul8 hL2 γ s (hWs hτ)

private theorem heightLeftTail_iff_exists_saturation (hL2 : GramDeterminantBounds) {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))}
    (hl : GradingRep g M 𝒯) {Γ : Subgroup (SubFamily g)} (hΓ : diagonal_equalizer_stable g M ≤ Γ) (S' : Set (CoordinateFamily g)) :
    IsSpecialSet Γ S' ↔ ∃ S, IsSpecialSet (diagonal_equalizer_stable g M) S ∧ S' = F.hom_isSaturated (fun (γ : SubFamily g) τ => act2 γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, domain2 𝔥 ⊆ siegelProof g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, hNonzero, rfl⟩
    exact ⟨orbitSet (diagonal_equalizer_stable g M) (domain2 𝔥), ⟨𝔥, hNonzero, rfl⟩, (saturation_saturation_sub hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, hNonzero, rfl⟩, rfl⟩
    exact ⟨𝔥, hNonzero, saturation_saturation_sub hL2 hl hΓ (hdom 𝔥)⟩

open GrowthBounds GrowthBounds.U in
theorem exists_lift_to_finer_level (x : GrowthBounds.IsTrivialOn) (hTangentLift3 : ReductionTheoryFacts) (exceptionRateNNReal : ThetaBoundAboveImaginaryFloor) (hZeroLocusClosed : BoundedThetaFormZeroLocusClosed) (nm : integralFractionGeneratorBounds) (int : AlgebraicRelationProperty) {M M' : ℕ} (l : logT g M)
    (l' : logT g M') (d : M ∣ M') {W V' : Set (CoordinateFamily g)} (hW : Sub M W) (hV : Closed2 (thetaForms M') V' ∨ V' = W)
    (h : W ⊆ orbitSet (diagonal_equalizer_stable g M) V') : ∃ W', Sub M' W' ∧ W' ⊆ V' ∧ orbitSet (diagonal_equalizer_stable g M) W' = W ∧ complexDimension2 M' W' = complexDimension2 M W ∧
      logDetDefect M' W' = logDetDefect M W := by
  obtain ⟨a1, -, -, -, -, a2, -⟩ := x.hSecondAux2 g M _ l.1
  obtain ⟨hScaledNOneLe, -, hMulNOneLeTagCapacity, -, hFirstIndexCardLe, hFirstCostLeSize, -⟩ := x.hSecondAux2 g M' _ l'.1
  choose ι hι using (int g M M' l'.1.1 (dvd_trans (by norm_num) l.1.2.1) d).1
  have le : diagonal_equalizer_stable g M' ≤ diagonal_equalizer_stable g M := fun γ hγ => (a1 γ).2 fun τ hτ => ((hScaledNOneLe γ).1 hγ τ hτ).imp fun s hs =>
    ⟨hs.1, funext fun c => by rw [hι, hs.2, Pi.smul_apply, Pi.smul_apply, hι]⟩
  have st := Siegel2.AnalyticInputs2.closed_iff_level_closed_invariant x.hLTwo x.hSecondAux2 x.hBinaryInput hTangentLift3 exceptionRateNNReal hZeroLocusClosed nm g
  have m := x.bounded8 g M' _ l'.1
  exact F.exists_irreducible_lift_dim_defect (a := fun (γ : SubFamily g) τ => act2 γ.1 τ) x.hNSucc (x.hFieldInput _ _ _ _ _ m).1
    (fun τ hτ => ⟨action_one5 x.hLTwo τ, fun γ _ => ⟨action_mem x.hLTwo γ hτ, fun δ _ => action_mul8 x.hLTwo δ γ hτ⟩⟩)
    (fun W hW => ⟨finite_orbit_images x.hLTwo hMulNOneLeTagCapacity hFirstCostLeSize _ hW, fun γ _ => hFirstIndexCardLe γ W hW⟩)
    (fun W => ((and_iff_left_of_imp (a2 W)).symm.trans (st M _ l.1 _ le_rfl W).symm).trans (st M' _ l'.1 _ le W))
    (fun S hS γ _ => (x.reduction_spec g M' _ l'.1).2.1 S hS γ) (heightLeftTail_iff_exists_saturation x.hLTwo l'.1 le)
    (x.hDyadicTheta _ _ _ _ _ _ _ _ _ m (x.hSiegelLift g M' _ l'.1 l'.2)).1 hW hV h

open GrowthBounds GrowthBounds.U in
theorem _root_.GrowthBounds.U.uniformGeneralTypeBound.of_dist_le2 (x : GrowthBounds.IsTrivialOn) (hTangentLift3 : ReductionTheoryFacts) (exceptionRateNNReal : ThetaBoundAboveImaginaryFloor) (hZeroLocusClosed : BoundedThetaFormZeroLocusClosed) (nm : integralFractionGeneratorBounds) : RegularityToGeneralType :=
  fun int g M _ V l l' d hV => (exists_lift_to_finer_level x hTangentLift3 exceptionRateNNReal hZeroLocusClosed nm int l l' d hV (.inr rfl)
    ((x.hSecondAux2 g M _ l.1).2.2.2.2.2.1 V hV.1).ge).imp fun _ h => ⟨h.1, h.2.2⟩

end Siegel2.AnalyticInputs2
