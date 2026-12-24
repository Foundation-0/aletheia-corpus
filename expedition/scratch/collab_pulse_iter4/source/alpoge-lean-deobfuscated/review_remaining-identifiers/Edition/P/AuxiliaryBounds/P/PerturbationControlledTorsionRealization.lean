/- Reading edition
Uses a profile perturbation bound to obtain a uniform exponent for a torsion realization
estimate involving transvections and a weighted vanishing sum.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldFactorizationScales
public import P.AuxiliaryBounds.G.GaloisLiftedProfilesAndHouse
public import P.AuxiliaryBounds.W.WeightedRowMixturesInFixedPolar
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.F.FlatSubconeBoxSums
public import P.AuxiliaryBounds.I.IndependenceOfCoordinateFamilies
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

theorem torsion_bound_of_profile_perturbation (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : ProfilePerturbationBound L) :
    ∃ cS : ℕ, ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (component2 : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → RectangleRepresentation g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.VanishingWeights sc component2 (q α) (S α).toBoundedStep) (p : Place2 L) (s : σ → ℝ)
    (ST : FactorizationScaleData w sc g component2 S hi q J p s cS),
    (∀ α, (S α).ImportedBelow (hi α)) → (∀ α i, (S α).f i ≤ sc.n) → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    (Fintype.card σ : ℝ) ≤ sc.T → (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T →
      NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (U : ∀ α, SampleDomain → ResidueVector w.D (ST.hU2 α)) (values4 : ∀ α, SampleDomain → ResidueVector w.D (ST.D α * ST.h ^ 2)),
      Uniform2 (fun ω α => (U α ω, values4 α ω)) →
      dist ((w.stageFactor p).nu2 (w.weightedVanishingSum ST.frameData5 (fun α => (s α).toNNReal) U ⊞₂
          w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal) values4))
        ((w.stageFactor p).nu2 (w.weightedVanishingSum ST.frameData5 (fun α => (s α).toNNReal)
            (fun α => w.shiftByIntegralVector component2 (U α) fun o => -(π * w.galoisIntegerLift component2 (values4 α) o)) ⊞₂
          w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal) values4)) ≤
        Fintype.card σ * g.β / sc.T ^ 3 := by
  obtain ⟨c, hc⟩ := exists_stage_dist_bound L hS
  refine ⟨c, ?_⟩
  intro w sc g component2 σ _ _ S hi q _ J p s ST hSTSpec hf hPLe hcard hs π hPiNeZero hPiCond hPiHouseLe hπi U values4 hU
  obtain ⟨hOmegaSpec, hn', hLoSpec, hY', hT'⟩ := ST.hParamsEq2
  have hEst : w.HasBalancedWitness c ST.sc' g := ST.hGood6
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT2 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hTLeTCube : sc.T ≤ sc.T ^ 3 := by
    have h3 : 0 ≤ sc.T * (sc.T - 1) * (sc.T + 1) :=
      mul_nonneg (mul_nonneg hTPos.le (by linarith)) (by linarith)
    nlinarith [h3]
  have hOneLeTPrime : (1 : ℝ) ≤ ST.sc'.T := by rw [hT']; linarith
  have hβ : 0 < g.β := by
    obtain ⟨-, -, hLowerBound, -⟩ := hEst.1.2
    exact lt_of_lt_of_le (pow_pos (by linarith) _) hLowerBound
  have hBetaTPrimePos : 0 < g.β * ST.sc'.T := mul_pos hβ (by linarith)
  have hPLeTPrime : ((p.1.P : ℕ) : ℝ) ≤ ST.sc'.T := by rw [hT']; exact hPLe.trans hTLeTCube
  have hPiHouseLeTPrime : NumberField.house (π : L) ≤ ST.sc'.T := by rw [hT']; exact hPiHouseLe.trans hTLeTCube
  have hPiInvHouseLeTPrime : NumberField.house ((π : L)⁻¹) ≤ ST.sc'.T := by rw [hT']; exact hπi.trans hTLeTCube
  have hIn : w.Support2 ST.sc'.ω := hEst.2.2.1.2.1
  have hPowTenLeTCube : w.supportedSet ^ 10 ≤ sc.T ^ 3 := by rw [← hT']; exact hEst.2.2.2
  have hd : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hOneLeVal : (1 : ℝ) ≤ w.supportedSet := hOneLeCardD.trans hd
  have hValLeT : w.supportedSet ≤ sc.T := by
    by_contra h
    push_neg at h
    have h1 : sc.T ^ 10 < w.supportedSet ^ 10 := pow_lt_pow_left₀ h hTPos.le (by norm_num)
    have h2 : sc.T ^ 3 ≤ sc.T ^ 10 := pow_le_pow_right₀ hOneLeT2 (by norm_num)
    linarith
  have hValPowFourLeTSq : w.supportedSet ^ 4 ≤ sc.T ^ 2 := by
    by_contra h
    push_neg at h
    have h1 : (sc.T ^ 2) ^ 5 < (w.supportedSet ^ 4) ^ 5 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    have h2 : (w.supportedSet ^ 10) ^ 2 ≤ (sc.T ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hPowTenLeTCube 2
    have h3 : sc.T ^ 6 ≤ sc.T ^ 10 := pow_le_pow_right₀ hOneLeT2 (by norm_num)
    rw [← pow_mul, ← pow_mul] at h1 h2
    norm_num at h1 h2
    linarith
  have hCardProdLeTPrime : (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ ST.sc'.T := by
    rw [hT']
    have h1 : (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ sc.T * (3 * sc.T) :=
      mul_le_mul (hd.trans hValLeT) (by linarith) (by positivity) hTPos.le
    nlinarith
  have hCoeffBound2 : ∀ α, 4 * (Fintype.card w.D : ℝ) * w.supportedSet ^ 3 * NumberField.house (π : L) *
      ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ST.sc'.τ * ST.hU2 α := by
    intro α
    have hPiHouseNonneg : 0 ≤ NumberField.house (π : L) := NumberField.house_nonneg _
    have a1 : (Fintype.card w.D : ℝ) * w.supportedSet ^ 3 ≤ w.supportedSet ^ 4 := by
      calc (Fintype.card w.D : ℝ) * w.supportedSet ^ 3 ≤ w.supportedSet * w.supportedSet ^ 3 :=
            mul_le_mul_of_nonneg_right hd (by positivity)
        _ = w.supportedSet ^ 4 := by ring
    have hk : (Fintype.card w.D : ℝ) * w.supportedSet ^ 3 * NumberField.house (π : L) ≤ sc.T ^ 3 := by
      calc (Fintype.card w.D : ℝ) * w.supportedSet ^ 3 * NumberField.house (π : L) ≤ sc.T ^ 2 * sc.T :=
            mul_le_mul (a1.trans hValPowFourLeTSq) hPiHouseLe hPiHouseNonneg (by positivity)
        _ = sc.T ^ 3 := by ring
    have hDhSqNonneg : (0 : ℝ) ≤ ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc 4 * (Fintype.card w.D : ℝ) * w.supportedSet ^ 3 * NumberField.house (π : L) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ)
        = 4 * ((Fintype.card w.D : ℝ) * w.supportedSet ^ 3 * NumberField.house (π : L)) *
          ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by ring
      _ ≤ 4 * sc.T ^ 3 * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by gcongr
      _ ≤ ST.sc'.τ * ST.hU2 α := ST.hSizeLe11 α
  have hf' : ∀ α i, (S α).f i ≤ ST.sc'.n := by rw [hn']; exact hf
  have hs' : ∀ α, s α = 0 ∨ g.β / ST.sc'.T ≤ s α ∧ s α ≤ g.β * ST.sc'.T := by
    intro α
    rcases hs α with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      rw [hT']
      exact ⟨le_trans (div_le_div_of_nonneg_left hβ.le hTPos hTLeTCube) h1,
        h2.trans (mul_le_mul_of_nonneg_left hTLeTCube hβ.le)⟩
  obtain ⟨copyMap, hCopyMapEq⟩ : ∃ copyMap : Finset σ → ∀ α, SampleDomain → ResidueVector w.D (ST.hU2 α), copyMap = fun A α =>
      if α ∈ A then w.shiftByIntegralVector component2 (U α) (fun o => -(π * w.galoisIntegerLift component2 (values4 α) o)) else U α := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset σ → σ ⊕ σ → SampleDomain → 𝓞 L,
      V = fun A k => k.elim (fun α => w.galoisIntegerLift 1 (copyMap A α)) (fun α => w.galoisIntegerLift 1 (values4 α)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Finset σ → w.W.M.F, x = fun A => coneSum Finset.univ fun k : σ ⊕ σ => k.elim
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.frameData5 α).Y (copyMap A α))
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.excluded α).Y (values4 α)) := ⟨_, rfl⟩
  have hPairNondeg : ∀ A : Finset σ, Uniform2 (fun ω α => (copyMap A α ω, values4 α ω)) := by
    intro A
    let e : (∀ α, ResidueVector w.D (ST.hU2 α) × ResidueVector w.D (ST.D α * ST.h ^ 2)) ≃
        (∀ α, ResidueVector w.D (ST.hU2 α) × ResidueVector w.D (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t α => (if α ∈ A then shiftByElement (w.galoisConjugateBasis component2) (t α).1 (-(π * lift2 (w.galoisConjugateBasis component2) (t α).2))
            else (t α).1, (t α).2)
        invFun := fun t α => (if α ∈ A then (t α).1 - coordReduce (w.galoisConjugateBasis component2) (ST.hU2 α) (-(π * lift2 (w.galoisConjugateBasis component2) (t α).2))
            else (t α).1, (t α).2)
        left_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h, shiftByElement]
        right_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h, shiftByElement] }
    have h := Locality.nondegenerate_comp_equiv hU e
    convert h using 2 with ω
    funext α
    by_cases hα : α ∈ A <;> simp [hCopyMapEq, e, hα, Setup2.shiftByIntegralVector, Setup2.galoisIntegerLift]
  have hCompNondegIndep : ∀ A α, Uniform2 (copyMap A α) ∧ Uniform2 (values4 α) ∧ Indep (copyMap A α) (values4 α) := fun A α =>
    nondegenerate_pair_iff.1 ((nondegenerate_family_iff.1 (hPairNondeg A)).1 α)
  have hShiftedProp : ∀ A, w.IsGoodCombinedPoint ST.sc' (singleConjugateProfile component2 fun k : σ ⊕ σ => k.elim
      (fun α => scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * ST.sc'.T) 0)
      (fun α => scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * ST.sc'.T) 1)) (V A) (x A) := by
    intro A
    rw [hV, hx]
    exact ST.hTransfer22 (copyMap A) values4 (fun α => (hCompNondegIndep A α).1) (fun α => (hCompNondegIndep A α).2.1)
  have hExistsModMap : ∀ A : Finset σ, ∀ P' ∈ ST.sc'.ω.S, ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P' : ℕ) ^ ST.sc'.n),
      w.conjugatesNearResidues P' ST.sc'.n (ST.sc'.τ / 4) E (V A) := by
    intro A P' hP'
    let sizeFn : σ ⊕ σ → ℕ := fun k => k.elim ST.hU2 (fun α => ST.D α * ST.h ^ 2)
    haveI hNeZeroK : ∀ k, NeZero (sizeFn k) := fun k => by
      cases k with
      | inl α => exact ST.hNeZero23 α
      | inr α => exact ST.hNeZeroProd α
    let X : (k : σ ⊕ σ) → SampleDomain → ResidueVector w.D (sizeFn k) := fun k => match k with
      | .inl α => copyMap A α
      | .inr α => values4 α
    let e : (∀ α, ResidueVector w.D (ST.hU2 α) × ResidueVector w.D (ST.D α * ST.h ^ 2)) ≃ (∀ k, ResidueVector w.D (sizeFn k)) :=
      { toFun := fun t k => match k with
          | .inl α => (t α).1
          | .inr α => (t α).2
        invFun := fun u α => (u (.inl α), u (.inr α))
        left_inv := fun t => rfl
        right_inv := fun u => by
          funext k
          cases k <;> rfl }
    have hX : Uniform2 fun ω k => X k ω := by
      have h := Locality.nondegenerate_comp_equiv (hPairNondeg A) e
      convert h using 2 with ω
      funext k
      cases k <;> rfl
    have hPPrimeMem : P' ∈ w.SubFamily := hIn (Finset.mem_coe.2 hP')
    have hPPrimeLeY : (P' : ℝ) ≤ ST.sc'.Y := (ST.sc'.bounded2 P' hP').2
    have hP2 : (2 : ℝ) ≤ (P' : ℝ) := by exact_mod_cast P'.2.two_le
    have hYPrimePos : 0 < ST.sc'.Y := by linarith
    have hPPrimePowLeYPow : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ ST.sc'.Y ^ ST.sc'.n := by
      push_cast
      exact pow_le_pow_left₀ (by linarith) hPPrimeLeY _
    have hτ1 : ST.sc'.τ ≤ 1 := by
      refine ST.τ''.2.2.2.trans ?_
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT2)
    have hTauPrimePos : 0 < ST.sc'.τ := ST.sc'.eps_pos
    have hYPowLeTauSize : ∀ k, 4 * (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n ≤ ST.sc'.τ * (sizeFn k : ℝ) := by
      intro k
      cases k with
      | inl α =>
        have h1 := ST.hYPowLe2 α
        have h2 := ST.hSizeMulLe α
        have h3 : ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (ST.hU2 α : ℝ) :=
          le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hOneLeTPrime)) h2
        exact h1.trans (mul_le_mul_of_nonneg_left h3 hTauPrimePos.le)
      | inr α => exact ST.hYPowLe2 α
    set B : ℝ := 4 * (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n / ST.sc'.τ with hSumEq17
    have hB0 : 0 < B := by positivity
    have hYPowLeB : ST.sc'.Y ^ ST.sc'.n ≤ B := by
      rw [hSumEq17, le_div_iff₀ hTauPrimePos]
      have hYPowNonneg : 0 ≤ ST.sc'.Y ^ ST.sc'.n := by positivity
      nlinarith
    have hPQ : (P' : ℕ) ^ ST.sc'.n ≤ ⌈B⌉₊ := by
      have : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ (⌈B⌉₊ : ℝ) := (hPPrimePowLeYPow.trans hYPowLeB).trans (Nat.le_ceil _)
      exact_mod_cast this
    have hQ : ∀ k, ⌈B⌉₊ ≤ sizeFn k := fun k =>
      Nat.ceil_le.2 ((div_le_iff₀ hTauPrimePos).2 (by linarith [hYPowLeTauSize k]))
    obtain ⟨E, hE⟩ := w.exists_conjugates_near_residues hPPrimeMem ST.sc'.n ⌈B⌉₊ hPQ hQ X hX
    have hBLeCeilB : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil _
    have hCeilBPos : (0 : ℝ) < (⌈B⌉₊ : ℝ) := hB0.trans_le hBLeCeilB
    have hCardPowDivLeTau : (Fintype.card w.D : ℝ) * ((P' : ℕ) ^ ST.sc'.n : ℕ) / (⌈B⌉₊ : ℝ) ≤ ST.sc'.τ / 4 := by
      rw [div_le_iff₀ hCeilBPos]
      have hBe : ST.sc'.τ / 4 * B = (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n := by
        rw [hSumEq17]; field_simp
      calc (Fintype.card w.D : ℝ) * ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n := mul_le_mul_of_nonneg_left hPPrimePowLeYPow (by positivity)
        _ = ST.sc'.τ / 4 * B := hBe.symm
        _ ≤ ST.sc'.τ / 4 * (⌈B⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hBLeCeilB (by positivity)
    unfold Setup2.conjugatesNearResidues at hE ⊢
    refine ⟨E, hE.1, fun k τ' => ?_⟩
    have hVEq : V A k = w.galoisIntegerLift 1 (X k) := by rw [hV]; cases k <;> rfl
    rw [hVEq]
    exact (hE.2 k τ').trans hCardPowDivLeTau
  have key := hc w ST.sc' g hEst component2 p hPLeTPrime π hPiNeZero hPiCond hPiHouseLeTPrime hPiInvHouseLeTPrime σ hCardProdLeTPrime S hi hSTSpec hf' s hs' ST.hU2
    (fun α => ST.D α * ST.h ^ 2) ST.hSizeLower7 ST.hSizeMulLe hCoeffBound2 ST.hLogSumLe4 U values4 hU V
    (fun A α => by
      rw [hV, hCopyMapEq]
      simp only [Sum.elim_inl]
      split_ifs <;> rfl)
    (fun A α => by rw [hV]; rfl) hExistsModMap x hShiftedProp
  haveI : w.W.IsDense := w.toLocalExpansionData.toExt.isDense
  have hSmulInPolar : ∀ (t : ℝ≥0) (y : w.W.M.F), InFixedPolar y → InFixedPolar (t • y) := fun t y hy =>
    (w.toLocalExpansionData.toExt.polar_weighted_box).2.2 t y hy
  have hsplit : ∀ A, (g.β * ST.sc'.T).toNNReal • x A =
      w.weightedVanishingSum ST.frameData5 (fun α => (s α).toNNReal) (copyMap A) ⊞₂ w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal) values4 := by
    intro A
    have hI := mutually_indep_split_pairs (Z := copyMap A) (Z' := values4) (nondegenerate_family_iff.1 (hPairNondeg A)).2 fun α => (hCompNondegIndep A α).2.2
    obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep (W := w.W) hI
      (x := fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.frameData5 α).Y (copyMap A α))
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.excluded α).Y (values4 α))) fun k => by
      cases k with
      | inl α =>
        have hu := (hCompNondegIndep A α).1
        simp only [Sum.elim_inl]
        exact ⟨hSmulInPolar _ _ ((ST.frameData5 α).outputNode _ hu), (stabilizer_fixed_closed_subcone (X := w.W.M.F) (copyMap A α)).1.smul _ _ ((ST.frameData5 α).fix _ hu)⟩
      | inr α =>
        have hu := (hCompNondegIndep A α).2.1
        simp only [Sum.elim_inr]
        exact ⟨hSmulInPolar _ _ ((ST.excluded α).outputNode _ hu), (stabilizer_fixed_closed_subcone (X := w.W.M.F) (values4 α)).1.smul _ _ ((ST.excluded α).fix _ hu)⟩
    have hMulDivToNNReal : ∀ α, (g.β * ST.sc'.T).toNNReal * (s α / (g.β * ST.sc'.T)).toNNReal = (s α).toNNReal := by
      intro α
      rw [← Real.toNNReal_mul hBetaTPrimePos.le, mul_div_cancel₀ _ hBetaTPrimePos.ne']
    rw [hx]
    simp only []
    rw [boxSum_univ_sum_split hK hmem, smul_box, smul_box_sum, smul_box_sum]
    simp only [Setup2.weightedVanishingSum, Sum.elim_inl, Sum.elim_inr, smul_smul, hMulDivToNNReal]
  have e0 : copyMap ∅ = U := by
    funext α
    simp [hCopyMapEq]
  have e1 : copyMap Finset.univ = fun α => w.shiftByIntegralVector component2 (U α) fun o => -(π * w.galoisIntegerLift component2 (values4 α) o) := by
    funext α
    simp [hCopyMapEq]
  rw [hsplit, hsplit, e0, e1] at key
  refine key.trans (le_of_eq ?_)
  rw [hT']
  ring

end ZeroEstimates.Field.Quantitative2
