/- Reading edition
Combines a Gram pairing transfer estimate with determination of recursive chain variables
to derive a lower bound for the stage pairing of an affine approximation.
-/

module
public import P.AuxiliaryBounds.C.ChainInitialAndTailApproximation
public import P.AuxiliaryBounds.L.LevelDataTransferEstimates
import P.AuxiliaryBounds.L.LocalExpansionDegreeBounds
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_transfer_lower_bound (w : Setup2 L) (p : Place2 L) {Γ : Type} [Fintype Γ] [Nonempty Γ] {V Y' : SampleDomain → Γ}
    (hV : Loc V) (hY : Loc Y') (γ : RenamingGroup) (pB basePoint8 J₀ : w.W.M.F) (β : ℝ≥0) {T τ distBound epsAux2 K : ℝ}
    (hτ : prob (fun o => rename2 γ V o ≠ Y' o) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log 2 + Real.log (Fintype.card Γ) ≤ T)
    (hIndexJ : (β : ℝ) * pairing2 (partitionValue w.W V) J₀ - K ≤ pairing2 (partitionValue w.W V) (β • pB))
    (hEventually17 : dist ((w.stageFactor p).nu2 (β • pB)) ((w.stageFactor p).nu2 (β • basePoint8)) ≤ distBound)
    (hshift : dist ((w.stageFactor p).nu2 (β • (γ • basePoint8))) ((w.stageFactor p).nu2 (β • basePoint8)) ≤ epsAux2) :
    (β : ℝ) * pairing2 (partitionValue w.W V) J₀ - (K + √T * (distBound + epsAux2) + 2 * entropyScale τ T * (β * norm2 basePoint8)) ≤
      (w.stageFactor p).b (partitionValue w.W Y') ((w.stageFactor p).nu2 (β • basePoint8)) := by
  have hm : AuxiliaryTheory.mass2 (w.W.M.Sub Unit) = 1 := FiniteRankModel.lattice_unitDim_eq.trans w.W.mass
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hPartitionComponentZero : ∀ {Z : SampleDomain → Γ}, Loc Z → (partitionValue w.W Z).mean2 = 0 := fun hDataZ => (w.W.degree_norm_embed (partitionPath_isAdapted hDataZ)).1
  have hPartitionNormLeSqrtT : ∀ {Z : SampleDomain → Γ}, Loc Z → norm2 (partitionValue w.W Z).center2 ≤ √T := by
    intro Z hDataZ
    have h1 : norm2 (partitionValue w.W Z).center2 ^ 2 = H Z := by rw [Filtration2.normOf_truncation_sq hm, hPartitionComponentZero hDataZ, normFromZero_partitionElement_sq hDataZ]; ring
    have h2 := ZeroEstimates.LevelData.entropy_le_log_card3 hDataZ
    rw [← Real.sqrt_sq (normOf_nonneg _)]
    exact Real.sqrt_le_sqrt (by rw [h1]; linarith)
  have hv1 : (w.stageFactor p).volume3 ((w.stageFactor p).nu2 (β • pB)) = 0 := ((w.stageFactor p).center_properties (β • pB) 0).2.1
  have hNuBetaComponentZero : (w.stageFactor p).volume3 ((w.stageFactor p).nu2 (β • basePoint8)) = 0 := ((w.stageFactor p).center_properties (β • basePoint8) 0).2.1
  have hNuBetaGammaComponentZero : (w.stageFactor p).volume3 ((w.stageFactor p).nu2 (β • (γ • basePoint8))) = 0 :=
    ((w.stageFactor p).center_properties (β • (γ • basePoint8)) 0).2.1
  have s2 : pairing2 (partitionValue w.W V) (β • pB) ≤ (w.stageFactor p).b (partitionValue w.W V) ((w.stageFactor p).nu2 (β • pB)) := by
    have h := ((w.stageFactor p).inner_le_busemann (partitionValue w.W V) (β • pB)).1
    rw [Filtration2.inner_truncation hm, hPartitionComponentZero hV, zero_mul, sub_zero] at h
    exact h
  have hPairingBetaPBLe : (w.stageFactor p).b (partitionValue w.W V) ((w.stageFactor p).nu2 (β • pB)) ≤
      (w.stageFactor p).b (partitionValue w.W V) ((w.stageFactor p).nu2 (β • basePoint8)) + √T * distBound := by
    have h := ZeroEstimates.LevelData.abs_b_sub_le_dist_points (w.stageFactor p) (partitionValue w.W V) hv1 hNuBetaComponentZero
    have h' : norm2 (partitionValue w.W V).center2 * dist ((w.stageFactor p).nu2 (β • pB)) ((w.stageFactor p).nu2 (β • basePoint8)) ≤ √T * distBound :=
      mul_le_mul (hPartitionNormLeSqrtT hV) hEventually17 dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.stageFactor p).b (partitionValue w.W V) ((w.stageFactor p).nu2 (β • pB)) -
      (w.stageFactor p).b (partitionValue w.W V) ((w.stageFactor p).nu2 (β • basePoint8)))]
  have hPairingBetaEq : (w.stageFactor p).b (partitionValue w.W V) ((w.stageFactor p).nu2 (β • basePoint8)) =
      (w.stageFactor p).b (partitionValue w.W (rename2 γ V)) ((w.stageFactor p).nu2 (β • (γ • basePoint8))) := by
    have e2 : w.W.modularAction γ (partitionValue w.W V) = partitionValue w.W (rename2 γ V) := by rw [← EquivariantModel.smul_eq_actOn]; exact smul_partitionElement γ hV
    have hGammaActionNuEq : (w.localAction p).actOnChains γ ((w.stageFactor p).nu2 (β • basePoint8)) = (w.stageFactor p).nu2 (β • (γ • basePoint8)) := by
      rw [← w.toLocalExpansionData.nu_action p γ, w.W.actOn_smul, ← EquivariantModel.smul_eq_actOn]
    rw [← w.toLocalExpansionData.pairing_action_invariant p γ (partitionValue w.W V), e2, hGammaActionNuEq]
  have hTransformedPairingGammaLe : (w.stageFactor p).b (partitionValue w.W (rename2 γ V)) ((w.stageFactor p).nu2 (β • (γ • basePoint8))) ≤
      (w.stageFactor p).b (partitionValue w.W (rename2 γ V)) ((w.stageFactor p).nu2 (β • basePoint8)) + √T * epsAux2 := by
    have h := ZeroEstimates.LevelData.abs_b_sub_le_dist_points (w.stageFactor p) (partitionValue w.W (rename2 γ V)) hNuBetaGammaComponentZero hNuBetaComponentZero
    have h' : norm2 (partitionValue w.W (rename2 γ V)).center2 * dist ((w.stageFactor p).nu2 (β • (γ • basePoint8))) ((w.stageFactor p).nu2 (β • basePoint8)) ≤
        √T * epsAux2 := mul_le_mul (hPartitionNormLeSqrtT (hV.rename2 γ)) hshift dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.stageFactor p).b (partitionValue w.W (rename2 γ V)) ((w.stageFactor p).nu2 (β • (γ • basePoint8))) -
      (w.stageFactor p).b (partitionValue w.W (rename2 γ V)) ((w.stageFactor p).nu2 (β • basePoint8)))]
  have hTransformedPairingLe : (w.stageFactor p).b (partitionValue w.W (rename2 γ V)) ((w.stageFactor p).nu2 (β • basePoint8)) ≤
      (w.stageFactor p).b (partitionValue w.W Y') ((w.stageFactor p).nu2 (β • basePoint8)) + 2 * entropyScale τ T * (β * norm2 basePoint8) := by
    have h := ZeroEstimates.LevelData.abs_b_sub_le_dist_centered (w.stageFactor p) (partitionValue w.W (rename2 γ V)) (partitionValue w.W Y') hNuBetaComponentZero
    have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hd : dist (partitionValue w.W (rename2 γ V)).center2 (partitionValue w.W Y').center2 ≤ 2 * entropyScale τ T :=
      le_trans (Filtration2.dist_truncation_le hm _ _) (partition_dist_le_of_disagreement w.W (hV.rename2 γ) hY hτ hτ2 (by linarith))
    have ho : dist ((w.stageFactor p).nu2 (β • basePoint8)) ImportedChain.o ≤ β * norm2 basePoint8 := by
      rw [(w.stageFactor p).dist_center_origin, Filtration2.truncation_smul, MetricCone.normOf_smul]
      have h1 := Filtration2.normOf_truncation_sq hm basePoint8
      have h2 : norm2 basePoint8.center2 ≤ norm2 basePoint8 :=
        (sq_le_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 (by rw [h1]; nlinarith [sq_nonneg basePoint8.mean2])
      exact mul_le_mul_of_nonneg_left h2 β.2
    have hf : 0 ≤ 2 * entropyScale τ T := by unfold entropyScale; positivity
    have h' := mul_le_mul hd ho dist_nonneg hf
    linarith [le_abs_self ((w.stageFactor p).b (partitionValue w.W (rename2 γ V)) ((w.stageFactor p).nu2 (β • basePoint8)) -
      (w.stageFactor p).b (partitionValue w.W Y') ((w.stageFactor p).nu2 (β • basePoint8)))]
  have hB : 0 ≤ distBound := le_trans dist_nonneg hEventually17
  linarith

end ZeroEstimates.Field.Quantitative2

namespace ZeroEstimates.Field.ChainGluingData
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem largeRec_determined (G : ChainGluingData b c) (hnNonneg : 0 < G.n) (j : ℕ) :
    determinedBy (G.largeRec j) fun o => ((fun k : Fin G.n => G.X k o), G.Z o, G.R o,
      fun i : Fin G.N => (G.modulus5 i o, G.baseCondition3 i o)) := by
  intro o o' h
  have hX : ∀ k (hk : k < G.n), G.X k o = G.X k o' := fun k hk =>
    congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  have hDataZ : G.Z o = G.Z o' := congrArg (fun p => p.2.1) h
  induction j with
  | zero => simp [largeRec, hDataZ]
  | succ j ih => simp only [largeRec, hX (G.n - (j + 1)) (by omega), ih]

theorem affine_transfer_estimate (w : ZeroEstimates.Field.Quantitative2.Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (p₀ : Place2 L) {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}
    (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (C : ImportedChain g sc.n G.n τ₀ τ₁ ϑ) {G₀ e₀ ε₀ : ℝ}
    (shiftedFamily4 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc.ω τ' (G.stepModulus k) sc.n (C.S r τ').toBoundedStep G₀ G₀ e₀ sc.τ ε₀)
    (stepFamily2 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc.ω τ' (G.M k) sc.n (C.S r τ').toBoundedStep G₀ G₀ e₀ sc.τ ε₀)
    (hnNonneg : 0 < G.n) (N₀ : ℕ) [NeZero N₀] {errorBound : ℝ} (gc : ℕ → RenamingGroup) (localValues2 : ℕ → SampleDomain → ResidueVector w.D N₀)
    (hMismatchBound6 : ∀ j < G.N, prob (fun o => rename2 (gc j) (fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 o)) o ≠ localValues2 j o) ≤ errorBound)
    (hValuesLocal : ∀ j < G.N, Loc (localValues2 j))
    {distBound epsAux2 κ : ℝ} (hκ : 0 ≤ κ)
    (hEventually17 : dist ((w.stageFactor p₀).nu2 (g.β.toNNReal • (G.initialApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2 ⊞₂
        G.tailApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2)))
      ((w.stageFactor p₀).nu2 (g.β.toNNReal • G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4)) ≤ distBound)
    (hshift : ∀ j < G.N,
      dist ((w.stageFactor p₀).nu2 (g.β.toNNReal • (gc j • G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4)))
        ((w.stageFactor p₀).nu2 (g.β.toNNReal • G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4)) ≤ epsAux2)
    (hpos : ∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
      -κ ≤ pairing2 (partitionValue w.W fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 o))
        ((stepFamily2 (G.n - k) k τ').Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.M k) (G.largeRecursionAtLevel k o)))
    (hT : (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) + Real.log 2 ≤ sc.T)
    (hu : errorBound ≤ 1 / 2) :
    ∀ j < G.N,
      g.β * pairing2 (partitionValue w.W fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 o))
          (coneSum Finset.univ fun τ' => (stepFamily2 G.n 0 τ').Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 o)) -
        (g.β * (G.n * (Fintype.card w.D : ℝ) * κ) + √sc.T * (distBound + epsAux2) +
          2 * entropyScale errorBound sc.T * g.β *
            norm2 (G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4)) ≤
      (w.stageFactor p₀).b (partitionValue w.W (localValues2 j))
        ((w.stageFactor p₀).nu2 (g.β.toNNReal • G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4)) := by
  intro j hj
  have hβ : ((g.β.toNNReal : ℝ≥0) : ℝ) = g.β := Real.coe_toNNReal _ g.beta_pos.le
  have hloc : Loc (G.largeRecursionAtLevel 0) := Loc.of_determined G.exists_uniform_multiplier_of_lifts.1 (G.largeRec_determined hnNonneg (G.n - 0))
  have hV : Loc (fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 o)) := hloc.comp (coordReduce (w.galoisConjugateBasis 1) N₀)
  have hLogTwoAddLogCardLeT : Real.log 2 + Real.log (Fintype.card (ResidueVector w.D N₀)) ≤ sc.T := by
    have hc : Fintype.card (ResidueVector w.D N₀) = N₀ ^ Fintype.card w.D := by
      simp [ResidueVector, Fintype.card_fun, ZMod.card]
    rw [hc, Nat.cast_pow, Real.log_pow]
    linarith
  have hAutCardEqCardD : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [LocalExpansionData.card_index_eq_finrank3 w.toLocalExpansionData, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L]
  have hcard : ((((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card : ℕ) : ℝ) ≤
      G.n * Fintype.card w.D := by
    rw [Finset.card_product, Finset.card_univ, Nat.cast_mul, hAutCardEqCardD]
    have h1 : ((Finset.range G.n \ {0}).card : ℝ) ≤ G.n := by
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  have hIndexJ : ((g.β.toNNReal : ℝ≥0) : ℝ) * pairing2 (partitionValue w.W fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 o))
      (coneSum Finset.univ fun τ' => (stepFamily2 G.n 0 τ').Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 o)) -
      g.β * (G.n * (Fintype.card w.D : ℝ) * κ) ≤
      pairing2 (partitionValue w.W fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 o))
        (g.β.toNNReal • (G.initialApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2 ⊞₂
          G.tailApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2)) := by
    rw [MetricCone.inner_smul_right2, hβ]
    have h1 := inner_box_left_of_compatible (partitionValue w.W fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 o))
      (G.initialApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2) (G.tailApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2)
    have h2 : ∑ indexAut2 ∈ (Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        pairing2 (partitionValue w.W fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 o))
          ((stepFamily2 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.M indexAut2.1) (G.largeRecursionAtLevel indexAut2.1 o)) ≤
        pairing2 (partitionValue w.W fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 o)) (G.tailApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2) :=
      sum_inner_le_inner_finset_box_sum _ _ _
    have h3 := Finset.card_nsmul_le_sum ((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
      (fun indexAut2 => pairing2 (partitionValue w.W fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 o))
        ((stepFamily2 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.M indexAut2.1) (G.largeRecursionAtLevel indexAut2.1 o))) (-κ)
      (fun indexAut2 hk => by
        obtain ⟨hFstMemSdiff, -⟩ := Finset.mem_product.1 hk
        obtain ⟨hFstMemRange, hFstNotMemZero⟩ := Finset.mem_sdiff.1 hFstMemSdiff
        exact hpos indexAut2.1 (Nat.pos_of_ne_zero (by simpa using hFstNotMemZero)) (Finset.mem_range.1 hFstMemRange) indexAut2.2)
    rw [nsmul_eq_mul] at h3
    have hk : -((G.n : ℝ) * (Fintype.card w.D : ℝ) * κ) ≤
        ((((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card : ℕ) : ℝ) * -κ := by
      nlinarith
    have htop : G.initialApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2 =
        coneSum Finset.univ fun τ' => (stepFamily2 G.n 0 τ').Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 o) := rfl
    rw [htop] at h1
    have hPartitionGram : pairing2 (partitionValue w.W fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 o))
        (coneSum Finset.univ fun τ' => (stepFamily2 G.n 0 τ').Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 o)) -
        G.n * (Fintype.card w.D : ℝ) * κ ≤
        pairing2 (partitionValue w.W fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 o))
          ((coneSum Finset.univ fun τ' => (stepFamily2 G.n 0 τ').Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 o)) ⊞₂
            G.tailApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2) := by
      linarith
    rw [htop]
    have := mul_le_mul_of_nonneg_left hPartitionGram g.beta_pos.le
    rw [mul_sub] at this
    linarith
  have key := ZeroEstimates.Field.Quantitative2.gram_transfer_lower_bound w p₀ hV (hValuesLocal j hj) (gc j)
    (G.initialApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2 ⊞₂ G.tailApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2)
    (G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4)
    (coneSum Finset.univ fun τ' => (stepFamily2 G.n 0 τ').Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 o))
    g.β.toNNReal (hMismatchBound6 j hj) hu hLogTwoAddLogCardLeT hIndexJ hEventually17 (hshift j hj)
  rw [hβ] at key
  linarith

end ZeroEstimates.Field.ChainGluingData
