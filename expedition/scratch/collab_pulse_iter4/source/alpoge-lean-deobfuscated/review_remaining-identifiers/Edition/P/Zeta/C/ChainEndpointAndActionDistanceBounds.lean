/- Reading edition
Uses rectangle perturbation bounds and admissible chain extensions to control endpoint
distances and displacement under an action, with errors proportional to chain length.
-/

module
public import P.Zeta.R.RectangleRefinementChains
public import P.Zeta.P.ProfileAndRectanglePerturbationBounds
public import P.Zeta.C.ChainGatheringInterpolation
public import P.Zeta.C.ChainResidueSwapBounds
public import P.ZeroEstimates.S.SmallDigitFoldRenaming
public import P.Zeta.R.RenamedChainGatherComparison
public import P.Zeta.M.MixedGatherEndpointEstimates
public import P.Zeta.H.HeightTransferSiteEquivariance
public import P.ZeroEstimates.C.ChainGluingIndexBookkeeping

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem chain_endpoint_dist_le (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : Setup2 L) (cp : PermutingSymmetry w.toExt) (p₀ : Place2 L)
    (S : ImportedHeightTransferSite w.toLocalExpansionData cp p₀) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (component2 : ℕ → (L ≃ₐ[ℚ] L)) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (m : ℕ)
    (C : RectangleRefinementChain g m G.n component2 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (depth6 : ℕ) (B : ℝ) (ℛ : RealizationSystem w sc depth6 B),
    1 ≤ m → m ≤ sc.n → RectanglePerturbationBound c₀ w S → GluingChainConditions w G c (InfiniteDepthScaling.depth sc m) g p₀ component2 →
    (∀ r ≤ G.n, ShiftChainCondition w sc depth6 B m (C.weight3 r)) →
    (∀ k < G.n, IsAdmissibleExtension w sc m (G.stepModulus k) ∧ IsAdmissibleExtension w sc m (G.M k)) →
      dist (S.nu2 (g.β.toNNReal • gatheredMinorSum ℛ G C.weight3)) (S.nu2 (g.β.toNNReal • gatheredChainSum ℛ G C.weight3)) ≤
        G.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := RenamingApprox.exists_uniform_residue_step_bound (L := L) c₀
  refine ⟨c, fun w cp p₀ S sc g component2 G m C depth6 B ℛ hm1 hmn hR hF hT hA => ?_⟩
  exact (RenamingApprox.small_residue_chain_dist_le c w cp p₀ S sc g component2 G m C depth6 B ℛ hm1 hmn hF hT hA).1
    fun k hk => (hc w cp p₀ S sc g component2 G m C depth6 B ℛ hm1 hmn hR hF hT hA k hk).1

theorem chain_action_dist_le (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : Setup2 L) (cp : PermutingSymmetry w.toExt) (p₀ : Place2 L)
    (S : ImportedHeightTransferSite w.toLocalExpansionData cp p₀) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (component2 : ℕ → (L ≃ₐ[ℚ] L)) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (m : ℕ)
    (C : RectangleRefinementChain g m G.n component2 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (depth6 : ℕ) (B : ℝ) (ℛ : RealizationSystem w sc depth6 B),
    1 ≤ m → m ≤ sc.n → RectanglePerturbationBound c₀ w S → GluingChainConditions w G c (InfiniteDepthScaling.depth sc m) g p₀ component2 →
    (∀ r ≤ G.n, ShiftChainCondition w sc depth6 B m (C.weight3 r)) →
    (∀ k < G.n, IsAdmissibleExtension w sc m (G.stepModulus k) ∧ IsAdmissibleExtension w sc m (G.M k)) →
    ∀ residueVector : SampleDomain → ResidueVector w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (residueVector = G.R ∨ ∃ j < G.N, residueVector = G.modulus5 j) →
    ∀ γ : RenamingGroup, (∀ k < G.n, rename2 γ (G.X k) = w.shiftByIntegralVector 1 (G.X k) fun o => G.piSuffixProd k * w.galoisIntegerLift 1 residueVector o) →
      dist (S.nu2 (g.β.toNNReal • (γ • gatheredChainSum ℛ G C.weight3))) (S.nu2 (g.β.toNNReal • gatheredChainSum ℛ G C.weight3)) ≤
        2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := RenamingApprox.exists_uniform_residue_step_bound (L := L) c₀
  refine ⟨c, fun w cp p₀ S sc g component2 G m C depth6 B ℛ hm1 hmn hR hF hT hA residueVector hScaleFactor γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos G.n with hnZero | hnpos
  · have h0 : gatheredChainSum ℛ G C.weight3 = 0 := by simp [gatheredChainSum, hnZero, coneSum]
    rw [h0, action_zero]
    simp [hnZero]
  have hBoxSumCongr : ∀ {s : Finset ℕ} {u u' : ℕ → w.W.M.F}, (∀ j ∈ s, u j = u' j) → coneSum s u = coneSum s u' := by
    intro s u u' h
    unfold coneSum
    rw [List.map_congr_left fun j hj => h j (Finset.mem_toList.mp hj)]
  obtain ⟨γ₀, hGammaZeroFirst, hGammaZeroSecond⟩ := RenamingApprox.exists_plainLimit_small_renaming w G residueVector hScaleFactor
  let ν : w.W.M.F → S.X := fun y => S.nu2 (g.β.toNNReal • y)
  have hNuSmul : ∀ (h : RenamingGroup) (y : w.W.M.F), ν (h • y) = h • ν y := by
    intro h y
    show S.nu2 (g.β.toNNReal • h • y) = h • S.nu2 (g.β.toNNReal • y)
    rw [EquivariantModel.smul_eq_actOn, ← EquivariantModel.actOn_smul]
    exact ZetaTheory.ImportedHeightTransferSite.nu_action S h (g.β.toNNReal • y)
  let x₀ := gatheredChainSum ℛ G C.weight3
  let S₀ := RenamingApprox.mixedGatherSum ℛ G C.weight3 G.stepModulus (G.small (RenamingApprox.intMulGaloisIntegerLift w 0 residueVector)) 0
  let S₁ := RenamingApprox.mixedGatherSum ℛ G C.weight3 G.stepModulus (G.small (RenamingApprox.intMulGaloisIntegerLift w 1 residueVector)) 0
  let P₁ := coneSum (Finset.range G.n) fun j => ℛ.evalOrZero (C.weight3 (G.n - j)) (G.stepModulus j) (rename2 γ₀ (rename2 γ (G.X j)))
  have hSmallZero : G.small (RenamingApprox.intMulGaloisIntegerLift w 0 residueVector) = G.small (fun _ => 0) := by
    congr 1
    funext o
    simp [RenamingApprox.intMulGaloisIntegerLift]
  have hShiftChain : ∀ j < G.n, ShiftChainCondition w sc depth6 B m (C.weight3 (G.n - j)) := fun j _ => hT _ (Nat.sub_le _ _)
  have hSmulXZeroEq : γ₀ • x₀ = S₀ := by
    show γ₀ • coneSum _ _ = RenamingApprox.mixedGatherSum ℛ G C.weight3 G.stepModulus (G.small (RenamingApprox.intMulGaloisIntegerLift w 0 residueVector)) 0
    rw [smul_finset_box_sum, RenamingApprox.mixed_gather_zero_eq_reduced_sum]
    refine hBoxSumCongr fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [ℛ.eqv (hShiftChain j hj') (hA j hj').1 γ₀ (G.X j) (G.coordinate_nondegenerate hj'), hGammaZeroFirst j hj', hSmallZero]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • coneSum _ _ = _
    rw [smul_finset_box_sum, smul_finset_box_sum]
    refine hBoxSumCongr fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hu := G.coordinate_nondegenerate hj'
    rw [ℛ.eqv (hShiftChain j hj') (hA j hj').1 γ (G.X j) hu, ℛ.eqv (hShiftChain j hj') (hA j hj').1 γ₀ _ (hu.rename2 γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← hSmulXZeroEq, hNuSmul γ₀ (γ • x₀), hNuSmul γ₀ x₀]
    exact ((S.localAction.isometry_actOnChains γ₀).dist_eq _ _).symm
  have hDistZeroOne : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (RenamingApprox.mixedGatherSum ℛ G C.weight3 G.stepModulus (G.small (RenamingApprox.intMulGaloisIntegerLift w c' residueVector)) 0)) (ν x₀) ≤
        G.n * g.β / sc.T := by
    intro c' hc'
    exact (RenamingApprox.small_residue_chain_dist_le c w cp p₀ S sc g component2 G m C depth6 B ℛ hm1 hmn hF hT hA).2 residueVector hScaleFactor c' hc'
      fun k hk => (hc w cp p₀ S sc g component2 G m C depth6 B ℛ hm1 hmn hR hF hT hA k hk).2 residueVector hScaleFactor c' hc'
  have hDistPSBound : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) :=
    RenamingApprox.renamed_chain_residue_dist_le c w cp p₀ S sc g component2 G m C depth6 B ℛ hm1 hmn hF hT hA hnpos residueVector hScaleFactor γ γ₀ hγ hGammaZeroSecond
  have h1 := hDistZeroOne 1 (Or.inr rfl)
  have h0 := hDistZeroOne 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ G.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.tPowInvPos.le
  have hBetaNonneg : 0 ≤ g.β := g.betaPos.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + G.n * g.β / sc.T + G.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        exact add_le_add (add_le_add hDistPSBound h1) h0
    _ ≤ 2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * G.n * sc.e * g.β := by nlinarith [mul_nonneg he hBetaNonneg]
        have e2 : 2 * G.n * g.β / sc.T = G.n * g.β / sc.T + G.n * g.β / sc.T := by ring
        linarith

end ZetaTheory.SmallDigitFold
