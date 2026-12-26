/- Reading edition
Records stabilizer invariance, polar membership, and vanishing Gram pairing for zero, and
approximates the Gram pairing of the initial hybrid gather by the corresponding profile
pairing assuming band approximant existence.
-/

module

public import P.Zeta.H.HybridGatherDefinitionAndEndpoint
public import P.Zeta.H.HybridGatherIndexReindexing
public import P.Zeta.A.AdjacentStepSpectatorNondegeneracy
public import P.Zeta.A.AdjacentStepProfileDifferenceBounds
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.F.FlatBoxSumMetricIdentities
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.C.CompositeModulusDigitApproximation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.Auxiliary28.InitialBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem fixed_by_stabilizer_zero6 (w : ZeroEstimates.Field.Quantitative2.Setup2 L) {Γ : Type} (Z : SampleDomain → Γ) : Invariant2 Z (0 : w.W.M.F) :=
  fun g _ => action_zero g

private theorem zero_inFixedPolar2 (w : ZeroEstimates.Field.Quantitative2.Setup2 L) : InFixedPolar (0 : w.W.M.F) :=
  ZeroEstimates.Field.Quantitative2.ExtensionBounds3.zero_inFixedPolar w

private theorem gram_zero_left3 {w : ZeroEstimates.Field.Quantitative2.Setup2 L} (x : w.W.M.F) : pairing2 (0 : w.W.M.F) x = 0 := by
  simp [pairing2, norm2, dist_comm]

theorem gram_mixRows_zero_approx (hH : Quantitative2.BandApproximantExists L) : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.DescentStepData,
    |pairing2 F.B (mixRows F 0) - totalCrossEnergy F.m' (E.weight3 F.v) (F.e 0)| ≤ E.sc.e * E.sc.T ^ 2 := by
  classical
  refine ⟨2, fun E hE F => ?_⟩
  have hTwoLeParameter : 2 ≤ E.depth6 := hE.1
  have hc : 1 ≤ E.depth6 := le_trans (by norm_num) hTwoLeParameter
  have hm' : 1 ≤ F.m' := le_trans F.hOneLeM6 F.mLeN
  have hWeightOn : GaloisWeightFamily.On2 E.g F.m' (E.weight3 F.v) := fun τ => by
    obtain ⟨h1, h2, h3⟩ := F.initialSizeParams.2.2.2.1 τ
    exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, fun k hk => h1.2.2.2 k (le_trans F.mLeN hk)⟩, h2, h3⟩
  have hWeightCondition : ShiftChainCondition E.w E.sc E.depth6 E.B F.m' (E.weight3 F.v) :=
    ⟨hm', F.hMPrimeLeN, E.g, E.width_params_exist, E.hAdmit, hWeightOn⟩
  have hte : ∀ j, ShiftChainCondition E.w E.sc E.depth6 E.B F.m' (F.e j) := fun j =>
    ⟨hm', F.hMPrimeLeN, E.g, E.width_params_exist, E.hAdmit, AdjacentStep.profile_on_grid F j⟩
  have hAdmissibleZero : IsAdmissibleExtension E.w E.sc F.m' (F.S.N 0) := F.adm 0 (Nat.zero_le _)
  have hNondegX : Uniform2 (F.X.X 0) := by
    have h := F.X.nondegenerate_prefix_suffix 0 (Nat.zero_le _)
    have h1 := ((nondegenerate_pair_iff.1 h).2.1)
    have h2 := (nondegenerate_pair_iff.1 h1).1
    exact (nondegenerate_family_iff (E := fun (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)))).1 h2 |>.1 ⟨0, by omega⟩
  have key : pairing2 F.B (mixRows F 0) = pairing2 F.B (E.ℛ.evalOrZero (F.e 0) (F.S.N 0) (F.X.X 0)) := by
    rcases Nat.eq_zero_or_pos F.r with hr | hr
    · have hS : F.S.r = 0 := F.r_eq.trans hr
      have hAtZeroEqZero : mixRows F 0 = 0 := by
        have : IsEmpty (Fin F.S.r) := by rw [hS]; infer_instance
        simp [mixRows, ZeroDensityData2.combinedOutput, Finset.univ_eq_empty, coneSum]
      have he : F.e 0 = 0 := AdjacentStep.profile_eq_zero_of_r_le F (by omega)
      rw [hAtZeroEqZero, he, E.ℛ.zero]
    · rw [AdjacentStep.hybrid_sum_eq_reindexed_box_sum F (k := 0) (height4 := 0) hr (Or.inl rfl)]
      set pointFamily : ∀ α : Option (AdjacentStep.Spec 0 F.S.r ⊕ Unit), SampleDomain → ResidueVector E.w.D (F.S.N (AdjacentStep.gatherIndex 0 F.S.r α)) :=
        fun α => AdjacentStep.hybridCoordinate F 0 (AdjacentStep.gatherIndex 0 F.S.r α) with hParamDef3
      have hPointFamilyNondeg : Uniform2 (fun o α => pointFamily α o) := by
        have h3 := AdjacentStep.nondegenerate_step_triple F hr
        have hp := nondegenerate_pair_iff.1 h3
        have hN := AdjacentStep.nondegenerate_remaining_family F hr
        have hind := hp.2.2.mono (Y' := fun ω (γ : AdjacentStep.Spec 0 F.S.r ⊕ Unit) => AdjacentStep.remainingFamily F 0 γ ω)
          (Locality.factors_through_self _) (by
          intro ω ω' h
          have h1 : AdjacentStep.T₀ F 0 ω = AdjacentStep.T₀ F 0 ω' := congrArg Prod.fst h
          have h2 : F.X.X (0 + 1) ω = F.X.X (0 + 1) ω' := congrArg Prod.snd h
          funext γ
          beta_reduce
          rcases γ with (i | i) | ⟨⟩
          · exact i.elim0
          · rw [AdjacentStep.otherVar_inl_inr]
            exact congrFun (congrArg Prod.snd h1) i
          · rw [AdjacentStep.otherVar_inr]
            exact h2)
        have hPairNondeg := nondegenerate_pair_iff.2 ⟨hp.1, hN, hind⟩
        have h := Locality.nondegenerate_comp_equiv hPairNondeg
          (Equiv.piOptionEquivProd (β := fun α => ResidueVector E.w.D (F.S.N (AdjacentStep.gatherIndex 0 F.S.r α)))).symm
        convert h using 2 with ω
        funext α
        cases α with
        | none =>
          simp only [hParamDef3, AdjacentStep.hybridCoordinate, AdjacentStep.gatherIndex]
          rfl
        | some γ => rfl
      have hU : ∀ α, Uniform2 (pointFamily α) := fun α => ((nondegenerate_family_iff (E := pointFamily)).1 hPointFamilyNondeg).1 α
      have hadm : ∀ α, IsAdmissibleExtension E.w E.sc F.m' (F.S.N (AdjacentStep.gatherIndex 0 F.S.r α)) := fun α =>
        F.adm _ (AdjacentStep.reindex_le_depth F hr α)
      set y : ∀ α : Option (AdjacentStep.Spec 0 F.S.r ⊕ Unit), E.w.W.M.F := fun α =>
        E.ℛ.evalOrZero (F.e (AdjacentStep.gatherIndex 0 F.S.r α)) (F.S.N (AdjacentStep.gatherIndex 0 F.S.r α)) (pointFamily α) with hy
      set y' : ∀ α : Option (AdjacentStep.Spec 0 F.S.r ⊕ Unit), E.w.W.M.F := fun α =>
        if α = none then F.B else 0 with hy'
      have hNoneEqXZero : pointFamily none = F.X.X 0 := by simp [hParamDef3, AdjacentStep.hybridCoordinate, AdjacentStep.gatherIndex]
      have hB : F.B = coneSum Finset.univ y' := by
        rw [ZeroEstimates.finset_box_sum_eq_single2 Finset.univ y' (j := none) (Finset.mem_univ _)]
        · simp [hy']
        · intro i _ hi; simp [hy', hi]
      have hYInFixedPolar : ∀ α, InFixedPolar (y α) := fun α => E.ℛ.outputNode (pointFamily α) (hte _) (hadm α) (hU α)
      have hYFixed : ∀ α, Invariant2 (pointFamily α) (y α) := fun α => E.ℛ.fix (pointFamily α) (hte _) (hadm α) (hU α)
      have hBN : InFixedPolar F.B := E.ℛ.outputNode (F.X.X 0) hWeightCondition hAdmissibleZero hNondegX
      have hBFixed : Invariant2 (pointFamily none) F.B := by rw [hNoneEqXZero]; exact E.ℛ.fix (F.X.X 0) hWeightCondition hAdmissibleZero hNondegX
      have hYInPolar : ∀ α, InFixedPolar (y' α) := fun α => by
        by_cases h : α = none
        · simp only [hy', h, if_true]; exact hBN
        · simp only [hy', h, if_false]; exact zero_inFixedPolar2 E.w
      have hYPrimeFixed : ∀ α, Invariant2 (pointFamily α) (y' α) := fun α => by
        by_cases h : α = none
        · subst h; simp only [hy', if_true]; exact hBFixed
        · simp only [hy', h, if_false]; exact fixed_by_stabilizer_zero6 E.w _
      have hsum := ZetaTheory.RealizationSystem.gram_finset_box_sum hPointFamilyNondeg y' y hYInPolar hYInFixedPolar hYPrimeFixed hYFixed
      have hBoxSum2 : (coneSum Finset.univ fun α : Option (AdjacentStep.Spec 0 F.S.r ⊕ Unit) =>
          E.ℛ.evalOrZero (F.e (AdjacentStep.gatherIndex 0 F.S.r α)) (F.S.N (AdjacentStep.gatherIndex 0 F.S.r α))
            (AdjacentStep.hybridCoordinate F 0 (AdjacentStep.gatherIndex 0 F.S.r α))) = coneSum Finset.univ y := rfl
      rw [hBoxSum2]
      conv_lhs => rw [hB]
      rw [hsum, Fintype.sum_option]
      have hGramSumZero : ∑ a : AdjacentStep.Spec 0 F.S.r ⊕ Unit, pairing2 (y' (some a)) (y (some a)) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        simp only [hy', Option.some_ne_none, if_false]
        exact gram_zero_left3 _
      rw [hGramSumZero, add_zero]
      simp only [hy', if_true, hy]
      rw [hNoneEqXZero]
      rfl
  rw [key]
  exact ZetaTheory.RealizationSystem.abs_gram_gather_sub_profile_gram_le (R := E.ℛ) hc hTwoLeParameter hWeightCondition (hte 0) hAdmissibleZero hNondegX

end ZetaTheory.ZeroDensityData2.Auxiliary28.InitialBound

end
