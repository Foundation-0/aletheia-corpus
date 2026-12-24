/- Reading edition
Proves monotonicity of relation and witness predicates under passing to subfamilies, rules
out relations on the empty coordinate set for large families, and assembles the
relation-rank induction and final contradiction.
-/

import Mathlib
import P.AdditionalResults.H.HeckeIncidenceCountingFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.GL.RelationInduction

noncomputable section

open Filter Topology ModularFiniteness.F ModularFiniteness.GL

theorem eventually_nonempty_of_large {α : Type} {T : ℕ → ℝ} {S : FinsetSequence α} (hT : baseMultiplicity T) (hB : EventuallyPowerLowerBound T S) :
    ∀ᶠ m in PointCountHypotheses, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  refine h.mono fun m hm => ?_
  have h1 : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [hT.2 m]) η
  have h2 : (0 : ℝ) < ((S m).card : ℝ) := lt_of_lt_of_le h1 hm
  exact Finset.card_pos.mp (by exact_mod_cast h2)

theorem subfamily_trans {α : Type} {S₁ S₂ S₃ : FinsetSequence α} (h₁ : boundedSubdatumEmbedding S₁ S₂) (h₂ : boundedSubdatumEmbedding S₂ S₃) :
    boundedSubdatumEmbedding S₁ S₃ :=
  fun m => (h₁ m).trans (h₂ m)

theorem heckeWitnessFamily_mono {D : GaussianFiltrationData} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S S' : SetSequence D.n 0} {g : IntegerMatrixFamily D.n}
    (h : IsRegularResolution D T N S g) (hs : boundedSubdatumEmbedding S' S) : IsRegularResolution D T N S' g :=
  eventuallyOn_of_subfamily h hs

theorem hasRelationOfDegree_mono {n δ : ℕ} {S S' : SetSequence n 0} {g : IntegerMatrixFamily n} {J : Finset (IsSeparatelyHolomorphic n)}
    (h : hasRelationOfDegree δ S g J) (hs : boundedSubdatumEmbedding S' S) : hasRelationOfDegree δ S' g J :=
  h.mono fun m ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3, fun x hx => h4 x (hs m hx)⟩

theorem hasRelationOfDegree_degree_mono {n δ δ' : ℕ} {S : SetSequence n 0} {g : IntegerMatrixFamily n} {J : Finset (IsSeparatelyHolomorphic n)}
    (h : hasRelationOfDegree δ S g J) (hd : δ ≤ δ') : hasRelationOfDegree δ' S g J :=
  h.mono fun _ ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3.trans hd, h4⟩

theorem hasAlgebraicRelation_mono {n : ℕ} {S S' : SetSequence n 0} {g : IntegerMatrixFamily n} {J : Finset (IsSeparatelyHolomorphic n)}
    (h : HasDegreeBound S g J) (hs : boundedSubdatumEmbedding S' S) : HasDegreeBound S' g J := by
  obtain ⟨δ, hδ⟩ := h
  exact ⟨δ, hasRelationOfDegree_mono hδ hs⟩

theorem relationsOnAllSubsets_mono {n k : ℕ} {S S' : SetSequence n 0} {g : IntegerMatrixFamily n} (h : relationsOnAllSubsets S g k)
    (hs : boundedSubdatumEmbedding S' S) : relationsOnAllSubsets S' g k := by
  obtain ⟨δ, hδ, hIndexJ⟩ := h
  exact ⟨δ, hδ, fun J hJMem => hasRelationOfDegree_mono (hIndexJ J hJMem) hs⟩

theorem leadingPartsNonvanishing_mono {n : ℕ} {S S' : SetSequence n 0} {g : IntegerMatrixFamily n}
    {Pm : IsSeparatelyHolomorphic n → ℕ → MvPolynomial (IsSeparatelyHolomorphic n) ℂ} {hJ8 : Finset (IsSeparatelyHolomorphic n)} (h : leadingPartsNonvanishing S g Pm hJ8)
    (hs : boundedSubdatumEmbedding S' S) : leadingPartsNonvanishing S' g Pm hJ8 :=
  fun j hj => (h j hj).mono fun m hm => ⟨hm.1, fun x hx => hm.2 x (hs m hx)⟩

theorem admissibleSpecialization_mono {D : GaussianFiltrationData} {T : ℕ → ℝ} {S S' : SetSequence D.n 0} {g : IntegerMatrixFamily D.n} {I : Finset (Fin D.n)}
    {A_comp_add hInvol : ℕ → Fin D.n → ℤ} (h : HasUpperTriangularForm D T S g I A_comp_add hInvol) (hs : boundedSubdatumEmbedding S' S) :
    HasUpperTriangularForm D T S' g I A_comp_add hInvol :=
  ⟨h.1, h.2.1, eventuallyOn_of_subfamily h.2.2 hs⟩

theorem not_hasAlgebraicRelation_empty {n : ℕ} {T : ℕ → ℝ} {S : SetSequence n 0} {g : IntegerMatrixFamily n} (hT : baseMultiplicity T) (hB : EventuallyPowerLowerBound T S)
    (h : HasDegreeBound S g ∅) : False := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨m, ⟨G, hGNonneg, hGBound, -, hGTail⟩, ⟨x, hx⟩⟩ := (hδ.and (eventually_nonempty_of_large hT hB)).exists
  have hC : G = MvPolynomial.C (G.coeff 0) :=
    MvPolynomial.vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp hGBound)
  have hz := hGTail x hx
  rw [hC, MvPolynomial.eval_C] at hz
  apply hGNonneg
  rw [hC, hz, map_zero]

theorem relationRankStepFromTools_holds : ModularFiniteness.GL.relationRankStepFromTools := by
  intro slotDegree hSizeBound pf pc hProbInput existsSample sampleBound existsProbBound n1 sampleDegrees hComp existsEstimate existsVector hComp2 hAOneLe existsRefinement hOneLeG hLogTwoLt existsLocalVector D T N S g k hJ8 hT hR hB hK hk
  subst hk
  classical
  obtain ⟨S1, hs1, hB1, hc1⟩ := hOneLeG pf D T N S g hJ8.card hJ8 hT hR hB hK rfl
  have hR1 := heckeWitnessFamily_mono hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, hDegBound22, hDegLe29, hlc⟩
  · refine ⟨S1, hs1, hB1, ?_, Or.inl hrel⟩
    rcases Nat.eq_zero_or_pos hJ8.card with h0 | h0
    · exfalso
      rw [Finset.card_eq_zero] at h0
      subst h0
      exact not_hasAlgebraicRelation_empty hT hB1 hrel
    · exact h0
  obtain ⟨WeightedMaximum, Ti, hSqrtLe4, hBLower2, hTi, hTiSpec⟩ := existsSample pf D T N S1 g hT hR1 hB1
  have hSqBound := heckeWitnessFamily_mono hR1 hSqrtLe4
  have hSample := sampleBound D T N WeightedMaximum g Ti hT hSqBound hTi hTiSpec
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin D.n), ∀ i, i ∈ I ↔ D.a i ∈ Ti :=
    ⟨Finset.univ.filter (fun i => D.a i ∈ Ti), fun i => by simp⟩
  have hI2 : On2 WeightedMaximum (fun m x => ∀ i ∈ I,
      g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) :=
    on_mono hSample fun m x hx i hi => (hx i).1 ((hI i).mp hi)
  obtain ⟨placesTheta, A_comp_add, hInvol, hPlacesBound, hProbBound, hProbSpec⟩ := existsProbBound pf pc hProbInput D T N WeightedMaximum g I hT hSqBound hBLower2 hI2
  have hCombined := heckeWitnessFamily_mono hSqBound hPlacesBound
  have hAdmissible : HasUpperTriangularForm D T placesTheta g I A_comp_add hInvol := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hI, hI, D.hIdem9 i]
    · rw [Finset.disjoint_left]
      intro i hIMem hIAux
      have hAMem : D.a i ∈ nonCentralizerFixedIndices D := hTi ((hI i).mp hIMem)
      obtain ⟨m, hm, ⟨x, hx⟩⟩ := (hSqBound.and (eventually_nonempty_of_large hT hBLower2)).exists
      have hz := (hm x hx).1.2.2.2 i
      have hai : D.a i = i := (hz.2.2.2.2.2 hIAux).1
      have hn := (Finset.mem_filter.mp hAMem).2.2
      rw [hai] at hn
      exact hn hIAux
    · refine ((eventuallyOn_of_subfamily hSample hPlacesBound).and hProbSpec).mono fun m hm x hx i => ⟨fun hi => ?_, fun hi => ?_⟩
      · exact ⟨((hm.1 x hx i).1 ((hI i).mp hi)).1, (hm.2 x hx i hi).1, (hm.2 x hx i hi).2⟩
      · exact (hm.1 x hx i).2 (fun h => hi ((hI i).mpr h))
  obtain ⟨placesFour, hsAux, hBSq, hMFourth⟩ := n1 D.n T placesTheta hProbBound
  have hRFour := heckeWitnessFamily_mono hCombined hsAux
  obtain ⟨substInv, hLeFifth, hSubstProp, hLogBound⟩ := sampleDegrees pf D T N placesFour g hT hRFour hBSq hMFourth
  have hRFiveBound := heckeWitnessFamily_mono hRFour hLeFifth
  have hLocal : isLocStable T substInv := isLocStable_mono hMFourth hLeFifth hSubstProp
  have hLocEq2 : Loc T substInv = Loc T placesFour := hMFourth substInv hLeFifth hSubstProp
  have hLocAux2 := admissibleSpecialization_mono hAdmissible (subfamily_trans hLeFifth hsAux)
  have hLocalLe : boundedSubdatumEmbedding substInv S1 := subfamily_trans hLeFifth (subfamily_trans hsAux (subfamily_trans hPlacesBound hSqrtLe4))
  obtain ⟨orbitClosed, frameMatrix, hSPowSix, hFrameProp, hF⟩ := hComp pf pc D T N substInv g I A_comp_add hInvol hT hRFiveBound hSubstProp hLocAux2
    (fun j hj => hLogBound j (by rwa [hLocEq2] at hj)) Pm δ hDegBound22 (fun e => eventuallyOn_of_subfamily (hDegLe29 e) hLocalLe)
  have hEmbBound := heckeWitnessFamily_mono hRFiveBound hSPowSix
  have hEmbedSOne : boundedSubdatumEmbedding orbitClosed S1 := subfamily_trans hSPowSix hLocalLe
  have hEmbedS : boundedSubdatumEmbedding orbitClosed S := subfamily_trans hEmbedSOne hs1
  let indices : Fin hJ8.card → IsSeparatelyHolomorphic D.n := fun i => ((hJ8.equivFin.symm i : hJ8) : IsSeparatelyHolomorphic D.n)
  have hJi : Function.Injective indices := Subtype.val_injective.comp hJ8.equivFin.symm.injective
  have hIndicesImageEq : Finset.univ.image indices = hJ8 := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (hJ8.equivFin.symm i).2
    · intro he
      exact ⟨hJ8.equivFin ⟨e, he⟩, by simp [indices]⟩
  have hPolyRelationOnImage : leadingPartsNonvanishing orbitClosed g Pm (Finset.univ.image indices) := by
    rw [hIndicesImageEq]
    exact leadingPartsNonvanishing_mono hlc hEmbedSOne
  obtain ⟨estimate, hInt, hEstimate⟩ := existsEstimate D T N orbitClosed g (Loc T substInv) Pm frameMatrix hT hF
  obtain ⟨S', hs', hB', hex⟩ := slotDegree frameMatrix.bigN frameMatrix.ℓ frameMatrix.add7 frameMatrix.numRelations hJ8.card T hT.1 (frameMatrix.xLeft orbitClosed) (estimate hFrameProp)
    hF.base frameMatrix.f hF.filtration3 hF.definable frameMatrix.h hF.rankLe (frameMatrix.eg ∘ indices) (hF.egInjective.comp hJi)
    (hInt hJ8.card indices)
  obtain ⟨hps, hPullBound⟩ := hEstimate S' hs' hB'
  have hpS : boundedSubdatumEmbedding (frameMatrix.pull orbitClosed S') S := subfamily_trans hps hEmbedS
  have hmax : ∀ v, v ∈ Loc T (frameMatrix.pull orbitClosed S') → v ∉ Loc T substInv → False := by
    intro v hWitness hVMem6
    rw [hLocal _ (subfamily_trans hps hSPowSix) hPullBound] at hWitness
    exact hVMem6 hWitness
  rcases hex with hw | ⟨hRel15, hrel⟩ | ⟨hNeZero41, hNeOne3, hConcentrated⟩ | h4 | ⟨hRel15, h5⟩
  ·
    obtain ⟨v, hVMem6, hWitness⟩ := existsVector D T N orbitClosed g (Loc T substInv) Pm frameMatrix hT hF S' hs' hw
    exact (hmax v hWitness hVMem6).elim
  ·
    refine ⟨frameMatrix.pull orbitClosed S', hpS, hPullBound, hRel15, Or.inl ?_⟩
    have h2 := hLogTwoLt D T N orbitClosed g (Loc T substInv) Pm frameMatrix hT hF hJ8.card indices hJi S' hs' hrel
    rwa [hIndicesImageEq] at h2
  ·
    obtain ⟨v, hVMem6, hWitness⟩ := existsLocalVector D T N orbitClosed g (Loc T substInv) Pm frameMatrix hT hF hNeOne3.symm hNeZero41 S' hs' hConcentrated
    exact (hmax v hWitness hVMem6).elim
  ·
    exact (hAOneLe hComp2 D T N orbitClosed g (Loc T substInv) Pm frameMatrix hJ8.card indices hT hEmbBound hF hPolyRelationOnImage S' hs' hB' h4).elim
  ·
    obtain ⟨S'', g', hs'', hRefineSpec, hR'', hC''⟩ := existsRefinement hSizeBound hComp2 pf D T N orbitClosed g (Loc T substInv) Pm frameMatrix hJ8.card
      indices δ hRel15 hJi hT hEmbBound hF hPolyRelationOnImage hδ hDegBound22 S' hs' hB' h5
    exact ⟨S'', subfamily_trans hs'' hpS, hRefineSpec, hRel15, Or.inr ⟨g', hR'', hC''⟩⟩

theorem relationRankStep_alias : ModularFiniteness.GL.relationRankStepFromTools := relationRankStepFromTools_holds

theorem local_uniformization : ModularFiniteness.GL.LocalUniformization := by
  intro hL D T N S g hT hR hB
  classical
  have h0 : ∀ (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n), IsRegularResolution D T N S g → EventuallyPowerLowerBound T S → relationsOnAllSubsets S g 0 → False := by
    intro S g hR hB hK
    obtain ⟨_, _, _, h1, _⟩ := hL D T N S g 0 ∅ hT hR hB hK Finset.card_empty
    omega
  have key : ∀ (k : ℕ) (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n), IsRegularResolution D T N S g → EventuallyPowerLowerBound T S →
      relationsOnAllSubsets S g k → False := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro S g hR hB hK
      have step : ∀ 𝒥 : Finset (Finset (IsSeparatelyHolomorphic D.n)), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : SetSequence D.n 0) (δ : ℕ), boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, hasRelationOfDegree δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, subfamily_refl S, hB, le_rfl, by simp⟩
        · intro J hJNotMem _ ih2 hc
          obtain ⟨S1, deltaOne, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨WeightedMaximum, hSqrtLe4, hBLower2, -, hMaxProp⟩ := hL D T N S1 g (k + 1) J hT (heckeWitnessFamily_mono hR hs1) hB1
            (relationsOnAllSubsets_mono hK hs1) (hc J (Finset.mem_insert_self J hJNotMem))
          rcases hMaxProp with ⟨bound, hrel⟩ | ⟨g', hR', hC'⟩
          · refine ⟨WeightedMaximum, max deltaOne bound, subfamily_trans hSqrtLe4 hs1, hBLower2, le_max_of_le_left hδ1, ?_⟩
            intro J' hJ'
            rcases Finset.mem_insert.mp hJ' with rfl | hJ'
            · exact hasRelationOfDegree_degree_mono hrel (le_max_right _ _)
            · exact hasRelationOfDegree_degree_mono (hasRelationOfDegree_mono (hr1 J' hJ') hSqrtLe4) (le_max_left _ _)
          · exact (h0 WeightedMaximum g' hR' hBLower2 (constantImpliesRelationsZero_holds _ WeightedMaximum g' hC')).elim
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J hIndexJ => (Finset.mem_powersetCard.mp hIndexJ).2)
      exact ih S' g (heckeWitnessFamily_mono hR hs') hB'
        ⟨δ, hδ, fun J hIndexJ => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIndexJ⟩)⟩
  exact key (4 * D.n) S g hR hB (relationsOnAllSubsets_top S g)

end

end ModularFiniteness.GL.RelationInduction
