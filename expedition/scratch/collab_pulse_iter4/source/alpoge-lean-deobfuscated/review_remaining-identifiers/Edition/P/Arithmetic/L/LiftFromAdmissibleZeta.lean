/- Reading edition
Proves the lift property from the admissible zeta bundle, using basic generation bounds at
the places of a transcendental function to lift residue data to the function field.
-/

import P.Arithmetic.R.RiemannRochInterpolationTools

noncomputable section
namespace ArithmeticCore.Pipeline
open coordinateData.V Module IsLocalRing RiemannRochTools
open scoped Classical

theorem lift_of_admissible_zeta (h : HypAdmissibleZeta) : Lift := by
  intro K L _ _ _ _ _ _ W hW f m Q ν c S hS hSProp hd y hy
  obtain ⟨hBasicK, hBasicL, hV, -, -⟩ := h.basic K L W hW
  have hGraphBound : ∀ V : ResidualTranscendentalValuation L W, hasGraphSizeBound (ResidueField W) V.residueField4 := fun V => (hV V).1
  have hfin := (h.closure K L W hW f ν.tr).1
  have := hfin.fintype
  obtain ⟨hg, huniq, hExactProp, -⟩ := h.exact K L W hW f m Q ν
  obtain ⟨e, -, heProp, hind, hmem⟩ := h.lattice K L W hW f ν.tr (riemannRochSpace c.D) inferInstance
  have he : ∀ i, e i ∈ riemannRochSpace c.D ∧ ∀ V ∈ residualTranscendenceLocus W f, e i ∈ V.V := fun i =>
    (hmem _).1 ⟨Pi.single i 1, fun j => by
      rw [Pi.single_apply]; split_ifs
      exacts [one_mem _, zero_mem _], by simp [Pi.single_apply]⟩
  have hgl : ∀ i, c.IsCompatibleSection fun V => V.reduce2 (e i) := fun i =>
    (((h.sections K L W hW f ν.tr).1 c).2 _ (he i).1 (he i).2).2
  have ht : ∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → b.1.reduce2 (c.t (b.localizedCoordinateSubring f)) ≠ 0 := fun b hb =>
    b.1.reduce_ne_zero_iff.2 (c.unit b hb)
  have pick : ∀ O : ν.N.image fun b => b.localizedCoordinateSubring f, ∃ τ ∈ ν.N, ∃ σ ∈ ν.N, τ.localizedCoordinateSubring f = O ∧ σ.localizedCoordinateSubring f = O ∧ τ ≠ σ ∧
      τ.1 ∉ S := by
    rintro ⟨O, hO⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hO
    obtain ⟨b', hb', ne, eq⟩ := ν.pair b hb
    by_cases s : b.1 ∈ S
    · exact ⟨b', hb', b, hb, eq, rfl, ne, fun s' => ne (hSProp _ hb' _ hb s' s eq)⟩
    · exact ⟨b, hb, b', hb', rfl, eq, ne.symm, s⟩
  choose τ tauN σ hSigmaN hTauValue hSigmaValue ne τS using pick
  let val : ∀ b ∈ ν.N, (∀ V : residualTranscendenceLocus W f, riemannRochSpace (c.E V.1)) →ₗ[ResidueField W] ResidueField W := fun b hb =>
    normalizedEvaluation2 (c.E b.1) b.2 _ (ht b (ν.on b hb)) (c.closed b (ν.on b hb)) ∘ₗ
      LinearMap.proj (φ := fun V : residualTranscendenceLocus W f => riemannRochSpace (c.E V.1)) ⟨b.1, ν.on b hb⟩
  let δ := LinearMap.pi fun O => val _ (tauN O) - val _ (hSigmaN O)
  have ker : ∀ z (hz : c.IsCompatibleSection z), δ (fun V => ⟨z V.1, hz.1 V.1 V.2⟩) = 0 := fun z hz => funext fun O =>
    sub_eq_zero.2 (hz.2 _ _ (ν.on _ (tauN O)) (ν.on _ (hSigmaN O)) ((hTauValue O).trans (hSigmaValue O).symm))
  have surj : Function.Surjective δ := fun a => by
    let w : GoodReductionData L W → ResidueField W := Function.extend τ a 0
    have inj : Function.Injective τ := fun O O' e => Subtype.ext (by rw [← hTauValue, e, hTauValue])
    have hExtendApply : ∀ O, w (τ O) = a O := inj.extend_apply a 0
    have hExtendZero : ∀ b, (¬ ∃ O, τ O = b) → w b = 0 := fun b hb => Function.extend_apply' _ _ _ hb
    have : ∀ V : residualTranscendenceLocus W f, ∃ z ∈ riemannRochSpace (c.E V.1), ∀ P ∈ componentPlaces ν.N V.1,
        P.ev (z / V.1.reduce2 (c.t (GoodReductionData.localizedCoordinateSubring ⟨V.1, P⟩ f))) = w ⟨V.1, P⟩ := fun V => by
      by_cases s : V.1 ∈ S
      · refine ⟨0, zero_mem _, fun P _ => ?_⟩
        rw [hExtendZero _ fun ⟨O, e⟩ => τS O (by rw [e]; exact s)]
        exact P.ev_eq_of_residue (by simp)
      · exact exists_section_with_normalized_evaluations h.hCombination4 _ _ _ (fun P => ht ⟨V.1, P⟩ V.2) (fun P => c.closed ⟨V.1, P⟩ V.2)
          (le_trans (add_le_add_right (card_stableLead_le ν V.1) _) (hd V.1 V.2 s)) fun P => w ⟨V.1, P⟩
    choose z hz hw using this
    refine ⟨fun V => ⟨z V, hz V⟩, funext fun O => ?_⟩
    have e1 := hw ⟨_, ν.on _ (tauN O)⟩ (τ O).2 (mem_component_places_iff.2 (tauN O))
    have e2 := hw ⟨_, ν.on _ (hSigmaN O)⟩ (σ O).2 (mem_component_places_iff.2 (hSigmaN O))
    have hSumEq58 := hExtendZero (σ O) fun ⟨O', e⟩ => ne O (by
      rw [← e, show O' = O from Subtype.ext (by rw [← hTauValue, e, hSigmaValue])])
    exact (congrArg₂ (· - ·) (e1.trans (hExtendApply O)) (e2.trans hSumEq58)).trans (sub_zero _)
  have card : ν.N.card ≤ 2 * Fintype.card (ν.N.image fun b => b.localizedCoordinateSubring f) := by
    refine le_trans (Finset.card_le_card (t := Finset.univ.image τ ∪ Finset.univ.image σ) fun b hb => ?_)
      ((Finset.card_union_le _ _).trans (by
        rw [two_mul]; exact add_le_add Finset.card_image_le Finset.card_image_le))
    let O : ν.N.image fun b => b.localizedCoordinateSubring f := ⟨b.localizedCoordinateSubring f, Finset.mem_image_of_mem _ hb⟩
    rcases (huniq _ _ (ν.on _ (tauN O)) (ν.on _ (hSigmaN O)) ((hTauValue O).trans (hSigmaValue O).symm) (ne O)).2 b (ν.on b hb) (hTauValue O)
      with e | e
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨O, Finset.mem_univ _, e.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨O, Finset.mem_univ _, e.symm⟩)
  have dim : finrank (ResidueField W) (∀ V : residualTranscendenceLocus W f, riemannRochSpace (c.E V.1)) ≤
      finrank K (riemannRochSpace c.D) + Fintype.card (ν.N.image fun b => b.localizedCoordinateSubring f) := by
    have e1 := degree_add_one_le_dimension_add_genus c.D
    have e2 := hExactProp c
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype] at e2 hg
    have hSumEq58 : ∑ V : residualTranscendenceLocus W f, (2 * (divisorSpaceDimension (c.E V.1) : ℤ) + (2 * V.1.g - 2)) =
        ∑ V : residualTranscendenceLocus W f, 2 * (c.E V.1).degree := Finset.sum_congr rfl fun V _ => by
      have := (h.hCombination4 _ V.1.residueField4).1 (c.E V.1) (by
        by_cases s : V.1 ∈ S
        · have := (hS _ s).1
          rw [(hS _ s).2, map_zero]
          unfold ResidualTranscendentalValuation.g at this
          omega
        · have := hd _ V.2 s
          unfold ResidualTranscendentalValuation.g MarkedReductionData.componentBranchCount at this
          omega)
      unfold ResidualTranscendentalValuation.g
      omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum] at hSumEq58
    rw [finrank_pi_fintype]
    unfold divisorSpaceDimension at e1 hSumEq58
    omega
  have := mem_span_of_finrank_le δ surj (fun i V => ⟨V.1.reduce2 (e i), (hgl i).1 V.1 V.2⟩)
    (LinearIndependent.of_comp (LinearMap.pi fun V : residualTranscendenceLocus W f => (riemannRochSpace (c.E V.1)).subtype ∘ₗ
      LinearMap.proj (φ := fun V : residualTranscendenceLocus W f => riemannRochSpace (c.E V.1)) V) hind) (fun i => ker _ (hgl i)) dim (ker y hy)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
  choose a' ha' using fun i => residue_surjective (a i)
  refine ⟨∑ i, (a' i : K) • e i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he i).1, fun V hV => ?_⟩
  obtain ⟨e1, e2⟩ := sum_smul_mem_and_residue V e (fun i => (he i).2 V hV) a'
  refine ⟨e1, e2.trans ?_⟩
  simpa [ha'] using congrArg Subtype.val (congrFun ha ⟨V, hV⟩)

end ArithmeticCore.Pipeline
