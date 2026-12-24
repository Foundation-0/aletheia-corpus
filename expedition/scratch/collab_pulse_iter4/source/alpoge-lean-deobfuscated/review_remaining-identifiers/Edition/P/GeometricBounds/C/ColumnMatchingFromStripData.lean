/- Reading edition
Shows that strip centers are distinct when their indices differ and that the empty word
set is closed. These feed into a column matching statement assembled from local curve and
data inputs.
-/

import P.GeometricBounds.M.MarkedMonodromyProofDependencies

namespace ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
open Set Filter ArithmeticCore.MilnorWood2.Order Monodromy RootMonodromy
open WordMonodromy (StepConclusions)

private theorem strip_center_index_injective {a : ℕ → ℝ} {β : ℕ → ℂ} {L t t' : ℕ} (ha : StrictMono a)
    (hβ : ∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) (ht : t < L) (ht' : t' < L) (h : β t = β t') : t = t' := by
  by_contra hNonzero
  rcases Nat.lt_or_gt_of_ne hNonzero with hlt | hlt
  · have h1 := hβ t ht
    have h2 := hβ t' ht'
    rw [h] at h1
    have : a (t + 1) ≤ a t' := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith [h1.2, h2.1]
  · have h1 := hβ t ht
    have h2 := hβ t' ht'
    rw [h] at h1
    have : a (t' + 1) ≤ a t := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith [h1.1, h2.2]

private theorem closed_empty_word (hw : wordActionLaws) {m : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (m + 2) → Sym2 V) (v : V) : IsPeriodic2 ε ∅ v := by
  refine ⟨1, one_pos, ?_⟩
  have hc : subsetWord (∅ : Finset (Fin (m + 2))) = 1 := by simp [subsetWord, wordProduct2]
  rw [hc, one_pow]
  exact (hw m V ε v).2.2.1

theorem column_matching_holds : ColumnClosureCriterionStep := by
  intro hAssembled hMonodromy hCurveData hDataStep hInputConsequence k d n Q u₀ L a β hEstimate
  obtain ⟨O₁, hO1Spec, h₁⟩ := hCurveData k d n Q u₀ L a β hEstimate
  obtain ⟨O₂, hO2Spec, h₂⟩ := hDataStep k d n Q u₀ L a β hEstimate
  obtain ⟨o3Set, hSecond10, h₃⟩ := hInputConsequence k d n Q u₀ L a β hEstimate
  refine ⟨O₁ ∩ O₂ ∩ o3Set, inter_mem (inter_mem hO1Spec hO2Spec) hSecond10, ?_⟩
  rintro u ⟨⟨hu₁, hu₂⟩, hu₃⟩ col hcol
  obtain ⟨-, hβ, hnorm⟩ := (h₁ u hu₁).2 col hcol
  have hU2 := h₂ u hu₂
  have hU3 := h₃ u hu₃
  have hm : Function.Injective (Q.m u) := by
    intro i i' h
    apply u.2.2.2
    show (u.1.2 i).1 = (u.1.2 i').1
    rw [← (Q.point u i).1, ← (Q.point u i').1, h]
  have hCoverExists : ∀ p, p ∉ range (Q.j u) → ∃ i, Q.m u i = p := fun p hp => (Q.cover u p).1 hp
  constructor
  · rintro ⟨hN, hinj⟩ p v
    refine hMonodromy.cm_real_subfield d (d + n) (Fin k) (Q.j u) (Q.ε u.toRootMonodromyGood) (Q.ε' u) (Q.extend u) (colorClass col p) ?_ ?_ v
    · intro w
      have hw := (hnorm (col p) (hcol.2 p).1).1 (hN _) w
      convert hw using 2
      simp [colorClass]
    · intro p' hp' q' hq' hpj hPairNe w hw g hg hgSpec
      obtain ⟨i, rfl⟩ := hCoverExists p' hpj
      obtain ⟨i', rfl⟩ := hCoverExists q' hPairNe
      simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hp' hq'
      exact congrArg (Q.m u) (hinj (hU2 col (col p) i i' hcol hp' hq' w hw g hg hgSpec))
  · intro hgen hInput
    have hN : u₀.1.MatchedGenerated := by
      intro T
      by_cases hT : ∃ t < L, T = β t
      · obtain ⟨t, ht, rfl⟩ := hT
        refine (hnorm t ht).2 fun w => ?_
        by_cases hNonzero : ∃ i, col (Q.j u i) = t
        · obtain ⟨i, hi⟩ := hNonzero
          obtain ⟨π, σ, -, -, hSigmaSpec, hπ⟩ :=
            hMonodromy.erase d (d + n) (Fin k) (Q.j u) (Q.ε u.toRootMonodromyGood) (Q.ε' u) (Q.extend u)
          obtain ⟨N, hNMem, hN1⟩ := hInput (Q.j u i) w
          have hclosed : IsPeriodic2 (Q.ε u.toRootMonodromyGood) {i' | Q.j u i' ∈ colorClass col (Q.j u i)} w := by
            refine ⟨N, hNMem, ?_⟩
            rw [← hSigmaSpec, ← map_pow, ((hπ w).1 _).2, hN1, map_one]
          convert hclosed using 2
          simp [colorClass, hi]
        · push Not at hNonzero
          convert closed_empty_word hAssembled.monodromy_package_assembled.walkTrace (Q.ε u.toRootMonodromyGood) w using 2
          simp [hNonzero _]
      · push Not at hT
        exact (hAssembled.hCellReduction k d Q.toGaloisBasis u₀.1 L a β hEstimate.1).1 T hT
    refine ⟨hN, fun i i' h => ?_⟩
    by_contra hNonzero
    have hε := hU3 i i' (hgen hN i) h
    obtain ⟨-, v, -, hvSpec⟩ := Q.point u i
    have ht : col (Q.m u i) = col (Q.m u i') :=
      strip_center_index_injective hEstimate.1.1 hEstimate.1.2.1 (hcol.2 _).1 (hcol.2 _).1
        ((hβ i).trans ((congrArg Prod.fst h).trans (hβ i').symm))
    exact hMonodromy.cm_degree_two (d + n) (Fin k) (Q.ε' u) (colorClass col (Q.m u i)) v (Q.m u i) (by simp [colorClass])
      (Q.m u i') (by simp [colorClass, ht]) (fun e => hNonzero (hm e)) hvSpec (hε.symm.trans hvSpec) (hInput _ v)

end ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
