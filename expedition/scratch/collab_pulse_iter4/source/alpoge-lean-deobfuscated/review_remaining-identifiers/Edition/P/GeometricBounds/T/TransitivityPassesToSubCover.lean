/- Reading edition
Shows that transitivity of the edge-labelled word action descends from the extended
labelling to the original one. This is used to deduce transitivity of the cover near a
base model.
-/

import P.GeometricBounds.M.MarkedMonodromyProofDependencies

namespace ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
open _root_.ArithmeticCore.MilnorWood2.Order Monodromy RootMonodromy Filter Topology
open WordMonodromy (StepConclusions)

variable {k d n : ℕ}

private lemma transitive_of_extends (hG : StepConclusions) {V : Type} [DecidableEq V] [Fintype V]
    {j : Fin (d + 2) ↪o Fin (d + n + 2)} {ε : Fin (d + 2) → Sym2 V} {ε' : Fin (d + n + 2) → Sym2 V}
    (hε : IsDiagonalExtension j ε ε') (h : IsFullPowerTransitive ε') : IsFullPowerTransitive ε := by
  obtain ⟨π, σ, -, -, hSchemeCrit, hEps⟩ := hG.erase d (d + n) V j ε ε' hε
  intro v w
  obtain ⟨m, hm⟩ := h v w
  refine ⟨m, ?_⟩
  have hu : π (subsetWord .univ) = subsetWord .univ := by
    rw [hSchemeCrit]
    congr 1
    ext i
    simp
  rw [← hm, ← ((hEps v).1 (subsetWord .univ ^ m)).1, map_pow, hu]

theorem cover_transitivity_holds : AdaptedColumnPrefixStep := by
  intro hC hG hE hN k d n Q u L a β v hu hu0Mem hcusp
  obtain ⟨O, hO, hOu⟩ := hN k d n Q (u 0) L a β hu0Mem
  have hEventMem : ∀ᶠ s in 𝓝 (0 : ℂ), u s ∈ O := hu.eventually hO
  by_cases hpc : WeightedPlaneAndMonicCoefficients.HasSeparatedExceptionalFiber (fun s => (u s).1)
  ·
    have hi : ∃ i, (u 0).1.HasTotalMultiplicity ((u 0).2 i).1 := by
      by_contra hNonzero
      push Not at hNonzero
      exact hcusp ⟨hpc, hNonzero⟩
    obtain ⟨i, hi⟩ := hi
    filter_upwards [hEventMem] with s hs w col hw hcol
    by_contra hoff
    push Not at hoff
    have hExtendSpec := hG.cm_conj_central d (d + n) (Fin k) (Q.j w) (Q.ε w.toRootMonodromyGood) (Q.ε' w) (Q.extend w) col v
      (transitive_of_extends hG (Q.extend w) ((hE k d n Q).2 w).1) (((hE k d n Q).2 w).2.1 v).1 hcol.1
      (fun l t => hoff l t)
    have hm : Q.m w i ∉ Set.range (Q.j w) := (Q.cover w (Q.m w i)).2 ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := hExtendSpec.2 (Q.m w i) hm
    obtain ⟨-, hβ, hnorm⟩ := (hOu w (hw ▸ hs)).2 col hcol
    exact hx ((hnorm _ (hcol.2 _).1).1 (hβ i ▸ hi) x)
  ·
    have hTower := hC.hSeparatedReduction k d Q.toGaloisBasis (fun s => (u s).1) L a β v
      (continuous_fst.continuousAt.comp hu) hu0Mem.1 hpc
    filter_upwards [hEventMem, hTower] with s hs hConjugate w col hw hcol
    by_contra hoff
    push Not at hoff
    have hExtendSpec := hG.cm_conj_central d (d + n) (Fin k) (Q.j w) (Q.ε w.toRootMonodromyGood) (Q.ε' w) (Q.extend w) col v
      (transitive_of_extends hG (Q.extend w) ((hE k d n Q).2 w).1) (((hE k d n Q).2 w).2.1 v).1 hcol.1
      (fun l t => hoff l t)
    obtain ⟨l, t, hlt⟩ := hConjugate w.toRootMonodromyGood (col ∘ Q.j w) (by rw [← hw]; rfl) ((hOu w (hw ▸ hs)).2 col hcol).1
    exact hExtendSpec.1 l t hlt

end ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
