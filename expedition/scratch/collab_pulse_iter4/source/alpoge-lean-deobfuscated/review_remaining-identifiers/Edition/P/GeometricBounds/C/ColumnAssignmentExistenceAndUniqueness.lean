/- Reading edition
Shows that points whose real parts are sorted and fall inside strictly increasing strips
admit a monotone column assignment. Such assignments are unique, and strip indices are
monotone in the real part.
-/

import P.GeometricBounds.M.MarkedMonodromyProofDependencies

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
open RootMonodromy

private lemma strip_index_le_of_le {a : ℕ → ℝ} (ha : StrictMono a) {x x' : ℝ} {c c' : ℕ} (hx : x ∈ Ioo (a c) (a (c + 1)))
    (hx' : x' ∈ Ioo (a c') (a (c' + 1))) (h : x ≤ x') : c ≤ c' := by
  by_contra hc
  have : a (c' + 1) ≤ a c := ha.monotone (by omega)
  linarith [hx.1, hx'.2]

private lemma strip_index_eq {a : ℕ → ℝ} (ha : StrictMono a) {x : ℝ} {c c' : ℕ} (hx : x ∈ Ioo (a c) (a (c + 1)))
    (hx' : x ∈ Ioo (a c') (a (c' + 1))) : c = c' :=
  le_antisymm (strip_index_le_of_le ha hx hx' le_rfl) (strip_index_le_of_le ha hx' hx le_rfl)

private lemma exists_column_assignment_of_monotone_re {D L : ℕ} {a : ℕ → ℝ} (ha : StrictMono a) (y : Fin D → ℂ)
    (hy : Monotone fun p => (y p).re) (h : ∀ p, ∃ t < L, (y p).re ∈ Ioo (a t) (a (t + 1))) :
    ∃ col, IsColumnAssignment y L a col := by
  choose col hcol hmem using h
  exact ⟨col, fun p q hpq => strip_index_le_of_le ha (hmem p) (hmem q) (hy hpq), fun p => ⟨hcol p, hmem p⟩⟩

private lemma column_assignment_unique2 {D : ℕ} {a : ℕ → ℝ} (ha : StrictMono a) {y : Fin D → ℂ} {col col' : Fin D → ℕ}
    (h : ∀ p, (y p).re ∈ Ioo (a (col p)) (a (col p + 1))) (h' : ∀ p, (y p).re ∈ Ioo (a (col' p)) (a (col' p + 1))) :
    col = col' :=
  funext fun p => strip_index_eq ha (h p) (h' p)

private lemma sorted_points_re_monotone {D : ℕ} (R : RootTrackingData D) (b : SeparableCoeffs D) : Monotone fun p => (R.y b p).re := by
  intro p q hpq
  rcases hpq.lt_or_eq with h | h
  · have := R.sorted b h
    rcases Prod.Lex.lt_iff.1 this with h₁ | ⟨h₁, -⟩
    · exact h₁.le
    · exact h₁.le
  · rw [h]

theorem column_assignment_exists_holds : NearbyMarkedColumnStep := by
  intro hAssembled k d n Q u₀ L a β hCond
  obtain ⟨hPairSpec7, hSideCond⟩ := hCond
  obtain ⟨ha, hβ, -⟩ := id hPairSpec7
  choose tm htm hBetaLtSub using hSideCond
  obtain ⟨-, O₁, hOpenCond, hOpenSpec⟩ := hAssembled.hCellReduction k d Q.toGaloisBasis u₀.1 L a β hPairSpec7
  set O₂ : Set (MarkedPlanePresentation k (d + 2) n) := ⋂ i, (fun w : MarkedPlanePresentation k (d + 2) n => (w.2 i).1.re) ⁻¹'
    Ioo (a (tm i)) (a (tm i + 1))
  have hOpenTwo : IsOpen O₂ := isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)
  have huMem : u₀ ∈ O₂ := mem_iInter.2 fun i => by
    rw [mem_preimage, hBetaLtSub i]; exact hβ _ (htm i)
  refine ⟨Prod.fst ⁻¹' O₁ ∩ O₂, inter_mem (continuous_fst.continuousAt.preimage_mem_nhds hOpenCond)
    (hOpenTwo.mem_nhds huMem), fun u hu => ?_⟩
  obtain ⟨coloring, ⟨-, hColorSpec⟩, hc₀⟩ := hOpenSpec u.toRootMonodromyGood hu.1
  have hReMemIoo : ∀ i, (Q.R'.y (Q.all u) (Q.m u i)).re ∈ Ioo (a (tm i)) (a (tm i + 1)) := fun i => by
    rw [(Q.point u i).1]; exact mem_iInter.1 hu.2 i
  refine ⟨exists_column_assignment_of_monotone_re ha _ (sorted_points_re_monotone _ _) fun p => ?_, fun col ⟨hmono, hcol⟩ => ?_⟩
  · by_cases hp : p ∈ range (Q.j u)
    · obtain ⟨i, rfl⟩ := hp
      refine ⟨coloring i, (hColorSpec i).1, ?_⟩
      rw [Q.branch]; exact (hColorSpec i).2
    · obtain ⟨i, rfl⟩ := (Q.cover u p).1 hp
      exact ⟨tm i, htm i, hReMemIoo i⟩
  have hj : IsMonotoneRootStripAssignment Q.R u.toRootMonodromyGood L a (col ∘ Q.j u) :=
    ⟨hmono.comp (Q.j u).monotone, fun i => ⟨(hcol _).1, by
      have := (hcol (Q.j u i)).2; rwa [Q.branch] at this⟩⟩
  have heq : col ∘ Q.j u = coloring := column_assignment_unique2 ha (fun i => hj.2 i |>.2) fun i => (hColorSpec i).2
  refine ⟨hj, fun i => ?_, fun t ht => ?_⟩
  · rw [strip_index_eq ha (hcol _).2 (hReMemIoo i)]; exact (hBetaLtSub i).symm
  · have := (hc₀ t ht).2.2
    rw [this]
    simp only [← heq, Function.comp_apply]

end ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
