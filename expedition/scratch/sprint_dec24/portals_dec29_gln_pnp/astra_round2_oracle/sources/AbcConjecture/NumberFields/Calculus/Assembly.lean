import AbcConjecture.NumberFields.Calculus.LocalAlgebraStatements
import AbcConjecture.NumberFields.Calculus.UniformStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

theorem exists_fitting_admissible_index_of_parts (hf : C8f) (hv : C8v) (hs : C8s) (h11 : CountExceedsError) : C8b := by
  intro ι κ φ _ _ _ n s k c1 c2 c3 c4 c5 c6 Q J z ρ u g τ γ hJ hH
  have hJpos : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos Q) (one_le_sizeBound k)) hJ
  obtain ⟨hz, hρ, hu⟩ := hH
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ lp (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h hJpos
    linarith [(hz l).1], (hz l).2⟩
  obtain ⟨x, hA, hG, hinc⟩ := hf ι φ s k c1 c3 (by omega) c6 g τ γ (fun j f => lp (eval z (u j f)) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hu j hj).1 f).2.1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hJpos.le, by
      rw [div_le_iff₀ hJpos]; linarith [((hu j hj).1 f).2.2.2]⟩, (hu j hj).2.2.1, (hu j hj).2.2.2⟩)
  exact ⟨x, hv hs h11 ι κ φ n s k c1 c2 c3 c4 c5 c6 Q J z ρ u g τ γ x hJ ⟨hz, hρ, hu⟩ hA
    (fun i f hi => ((hinc i f).1 hi).2), hA, hG⟩

theorem cMain_of (h1 : C1) (h1e : C1e) (h1f : C1f) (h2 : C2) (h8a : TemplatesWellFormed) (h8f : C8f) (h8v : C8v) (h8s : C8s) (h9 : C9) (h10 : RulesAtCongruentValuation) (h10e : LastStageVanishes)
    (h11 : CountExceedsError) : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), UniformCalculusStatement ι κ φ n s k := by
  intro ι κ φ _ _ _ n s k c1 c2 c3 c4 c5 c6
  obtain ⟨hk, hwf⟩ := h8a ι κ φ n s k c1 c2 c3 c4 c5 c6
  refine ⟨templateList ι κ φ n s k, ?_, ?_⟩
  · intro T hT
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hT
    exact ⟨hwf x, hk, le_rfl⟩
  · intro Q J z ρ u g τ γ hJ hH
    obtain ⟨x, hV, hF⟩ := exists_fitting_admissible_index_of_parts h8f h8v h8s h11 ι κ φ n s k c1 c2 c3 c4 c5 c6 Q J z ρ u g τ γ hJ hH
    refine ⟨indexedTemplate ι κ φ n s k x, List.mem_map.2 ⟨x, by simp, rfl⟩, yv (s := s) (k := k) n z ρ u, hV, ?_⟩
    intro p _ N hp hN hN3 hR
    exact h10e h1 h1e h1f h2 h9 h10 h11 ι κ φ n s k c1 c2 c3 c4 c5 c6 z ρ u g τ γ x p N _ _
      (fun i f => lp (eval z (u i f)) / J) (fun c => ⟨(hH.2.1 c).1.1, by rw [(hH.2.1 c).2]; exact dvd_zero _⟩)
      (fun j hj f => ((hH.2.2 j hj).1 f).1.1) hp hN hN3 (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hF.2 hR hF.1

theorem calcOf_sizeBound_of_stages (h1 : C1) (h1e : C1e) (h1f : C1f) (h2 : C2) (h8a : TemplatesWellFormed) (h8f : C8f) (h8v : C8v) (h8s : C8s) (h9 : C9) (h10 : RulesAtCongruentValuation) (h10e : LastStageVanishes)
    (h11 : CountExceedsError) : CalcOf szC :=
  calcOf_of (cMain_of h1 h1e h1f h2 h8a h8f h8v h8s h9 h10 h10e h11)

theorem calcOf_sizeBound_of_local_lemmas (h1 : C1) (h1e : C1e) (h1f : C1f) (h2 : C2) (h8a : TemplatesWellFormed) (h8f : C8f) (h8v : C8v) (h8s : C8s)
    (h9of : StageProductMemOfParts) (h9c : C9c) (h9d : C9d) (h9Y : C9Y) (h9pi : UniformizerPowMem) (h9cp : TaylorExpansionAtCopy) (h10 : RulesAtCongruentValuation) (h10e : LastStageVanishes) (h11 : CountExceedsError) :
    CalcOf szC :=
  calcOf_sizeBound_of_stages h1 h1e h1f h2 h8a h8f h8v h8s (h9of h1f h11 h9c h9d h9Y h9pi h9cp) h10 h10e h11

end AbcNumberFields.BlockC
