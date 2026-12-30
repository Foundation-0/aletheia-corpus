import AbcConjecture.NumberFields.AllDegrees.Words.Correspondence.Statement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointDictionary
open AbcFoundations AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb)

private theorem rel_eval_eq {α L : Type} [Lattice L] [ValLat L] {f g : α → L}
    (h : ∀ x : LatticeWord α, ValLat.val (x.eval f) = ValLat.val (x.eval g)) (x y : LatticeWord α) :
    ValLat.rel (x.eval f) (y.eval f) = ValLat.rel (x.eval g) (y.eval g) := by
  have hxy := h (.inf x y)
  simp only [LatticeWord.eval] at hxy
  simp only [ValLat.rel, h x, hxy]

private theorem isFrame_unitFrame {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] :
    IsFrame (Matrix.of (unitFrame dep p)) := by
  unfold IsFrame
  have hrows : (fun α l => (Matrix.of (unitFrame dep p) α l).coeff 0) =
      fun α => Pi.basisFun (Kb p) (G.BlockVariableName dep) α := by
    funext α l
    by_cases hl : l = α
    · subst hl; simp [unitFrame]
    · simp [unitFrame, hl]
  rw [hrows]
  exact (Pi.basisFun (Kb p) (G.BlockVariableName dep)).linearIndependent

theorem frameReduce : FrameReduce := by
  intro hF hU ι _ _ dep n k hι hdep hk ε hε hε1 h100 hc A ρ v₀ σ₀ hA hv₀ hP p _ _ W ζ ξ σ l B _ _ Z w V y hC hZ hw
    hσ hp
  obtain ⟨E, hE, -⟩ := hC.transport (I := Empty) (τ := fun _ => Unit) Z (Matrix.of w) (fun i => i.elim)
    (fun i => i.elim) hZ hw (fun i => i.elim)
  have hrel := rel_eval_eq (fun x => hF p W n ζ ξ (σ ^ 2) σ l dep Z w E (unitFrame dep p) x hC hZ hw hE
    (isFrame_unitFrame dep p))
  have hbase : baseLength ξ Z w σ ⟨A, ε, hA, hε⟩ = baseLength ξ E (unitFrame dep p) σ ⟨A, ε, hA, hε⟩ := hrel _ _
  obtain ⟨h1, h2⟩ := hU dep n k hι hdep hk ε hε hε1 h100 hc A ρ v₀ σ₀ hA hv₀ hP p W ζ ξ σ l E y hC hE hσ hp
  refine ⟨hbase ▸ h1, fun x x' hx hx' hk' => ?_⟩
  rw [hbase]
  convert h2 x x' hx hx' hk' using 3
  exact hrel _ _

end AbcNumberFields.DegreeFree.Words.WittPointDictionary
