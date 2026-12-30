import AbcConjecture.NumberFields.AllDegrees.Words.Frame.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Words
open AbcFoundations AbcFoundations.WittJets AbcNumberFields.DegreeFree

namespace FrameToUniform

def atoms {α : Type} : LatticeWord α → List α
  | .atom a => [a]
  | .sup x y => atoms x ++ atoms y
  | .inf x y => atoms x ++ atoms y

theorem all_mem_atoms {α : Type} (x : LatticeWord α) : x.All (· ∈ atoms x) := by
  induction x with
  | atom a => exact List.mem_singleton_self a
  | sup x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩
  | inf x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩

end FrameToUniform

open FrameToUniform in
theorem frameToUniform (h₁ : FrameRows) (h₂ : WordNearEq) : FrameToUniform := by
  intro p _ _ W n ζ ξ κ l ι A _ _ _ _ dep Z w σ x hc hZ hw
  obtain ⟨E, hE, near⟩ := hc.transport (τ := fun _ : Fin (atoms x).length => G.BlockVariableName dep) Z (Matrix.of w)
    (fun i => frameShift dep ((atoms x).get i).y)
    (fun i => G.wt dep ((atoms x).get i).s ((atoms x).get i).t) hZ hw fun i => (h₁ p dep _ w).1
  refine ⟨E, hE, (h₂ x (fun a => ξ E (frameShift dep a.y) (G.wt dep a.s a.t))
    (fun a => ξ Z (Matrix.of (G.fr dep a.y w)) (G.wt dep a.s a.t)) (fun a => a.β * σ) ?_).symm⟩
  intro ε hε
  obtain ⟨Φ, -, hΦ, -, -, hn⟩ := near ε hε
  refine ⟨(Φ.app Unit : _), fun u => hΦ Unit u, (all_mem_atoms x).mono fun a ha c => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  have hi := hn i
  rw [← (h₁ p dep ((atoms x).get i).y w).2] at hi
  exact ⟨hi.1 c, hi.2 c⟩

end AbcNumberFields.DegreeFree.Words
