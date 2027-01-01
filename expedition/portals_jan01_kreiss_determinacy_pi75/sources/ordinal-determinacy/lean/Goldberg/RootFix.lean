import Goldberg.Subcollapse

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}

variable {f : Z → Z}

theorem Passage.fixed_part (ps : Passage N M f) (i : y ∈ N)
    (k : ∀ x ∈ f y, x ∈ N ∧ f x = x) : f y = y := by
  ext x
  constructor
  · intro e
    have b := k _ e
    exact (ps.elem.mem b.1 i).mpr (by rw [b.2]; exact e)
  intro e
  have a := ps.source _ i e
  have b := (ps.elem.mem a i).mp e
  have d := ps.inject (k _ b).1 a (k _ b).2
  rwa [d] at b

theorem Passage.fills (ps : Passage N M f) (r : OntoPart N H f)
    (s : X.IsTransitive) (a : X ⊆ H) (i : x ∈ X) : x ∈ N ∧ f x = x := by
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    obtain ⟨y,t,e⟩ := (r _).mp (a i)
    have l : f y = y := by
      apply ps.fixed_part t
      rw [e]
      exact fun _ j => ih _ j (s _ i j)
    rw [← e,l]
    exact ⟨t,l⟩

theorem Passage.down_same_seed (ps : Passage N M f) (r : OntoPart N H f)
    (s : X.IsTransitive) (a : X ⊆ H) (b : X ∈ H) : X ∈ N ∧ f X = X := by
  obtain ⟨y,t,e⟩ := (r _).mp b
  have l := ps.fixed_part t (by rw [e]; exact fun _ i => ps.fills r s a i)
  rw [←e,l]
  exact ⟨t,l⟩

end
end VerificationMaster.Goldberg
