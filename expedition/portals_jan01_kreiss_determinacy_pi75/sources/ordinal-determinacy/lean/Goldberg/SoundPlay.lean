import Goldberg.Checks

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}

variable {key : TruthKey}

def issued (D L : Z) (E : Z → Z → Z → Prop) (f g : Z → Z) (z : Z) :=
  ∃ x ∈ Cantor D, arg D x = z ∧ CanPlay D L (trial D E f g) x

theorem issued_positive (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (p : Positive D (trial D E f g)) :
    ∃ K, Bound D K ∧ ∀ L, Bound D L → K ⊆ L → Positive D (issued D L E f g) := by
  obtain ⟨K,k,h⟩ := mixed_game m dc ad p
  refine ⟨K,k,?_⟩
  intro L d b
  have a := extend_pos m (top m)
  have c := (param_cont (A₀ := extend D fun _ => True) m)
  have u := (decide_eq m a (c.col_k m 1) (arg_cont m)).1
  have v := Project.restrict m a (h _ d b) c c
  have r := some_real m (p₂ := fun z x => arg D x = z ∧ CanPlay D L (trial D E f g) x)
    (u.and m v)
  exact Positive.iff r fun _ _ => ⟨fun i => i.2,fun i => ⟨trivial,i⟩⟩

theorem issued_sound (d : Bound D L) (dc : DC D) (v : Fn D f) (w : Fn D g)
    (s : ∀ y ∈ Cantor D, ∃ x ∈ Cantor D, dd.parameter x = y)
    (h : issued D L (Account D φ dd key) f g z) :
    ∃ M ∈ D, ∃ T ∈ D, ∃ I ∈ D, ∃ H ∈ D, Origin φ M (Cantor D) z T I H ∧
      entryAt φ (Cantor D) z (strata (Cantor D) T) ∧
      ∀ t ∈ T, ¬ entryAt φ (Cantor D) z (strata (Cantor D) t) := by
  obtain ⟨_,_,rfl,B,u,a,b,rfl⟩ := h
  have i : a ∈ strand D B (arg D (left a)) := mem_sep.mpr ⟨b,rfl⟩
  have e := records_grow d v w u i
  have c := records_sound d v w u i
  obtain ⟨_,j,_,l,_,r,_,k,o,_,t⟩ := first_witness e dc c (fun y z => by
    obtain ⟨_,t,rfl⟩ := s _ z
    obtain ⟨_,p,q⟩ := records_cover d u i _ t
    exact ⟨_,p,_,q,rfl⟩)
  exact ⟨_,j,_,l,_,r,_,k,o,t⟩

end
end VerificationMaster.Goldberg
