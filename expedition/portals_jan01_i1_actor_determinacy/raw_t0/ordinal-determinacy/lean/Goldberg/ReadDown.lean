import Goldberg.FixedInputs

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
open Foundations Construct
variable {α β : Type} {d' : α → Z} {T' : Z}

theorem Passage.read_down (ps : Passage M N f) (l : Reading φ z dd N J g)
    (k : I ⊆ J) (a : Includes dd z I H (g dd.base))
    (r : ∀ y, y ∈ H ↔ ∃ x ∈ M, f x = y)
    (j : ∀ x ∈ I, h x ∈ M) (e : ∀ x ∈ I, f (h x) = g x) :
    Reading φ z dd M I h := by
  obtain ⟨_,t,y⟩ := (r _).mp a.numbers
  have w := ps.hit_omega t y
  have ω := ps.omega w
  have u := j _ a.seed
  have z' := ps.reflect_real w (l.reals _ l.first.input) ((r _).mp a.input)
  have b := e _ a.seed
  have i := e _ a.high
  have d := e _ a.domain
  have c := e _ a.history
  have localReal (x) (t : x ∈ I) := ps.reflect_real w
    (l.reals _ (l.inside _ (k t))) ((r _).mp (a.params _ t))
  refine ⟨a.seed,a.high,a.domain,a.history,ps.origin_down u z'.1 (j _ a.high)
    (j _ a.domain) (j _ a.history) ?_,?_,?_,?_,?_,?_⟩
  · rw [b,z'.2,i,d,c]
    exact l.first
  · rw [ps.elem.mem w u,ω,b]; exact l.numbers
  · intro x s
    have t := ps.source _ u s
    exact (ps.real_back w t (l.reals _ (b ▸ (ps.elem.mem t u).mp s))).1
  · intro x s
    rw [ps.elem.mem (localReal _ s).1 u,(localReal _ s).2,b]
    exact l.inside _ (k s)
  · intro x s
    have t := ps.source _ u s
    have q : f x ∈ g dd.base := b ▸ (ps.elem.mem t u).mp s
    have p := (ps.real_back w t (l.reals _ q)).2
    exact a.reach _ ((r _).mpr ⟨_,t,p⟩) (p ▸ q)
  intro x s
  have q : InModel M (contextOf dd z h x) := by
    intro p; fin_cases p
    · exact u
    · exact z'.1
    · exact j _ a.high
    · exact j _ a.domain
    · exact j _ a.history
    exact (localReal _ s).1
  have eq : f ∘ contextOf dd z h x = contextOf dd z g x := by
    funext p; fin_cases p
    · exact b
    · exact z'.2
    · exact i
    · exact d
    · exact c
    exact (localReal _ s).2
  apply ps.reflect_name q (j _ s)
  rw [e _ s,eq]
  exact l.define _ (k s)

end
end VerificationMaster.Goldberg
