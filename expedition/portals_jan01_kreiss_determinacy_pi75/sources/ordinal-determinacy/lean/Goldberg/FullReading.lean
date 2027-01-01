import Goldberg.PlayBook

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
variable {key : TruthKey}

theorem Reading.congr (h : Reading φ z dd M I f) (e : ∀ x ∈ I, g x = f x) :
    Reading φ z dd M I g := by
  have a := e _ h.seed
  have b := e _ h.high
  have i := e _ h.domain
  have k := e _ h.history
  refine ⟨h.seed,h.high,h.domain,h.history,?_,?_,?_,?_,?_,?_⟩
  · rw [a,b,i,k]; exact h.first
  · rw [a]; exact h.numbers
  · rw [a]; exact h.reals
  · rw [a]; exact h.inside
  · rw [a]; exact h.onto
  intro x u
  rw [e _ u,contextOf,a,b,i,k]
  exact h.define _ u

theorem Joined.book (v : Joined φ z dd D A J K (Cantor D) R) (m : ModelsZF D)
    (w : Fn D dd.parameter) (u : ∀ y ∈ Cantor D, ∃ x ∈ Cantor D, dd.parameter x = y)
    (k : SimpleKeys D key)
    (q : ∀ p ∈ A, CheckTable key (region p) (claims p) (spaceOf D p) (location D p)) :
    FullBook D φ dd key z R (lengthOf D (Cantor D) R)
      (graphOn (Cantor D) (score D (Cantor D) R)) := by
  have b := v.reading
  have t := v.realizes
  have l := v.assembled.interpreted m
  have r := l.target
  have h := b.first
  refine ⟨r,l.graph,v.assembled.2.2.1,w,k,?_,?_,?_,b.congr (fun _ i => ev_graph i),?_⟩
  · rw [ev_graph b.seed]
    ext y
    constructor
    · intro s
      exact mem_powers.mpr ⟨m.trans _ (m.trans _ r h.seed) s,b.reals _ s⟩
    intro s
    obtain ⟨_,i,rfl⟩ := u _ s
    exact b.inside _ i
  · intro y s
    obtain ⟨_,i,rfl⟩ := (l.range _).mp s
    exact ⟨_,i,ev_graph i⟩
  · intro x i y j
    rw [ev_graph i,ev_graph j]
    exact (t.member i j).symm
  intro n f d ψ
  obtain ⟨p,a,g,e⟩ := v.assembled.contains d
  obtain ⟨x,y,z⟩ := q _ a _ f g ψ
  have eq : ev (graphOn (Cantor D) (score D (Cantor D) R)) ∘ f =
      score D (Cantor D) R ∘ f := funext fun i => ev_graph (d i)
  refine ⟨e.1 x,e.1 y,?_⟩
  rw [eq]
  exact (t.elementary ψ a e g).symm.trans (z.trans (e.2 _ x _ y).symm)

end
end VerificationMaster.Goldberg
