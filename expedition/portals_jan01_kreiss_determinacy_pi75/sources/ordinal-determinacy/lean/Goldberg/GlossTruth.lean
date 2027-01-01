import Goldberg.Gloss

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

namespace Gloss
variable (b' : Gloss D I R H M G)
include b'

theorem semantics (ψ : Form α) (v : α → Z) (u : InModel I v) :
    Holds (lengthOf D I R) ψ (score D I R ∘ v) ↔ Holds H ψ (ev G ∘ v) := by
  induction ψ with
  | eq i j => exact ⟨b'.faithful (u i) (u j),b'.coincide (u i) (u j)⟩
  | mem i j => exact (b'.member (u j) (u i)).symm.trans (b'.data _ (u j) _ (u i))
  | pred i => exact Iff.rfl
  | neg _ ih => exact not_congr (ih v u)
  | conj _ _ j k => exact and_congr (j v u) (k v u)
  | ex _ ih =>
    constructor
    · rintro ⟨x,i,h⟩
      obtain ⟨a,l,rfl⟩ := (b'.collapse.range _).mp i
      refine ⟨_,b'.points l,?_⟩
      rw [bind_apply] at h ⊢
      exact (ih _ (Limit.in_bind l u)).mp h
    rintro ⟨x,i,h⟩
    obtain ⟨a,l,rfl⟩ := (b'.range _).mp i
    refine ⟨_,(b'.collapse.range _).mpr ⟨_,l,rfl⟩,?_⟩
    rw [bind_apply] at h ⊢
    exact (ih _ (Limit.in_bind l u)).mpr h

theorem bridge (m : ModelsZF D) (i : I ∈ D) (g : G ∈ D) :
    ∃ F ∈ D, Passage (lengthOf D I R) M (ev F) ∧
      (∀ x ∈ I, ev F (score D I R x) = ev G x) ∧
      (∀ y ∈ H, ∃ x ∈ lengthOf D I R, ev F x = y) := by
  let f := fun x => pair (score D I R x) (ev G x)
  let F := im I f
  have l := b'.collapse
  have o : F ∈ D := by
    have k : im I (fun x => pair (ev (graphOn I (score D I R)) x) (ev G x)) ∈ D := by
      have u := l.graph
      apply im_mem m i
      model
    have r : F = im I (fun x => pair (ev (graphOn I (score D I R)) x) (ev G x)) := by
      ext y
      rw [show F = im I f from rfl,im_iff,im_iff]
      apply exists_congr
      intro x
      apply and_congr_right
      intro t
      rw [ev_graph t]
    exact r.symm ▸ k
  have e (x) (a : x ∈ I) : ev F (score D I R x) = ev G x := by
    refine ev_eq (F := F) ?_ ?_
    · intro z u v j k
      obtain ⟨_,s,p⟩ := im_iff.mp j
      obtain ⟨_,t,q⟩ := im_iff.mp k
      obtain ⟨p',rfl⟩ := pair_inj.mp p
      obtain ⟨q',rfl⟩ := pair_inj.mp q
      exact b'.faithful s t (p'.trans q'.symm)
    exact im_iff.mpr ⟨_,a,rfl⟩
  refine ⟨_,o,⟨l.trans,b'.hull.trans,?_,?_⟩,e,?_⟩
  · intro y a
    obtain ⟨x,j,rfl⟩ := (l.range _).mp a
    change ev F (score D I R x) ∈ M
    rw [e _ j]; exact b'.hull.sub (b'.points j)
  · intro n ψ v a
    choose w u k using fun j => (l.range _).mp (a j)
    have p : score D I R ∘ w = v := funext k
    have q : ev G ∘ w = ev F ∘ v :=
      funext fun j => (e _ (u j)).symm.trans (congrArg (ev F) (k j))
    rw [←q,←p]
    exact (b'.semantics ψ w u).trans (b'.hull.elementary.2 n ψ _ (fun j => b'.points (u j)))
  intro y a
  obtain ⟨x,j,rfl⟩ := (b'.range _).mp a
  exact ⟨_,(l.range _).mpr ⟨_,j,rfl⟩,e _ j⟩
end Gloss

end
end VerificationMaster.Goldberg
