import Goldberg.OriginDown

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

structure Gloss (D I R H M G : Z) : Prop where
  collapse : interpreted D I R
  hull : Hull H M
  range : ∀ u, u ∈ H ↔ ∃ x ∈ I, ev G x = u
  data : ∀ x ∈ I, ∀ y ∈ I, pair x y ∈ R ↔ ev G y ∈ ev G x

namespace Gloss
variable (p' : Gloss D I R H M G)
include p'

theorem points (a : x ∈ I) : ev G x ∈ H := (p'.range _).mpr ⟨_,a,rfl⟩

theorem coincide (a : x ∈ I) (b : y ∈ I) (d : ev G x = ev G y) :
    score D I R x = score D I R y := by
  ext u
  rw [p'.collapse.members _ a,p'.collapse.members _ b]
  apply exists_congr
  intro w
  apply and_congr_right
  intro k
  rw [p'.data _ a _ k,p'.data _ b _ k,d]

theorem faithful (a : x ∈ I) (b : y ∈ I) (d : score D I R x = score D I R y) :
    ev G x = ev G y := by
  suffices ∀ z, ∀ x ∈ I, ∀ y ∈ I, score D I R x = z → score D I R y = z →
      ev G x = ev G y from this _ _ a _ b d rfl
  intro z
  induction z using ZFSet.mem_wf.induction with
  | h z ih =>
    have step (x) (a : x ∈ I) (y) (b : y ∈ I) (s : score D I R x = z)
        (t : score D I R y = z) (u) (j : u ∈ H) (i : u ∈ ev G x) : u ∈ ev G y := by
      obtain ⟨w,k,rfl⟩ := (p'.range _).mp j
      have v : score D I R w ∈ z := s ▸
        (p'.collapse.members _ a _).mpr ⟨_,k,(p'.data _ a _ k).mpr i,rfl⟩
      obtain ⟨r,l,e,g⟩ := (p'.collapse.members _ b _).mp (t.symm ▸ v)
      rw [ih _ v _ k _ l rfl g]
      exact (p'.data _ b _ l).mp e
    intro x a y b s t
    by_contra ne
    obtain ⟨u,j,r⟩ := p'.hull.distinguish (p'.points a) (p'.points b) ne
    exact r ⟨step _ a _ b s t _ j,step _ b _ a t s _ j⟩

theorem member (a : x ∈ I) (b : y ∈ I) :
    pair x y ∈ R ↔ score D I R y ∈ score D I R x := by
  rw [p'.collapse.members _ a]
  refine ⟨fun e => ⟨_,b,e,rfl⟩,?_⟩
  rintro ⟨_,k,e,g⟩
  rw [p'.data _ a _ b,←p'.faithful k b g]
  exact (p'.data _ a _ k).mp e

end Gloss

end
end VerificationMaster.Goldberg
