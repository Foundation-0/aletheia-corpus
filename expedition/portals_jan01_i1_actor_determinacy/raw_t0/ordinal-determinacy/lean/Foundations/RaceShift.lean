import Foundations.RaceTransport

/-! A request in the host selects a local power-set map. The
corresponding full shift puts the requested point into the image. -/
namespace UniversalDet.Foundations.Race
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M P X Y Z' : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}
open Program Auxiliary
variable {Λ Γ : Type 1}

structure Request (M P Q : Z) (r : Deck) (I A z : Z) : Prop where
  src : World M P Q
  host : Ready M P r
  lo : I ∈ Q
  rich : Lift.Rich Q I
  same : ambient Q I = ambient r.Q I
  present : Stretch.Presents r.K omegaZ (pair I A) z

structure Motion (M P Q : Z) (r : Deck) (I A z y : Z) (j : Z → Z) : Prop where
  dst : World M P y
  move : Band.Move M Q r.Q y I (j I) j
  small : j I ∈ r.K
  point : z ∈ j A
  sub : j A ⊆ j I

def pickMap : Batch (Fin 3) 2 := fun W v w =>
  Level (v 0) (w 0) ∧ Codes W (v 0) (w 0) (v 1) (w 1) ∧ v 2 ∈ w 1

theorem pick_code : Block.Code pickMap := by
  intro β f g
  unfold pickMap
  apply Expressible.conj (level_code _ _)
  apply Expressible.conj (codes_code _ _ _ _)
  firstOrder

namespace Request
variable {Q I A z J B : Z} {r : Deck} (h : Request M P Q r I A z)
include h

theorem inputs : InModel r.K ![omegaZ,pair I A,z] := by
  obtain ⟨_,i,_,b,_,⟨_,s,_,a,e,_⟩,f⟩ := h.present
  have k := h.host.board.cut
  intro n; fin_cases n
  · exact k.omega_mem
  · exact e.symm ▸ k.ordered (k.trans _ i s) (k.trans _ i a)
  exact k.trans _ b f

theorem demand (d : Base M P) (a : J ∈ r.K) (b : B ∈ r.K) (t : Level omegaZ J)
    (c : Codes r.K omegaZ J (pair I A) B) : Demand M P Q r.Q r.K I A J B := by
  have f := h.host.board
  have v := target_rich f.model f.top f.deep h.same h.rich a b t c
  obtain ⟨_,_,_,g,e,_,w⟩ := c
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact ⟨d,h.src,h.host.world,f.top,f.deep,h.lo,a,f.cut.trans _ a g,b,
    h.rich.level,v,h.same,w⟩
end Request

variable {d : Stream M P Λ} {q i a z : Λ → Z} {r : Λ → Deck}

theorem shift (cq : Can d q) (ck : Can d (fun l => (r l).K)) (ci : Can d i)
    (ca : Can d a) (cz : Can d z) (p : ∀ l, Request M P (q l) (r l) (i l) (a l) (z l)) :
    ∃ (y : Λ → Z) (j : Λ → Z → Z), Can d y ∧ Can d (fun l => graphOn (q l) (j l)) ∧
      ∀ l, Motion M P (q l) (r l) (i l) (a l) (z l) (y l) (j l) := by
  obtain ⟨w,c,t⟩ := query (v := fun l => ![omegaZ,pair (i l) (a l),z l]) ck (by
    intro n; fin_cases n; exact d.lit d.base.inner.1.omega_mem; exact ci.pair ca; exact cz)
    pick_code (fun l => (p l).host.board.cut.trans) (fun l => (p l).inputs) (by
      intro l
      obtain ⟨J,u,B,b,h,e,f⟩ := (p l).present
      exact ⟨![J,B],by intro n; fin_cases n; exact u; exact b,h,e,f⟩)
  obtain ⟨y,j,u,v,h⟩ := compute cq ck ci ca (c 0) (c 1) (fun l =>
    (p l).demand d.base ((t l).1 0) ((t l).1 1) (t l).2.1 (t l).2.2.1)
  refine ⟨y,j,u,v,?_⟩
  intro l
  obtain ⟨o,m,f⟩ := h l
  have g := m.step.support
  refine ⟨o,g.symm ▸ m,?_,?_,?_⟩
  · rw [g]; exact (t l).1 0
  · rw [f]; exact (t l).2.2.2
  rw [g,f]
  obtain ⟨_,_,_,_,_,_,s⟩ := (t l).2.2.1
  exact fun _ i => s.2.2.1 _ i

end
end UniversalDet.Foundations.Race
