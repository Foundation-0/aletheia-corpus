import Descent.Lower

namespace VerificationMaster.Descent
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z : Z}
set_option maxHeartbeats 1700000

open Exclusion
namespace Charts
variable (h : Charts D K L N T)
include h

theorem no_drop (o : K.IsOrdinal) (u : IsMeasure D L U) (v : IsMeasure D L V)
    (d : NoLimit D K L N U) (c : Coupling D (prod K K) (prod K K)
      (mix D (prod K K) U T) (mix D (prod K K) V T) Q P) :
    ¬ AE (mix D (prod K K) U T) fun z => AE (ev Q z) fun y => left y ∈ left z := by
  intro low
  have m := h.zf
  have k := dom h.base
  have x := mixed m u h.square h.list
  have y := mixed m v h.square h.list
  have q := projected m k c.row
  have p := c.row.1
  have w := q.1
  have b := left_fn m
  have g := mix_fn m k w
  have f := h.list.1
  let F := graphOn L fun a => mix D K (ev T a) (project D K Q)
  have a : Family D L K F := family_graph m h.source (g.use (by model))
    (fun _ i => mixed m (h.list.atIndex i) k q)
  apply d F a
  · have r := (mix_ae m u h.square h.list (p := fun z => AE (ev Q z) fun y =>
      left y ∈ left z) (by model)).mp low
    refine r.mono u ?_
    intro i t l
    unfold F
    rw [ev_graph t]
    apply h.lower q t
    refine l.mono (h.list.atIndex t) ?_
    intro z hz s
    have a := first hz
    have ha : left z ∈ powers D K :=
      mem_powers.mpr ⟨m.trans _ k a,o.subset_of_mem a⟩
    exact (project_iff hz ha).mpr s
  intro A t
  have a' := (mem_powers.mp t).1
  have r := c.marginal m x y (p := fun z => left z ∈ A) (by model)
  rw [h.left_mixed v (p := fun i => i ∈ A) (by model),
    mix_ae m u h.square h.list (by model)] at r
  refine Iff.trans (Iff.trans ⟨AE.of_mem,fun a => a.to_mem h.base t⟩ r.symm) ?_
  apply AE.congr u
  intro i e
  unfold F
  rw [ev_graph e,mix_iff t]
  exact AE.congr (h.list.atIndex e) fun _ hz => (project_iff hz t).symm

theorem synced (o : K.IsOrdinal) (u : IsMeasure D L U) (v : IsMeasure D L V)
    (d : NoLimit D K L N U) (e : NoLimit D K L N V)
    (c : Coupling D (prod K K) (prod K K)
      (mix D (prod K K) U T) (mix D (prod K K) V T) Q P) :
    AE (mix D (prod K K) U T) fun z => AE (ev Q z) fun y => left y = left z := by
  have m := h.zf
  have r := mixed m u h.square h.list
  have s := mixed m v h.square h.list
  have l := h.no_drop o u v d c
  have a := h.no_drop o v u e (c.symm m r s)
  have b := left_fn m
  have q := c.row.1
  have t := mt (c.flip m r s (E := fun z y => left z ∈ left y) (by unfold Pred₂; model)).mp a
  refine ((AE.other l m r (by model)).and r (AE.other t m r (by model))).mono r ?_
  intro z hz a
  have y := m.trans _ (dom r) hz
  have w := c.row.atIndex hz
  refine ((AE.other a.1 m w (by model)).and w (AE.other a.2 m w (by model))).mono w ?_
  intro y hy p
  exact ((o.mem (first hy)).mem_trichotomous (o.mem (first hz)) |>.resolve_left p.1).resolve_right p.2

end Charts

end
end VerificationMaster.Descent
