import Foundations.RaceChoose

/-! Moving the ranked position to the next even model preserves its
length and the options at the already selected proposal. -/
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
variable {s : Frame} {b : Bid} {r : Deck} {y I J H L : Z}

theorem Ready.image (h : Ready M P r) (u : World M P y)
    (e : Elementary (fun _ => False) r.Q y j) : Ready M P (r.map y j) :=
  ⟨u,h.board.image u.model.1 e⟩

theorem map_root {Q : Z} (m : ModelsZF Q) (t : y.IsTransitive)
    (e : Elementary (fun _ => False) Q y j) : j root = root := by
  have a := Copy.number e m t 0
  simp only [natZ,Nat.cast_zero,Ordinal.toZFSet_zero] at a
  unfold root
  rw [e.ordered m.trans t m.empty m.empty (m.ordered m.empty m.empty),a]

namespace On
variable (h : On M P X n s) (u : World M P y)
    (e : Elementary (fun _ => False) s.d.Q y j)
include h u e

theorem image (a : j X = X) : On M P X n (s.map y j) := by
  have m := h.model
  have q := u.model.1
  have z := h.ready.board
  have l := (e.mem h.visible z.top).mp h.letter
  rw [a] at l
  have i := (e.mem (m.trans _ z.tree h.start) z.tree).mp h.start
  rw [map_root m q.trans e] at i
  refine ⟨⟨h.ready.image u e,l,i,e.maps h.board,e.maps h.ranks,?_⟩,
    (e.mem h.position h.board).mp h.pos,?_,?_⟩
  · have p : RankedRule y (j omegaZ) (j (natZ 0)) (j s.d.K) (j X)
        (j s.d.D) (j s.d.R) (j s.B) (j s.F) :=
      ((Race.rule_code (0 : Fin 8) 1 2 3 4 5 6 7).transfer e m.trans q.trans
        ![omegaZ,natZ 0,s.d.K,X,s.d.D,s.d.R,s.B,s.F] (by
          intro k; fin_cases k
          exact m.omega_mem; exact natZ_mem m 0; exact z.top; exact h.visible; exact z.rows
          exact z.moves; exact h.board; exact h.ranks)).mp h.rule
    rw [Copy.omega e m q.trans,Copy.number e m q.trans,a] at p
    exact p
  · have p := e.entry m.trans q.trans h.ranks h.ord
    rw [e.ordered m.trans q.trans h.board h.position (m.ordered h.board h.position)] at p
    exact p
  have p : IsFunc (j (natZ n)) (j s.d.K) (j s.p) :=
    ((Expressible.mapping (0 : Fin 3) 1 2).transfer e m.trans q.trans
      ![natZ n,s.d.K,s.p] (by
        intro k; fin_cases k; exact natZ_mem m _; exact z.top; exact h.position)).mp h.len
  rw [Copy.number e m q.trans] at p
  exact p

theorem options (a : j X = X) (c : Chosen X s b) :
    Options y omegaZ (natZ 0) (j s.d.K) X (j s.B) (j s.F) (j s.p) (j s.a) (j b.v) := by
  have m := h.model
  have t := u.model.1.trans
  have k := h.ready.board.top
  have p : Options y (j omegaZ) (j (natZ 0)) (j s.d.K) (j X)
      (j s.B) (j s.F) (j s.p) (j s.a) (j b.v) :=
    ((options_code (0 : Fin 9) 1 2 3 4 5 6 7 8).transfer e m.trans t
      ![omegaZ,natZ 0,s.d.K,X,s.B,s.F,s.p,s.a,b.v] (by
        intro i; fin_cases i
        exact m.omega_mem; exact natZ_mem m 0; exact k; exact h.visible
        exact h.board; exact h.ranks; exact h.position; exact h.rank
        exact m.trans _ k (proposal_mem h.cut _ _ c.low c.arg))).mp c.force
  rwa [Copy.omega e m t,Copy.number e m t,a] at p

theorem proposal (c : Chosen X s b) :
    j b.v = Stretch.proposal b.i b.k (j b.I) (j b.A) := by
  have m := h.model
  have t := u.model.1.trans
  have k := h.ready.board.top
  have i := m.trans _ k c.low
  have a := m.trans _ k c.arg
  have r := natZ_mem m b.i
  have w := natZ_mem m b.k
  unfold Bid.v Stretch.proposal
  rw [e.ordered m.trans t (m.ordered r w) (m.ordered i a)
        (m.ordered (m.ordered r w) (m.ordered i a)),
      e.ordered m.trans t r w (m.ordered r w),e.ordered m.trans t i a (m.ordered i a),
      Copy.number e m t,Copy.number e m t]

end On

end
end UniversalDet.Foundations.Race
