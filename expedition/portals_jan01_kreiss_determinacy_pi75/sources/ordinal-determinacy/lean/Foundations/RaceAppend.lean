import Foundations.RaceLetter

/-! Extending the history keeps the earlier entries unchanged and
records a strictly lower rank in the next even model. -/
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

def State.append (c : State) (t : Round) (x q b : Z) : State :=
  ⟨(t.frame c).push q b,c.n + 1,insert (pair (natZ c.n) (t.past c x).pack) c.cache,
    fun i => if i = c.n then t.past c x else c.past i⟩

theorem length_eq {K p : Z} {m : ℕ}
    (a : IsFunc (natZ n) K p) (b : IsFunc (natZ m) K p) : n = m := by
  obtain ⟨i,rfl,rfl⟩ := posZ_onto a
  obtain ⟨l,rfl,g⟩ := posZ_onto b
  rw [posZ_injective g]

theorem below {Q R I J : Z} (h : ambient Q J = ambient R J)
    (t : Level omegaZ J) (i : I ∈ J) : ambient Q I = ambient R I := by
  have y {x : Z} (s : x ∈ I.powerset) : x ∈ J.powerset :=
    mem_powerset.mpr (fun _ k => t.trans _ i (mem_powerset.mp s k))
  ext x
  constructor
  · intro u
    obtain ⟨s,w⟩ := mem_inter.mp u
    have k : x ∈ ambient Q J := mem_inter.mpr ⟨y s,w⟩
    rw [h] at k
    exact mem_inter.mpr ⟨s,(mem_inter.mp k).2⟩
  intro u
  obtain ⟨s,w⟩ := mem_inter.mp u
  have k : x ∈ ambient R J := mem_inter.mpr ⟨y s,w⟩
  rw [← h] at k
  exact mem_inter.mpr ⟨s,(mem_inter.mp k).2⟩

structure Advance (M P X : Z) (c : State) (t : Round) (x q b : Z) : Prop where
  pre : Prepared M P X c t
  letter : x ∈ X
  lower : LowerTo c t x q b

namespace Advance
variable {c : State} {t : Round} {x q b : Z} {i : ℕ} (d : Advance M P X c t x q b)
include d

theorem push :
    IsFunc (natZ (c.n + 1)) (t.j c.s.d.K) q ∧ t.j c.s.p ⊆ q ∧
      pair (natZ c.n) (t.past c x).note ∈ q := by
  have h := d.pre
  have u := h.target
  obtain ⟨_,_,_,z,_,a,n,i,f,k,_,s,g,j,r⟩ := d.lower
  obtain ⟨m,rfl⟩ := omegaZ_cases i
  have e := length_eq f u.len
  subst m
  obtain rfl := (succ_iff _ _).mp s
  obtain rfl := (record_iff u.cut h.member (u.cut.trans _ u.letter d.letter)).mp a
  exact ⟨g,fun _ p => j _ p,r⟩

theorem on : On M P X (c.n + 1) ((t.frame c).push q b) := by
  obtain ⟨a,_,⟨_,_,rfl,e⟩,_⟩ := d.lower
  have h := d.pre.target
  exact ⟨⟨h.ready,h.letter,h.start,h.board,h.ranks,h.rule⟩,a,e,d.push.1⟩

theorem same {I : Z} (i : I ∈ t.j t.b.I) : ambient t.r.d.Q I = ambient t.y I := by
  have y := d.pre.action.move
  have h := y.shift
  exact common h.host.1 h.target.1 h.hi h.bound h.cod y.rich i

theorem store : Stored M P ((t.frame c).push q b) c.n (t.past c x) := by
  have h := d.pre
  have a := h.ans
  have i := h.action.sub h.action.point
  exact ⟨h.landed.ready,h.landed.node,a.1,a.2.1,h.landed.ready.board.answer_rich a,
    a.2.2.2.2.2.2.2,d.same (fst_in h.action.move.rich.level.trans i),d.push.2.2⟩

theorem preserve (l : i < c.n) : Stored M P ((t.frame c).push q b) i (c.past i) := by
  have h := d.pre
  have a := h.src.valid i l
  have m := h.chosen
  have z := h.action.move
  have v := (h.src.covers m l).2
  have e := (below h.landed.same m.dom v).trans (d.same (z.rich.level.trans _ z.shift.mid v))
  refine ⟨a.ready,a.node,a.low,a.arg,a.rich,a.decode,a.same.trans e,d.push.2.1 ?_⟩
  have u := h.src.on
  have r := (z.step.elem.mem (u.model.trans _ u.position a.entry) u.position).mp a.entry
  rwa [z.step.fixes _ (m.cover a.entry)] at r

end Advance
end
end UniversalDet.Foundations.Race
