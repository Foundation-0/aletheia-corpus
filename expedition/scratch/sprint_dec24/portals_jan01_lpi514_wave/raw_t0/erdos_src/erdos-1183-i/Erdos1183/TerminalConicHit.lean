import Erdos1183.TerminalConicSquare
import Erdos1183.TerminalConicStraight

/-! A triple of common letters supplies two independent reference
directions. The scaled vertical slope must be nonzero modulo some
slot, even when the horizontal spacing is unrestricted. -/

namespace Erdos1183.Terminal.Conic
open Finset Angle Row Slot
open scoped Classical

variable {γ ι : Type*} [Fintype ι] {s N : ℕ} {M : ℤ} {key : ℤ → γ}
variable {G : Sheet} {p q r : Point} {a b e : Line}

theorem Broad.budget_near (H : Broad s N M) : 3*(N:ℤ) ≤ (N:ℤ)^2 := by
  have hm := H.size
  nlinarith only [hm]

theorem witness (U : Frame ι M key) (he : G.Match s key e)
    (hn : G.site e.1 ≠ G.site e.2) :
    ∃ i, ¬ (radix (U.data i).p:ℤ) ∣ G.diff (U.data i).D e := by
  by_contra! h
  have hh : (G.pair e).offset = 0 := by
    rw [U.sum (G.pair e) he.2.2]
    apply sum_eq_zero
    intro i _
    have hz := Pair.zero (a := G.pair e) (radix_pos (U.data i).control.prime) (h i)
    rw [Channel.weight,hz,mul_zero]
  exact hn (sub_eq_zero.mp hh).symm

structure Hit (G : Sheet) (key : ℤ → γ) (s : ℕ) (p q r : Point) : Prop where
  pq : G.Match s key (p,q)
  pr : G.Match s key (p,r)
  apart : G.site p ≠ G.site q
  left : p.1 < q.1
  right : q.1 < r.1

namespace Hit
variable (h : Hit G key s p q r) (H : Broad s N M) (U : Frame ι M key)
include h H

theorem gapsN : Gaps (N:ℤ) (q.1-p.1) (r.1-q.1) := by
  have ht := H.side h.pr.1 h.pr.2.1
  have hh : |r.1-p.1| ≤ (N:ℤ) := ht.1
  exact ⟨sub_pos.mpr h.left,sub_pos.mpr h.right,
    by rw [abs_le] at hh;omega⟩

theorem gaps : Gaps M (q.1-p.1) (r.1-q.1) := by
  have hn : (N:ℤ) ≤ M := by simpa using H.room_at (k := 1) (by decide)
  exact ⟨(h.gapsN H).left,(h.gapsN H).right,(h.gapsN H).total.trans hn⟩

include U

theorem slope_nonzero :
    ∃ i, ¬ (radix (U.data i).p:ℤ) ∣ (G.model (U.data i).D (p,q) (p,r)).rise := by
  obtain ⟨i,hi⟩ := witness U h.pq h.apart
  refine ⟨i,fun he => hi ?_⟩
  refine straight (h.gaps H) (U.agree (G.pair (p,q)) h.pq.2.2 i)
    (U.agree (G.pair (p,r)) h.pr.2.2 i) rfl ?_
  rw [show q.1-p.1+(r.1-q.1) = r.1-p.1 by ring]
  exact he

theorem slope_near (i : ι) :
    NearZero (U.data i).b ((N:ℤ)^2*(U.data i).L) (G.model (U.data i).D (p,q) (p,r)).rise := by
  let C := U.data i
  have hn : NearZero C.b C.L ((G.pair (p,r)).g C.D) :=
    near C (U.agree (G.pair (p,r)) h.pr.2.2 i)
  have hn' := near C (U.agree (G.pair (p,q)) h.pq.2.2 i)
  have ht := mix_near (H.side h.pq.1 h.pq.2.1).1 (H.side h.pr.1 h.pr.2.1).1
    (show |(0:ℤ)| ≤ (N:ℤ) by simp) hn hn' hn
  rw [mix,zero_mul,sub_zero] at ht
  exact enlarge ht (mul_le_mul_of_nonneg_right H.budget_near C.control.lpos.le)

theorem independent : area (p,q) (p,r) ≠ 0 := by
  intro he
  have ht : (q.1-p.1)*(G.pair (p,r)).offset =
      (r.1-p.1)*(G.pair (p,q)).offset + 0*(G.pair (p,r)).offset := by
    simp only [Sheet.pair,Pair.offset,Sheet.site,dot,Sheet.slope]
    simp only [area,det,direction] at he
    linear_combination G.rise*he
  obtain ⟨i,hi⟩ := h.slope_nonzero H U
  have hv := mix_zero (A := G.pair (p,r)) (B := G.pair (p,q)) (C := G.pair (p,r))
    (H.side h.pq.1 h.pq.2.1).1 (H.side h.pr.1 h.pr.2.1).1
    (show |(0:ℤ)| ≤ (N:ℤ) by simp)
    (H.budget_near.trans (H.room_at (by decide))) ht
    (U.agree _ h.pr.2.2 i) (U.agree _ h.pq.2.2 i) (U.agree _ h.pr.2.2 i)
  rw [mix,zero_mul,sub_zero] at hv
  have hz : (G.model (U.data i).D (p,q) (p,r)).rise = 0 := hv
  exact hi (by rw [hz]; exact dvd_zero _)

end Hit
end Erdos1183.Terminal.Conic
