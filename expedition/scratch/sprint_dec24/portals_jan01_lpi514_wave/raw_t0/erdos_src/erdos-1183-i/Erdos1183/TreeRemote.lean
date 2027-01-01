import Erdos1183.TreePrimary

/-! Remote carriers yield either one long line or two large Boolean
lines with a controlled intersection. Membership in a qualifying
source is retained at every site used later in projection. -/

namespace Erdos1183.Tree.Incoming
open Finset Terminal
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt : α → ℕ} {b Q h g p s d n k D A T e a u v r t j : ℕ}
    {I : Finset α} {z : ℕ × Finset α}

def slack (r j : ℕ) := 12*(r+j+8)
def cubeLoss (r j : ℕ) := slack r j + (slack r j+1)*slack r j

def Access (wt : α → ℕ) (Q h b u e x : ℕ) :=
  ∃ d ≥ e, ∃ Z, Licensed wt d Q h (2*b) u Z ∧ x ∈ points wt Q h (d,Z)

def Line (wt : α → ℕ) (Q h b u n e a t : ℕ) :=
  n < e ∧ ∀ x ∈ row a e t, Access wt Q h b u e x

structure Full (wt : α → ℕ) (Q h b u n k e a t : ℕ) : Prop where
  step : n < e
  size : u ≤ t
  cap : t ≤ k
  listed : ∃ Z, Licensed wt e Q h (2*b) u Z ∧ row a e t ⊆ points wt Q h (e,Z)

def Pair (wt : α → ℕ) (Q h b u n k : ℕ) :=
  ∃ e a t d c l, Full wt Q h b u n k e a t ∧ Full wt Q h b u n k d c l ∧
    2*(row a e t ∩ row c d l).card ≤ k+2

theorem Full.line (hf : Full wt Q h b u n k e a t) : Line wt Q h b u n e a t := by
  obtain ⟨Z,hz,hs⟩ := hf.listed
  exact ⟨hf.step,fun _ hx => ⟨e,le_rfl,Z,hz,hs hx⟩⟩

theorem Line.row_le (hf : Line wt Q h b u n e a t) (ht : r ≤ t) :
    Line wt Q h b u n e a r := ⟨hf.1,fun x hx => hf.2 x (row_sub ht hx)⟩

theorem lower_license (hh : Licensed wt e Q h t r I) (hb : 2*b ≤ t) (hu : u ≤ r) :
    Licensed wt e Q h (2*b) u I := by
  obtain ⟨hs,J,hj,G,hp,hc⟩ := hh
  exact ⟨(Dyadic.two_mono hu).trans hs,J,hj,G,hp,hb.trans hc⟩

theorem full (hc : Q*Q ≤ h) (hb : 2*b ≤ u) (hu : (ideals α).card < 2^(k+1))
    (he : n < e) (ha : Attached wt e u a t) :
    Full wt Q h b u n k e a t := by
  obtain ⟨Z,hz,hs⟩ := ha.source_support hc
  have ht : t ≤ k := Nat.lt_succ_iff.mp
    ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (ha.pow_le.trans_lt hu))
  have hl : u ≤ t := by obtain ⟨_,_,_,hl,_,rfl⟩ := ha;exact hl
  exact ⟨he,hl,ht,Z,lower_license hz hb hl,hs⟩

theorem pair (hc : Q*Q ≤ h) (hb : 2*b ≤ u) (hu : (ideals α).card < 2^(k+1))
    (hp : Separated wt (n < ·) u) : Pair wt Q h b u n k := by
  obtain ⟨e,a,t,d,c,l,he,hd,h₁,h₂,hh⟩ := hp
  have hl := full hc hb hu he h₁
  have hr := full hc hb hu hd h₂
  exact ⟨e,a,t,d,c,l,hl,hr,hh.trans (Nat.add_le_add_right (max_le hl.cap hr.cap) _)⟩

theorem long_line (hc : Q*Q ≤ h) (hb : 2*b ≤ u) (hl : Long wt (n < ·) u t) :
    ∃ e a, Line wt Q h b u n e a (t+1) := by
  obtain ⟨e,a,Z,Z',he,hz,hz',hs⟩ := hl.source_support hc
  refine ⟨e,a,he,?_⟩
  intro x hx
  have hm := hs hx
  rw [image_union] at hm
  rcases mem_union.mp hm with hy|hy
  · exact ⟨e,le_rfl,Z,lower_license hz hb le_rfl,hy⟩
  · exact ⟨e,le_rfl,Z',lower_license hz' hb le_rfl,hy⟩

theorem primary_line (u₀ : Batch wt Q h b g p s k)
    (hp : Primary wt Q h b s A (fun d => Q*n < d)) (hu : u ≤ s) :
    ∃ e a, Line wt Q h b u n e a A := by
  obtain ⟨z,hz,e,a,he,hr⟩ := hp.first
  have hn := (mem_rows.mp (mem_keep.mp hz).1).2
  have hh := lower_license (licensed hz) le_rfl hu
  have hd := (Nat.zero_le _).trans_lt hn
  exact ⟨e,a,he.above u₀.qpos hn,fun _ hx =>
    ⟨z.1,Nat.le_of_dvd hd he.divisor,z.2,hh,hr hx⟩⟩

theorem enough (hk : 5 ≤ k) (ha : A < k-3) (hn : 2^k ≤ 4*n) :
    2^(k-4)+2^(A-5) < n := by
  have hh := Dyadic.two_mono (by omega : A-5 ≤ k-4)
  have he : 2^(k-4)*16 = 2^k := by
    rw [show 16 = (2:ℕ)^4 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
  have := Nat.pow_pos (by decide : 0 < (2:ℕ)) (n := k-4)
  omega

end Erdos1183.Tree.Incoming

