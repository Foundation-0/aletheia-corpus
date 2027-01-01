import Erdos1183.TreeHorizon

/-! Local payments only need a single lower bound on the first
nonexact arithmetic scale. The large factor in the fee is independent
of the band deficiency itself. -/

namespace Erdos1183.Tree.Remote
open Finset Growth Growth.Design Word Incoming
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Stage α} {e₀ : ℕ → ℕ}
    {L m m' e H B i n C F r Q h g k : ℕ} {x : ℕ → ℕ → ℝ}
    {P : Node α} {wt : α → ℕ} {loss : ℕ → ℕ}

def demand (n C F g r : ℕ) := g+3*(lg (lg n)+1)+C+F+2*r+16

structure Floor (n C F g r e : ℕ) : Prop where
  room : 128*demand n C F g r ≤ stretch e

theorem Floor.leash_bound (u : Floor n C F g r e) (hi : e ≤ i) :
    demand n C F g r ≤ leash i := by
  have := u.room
  have := rel_stretch hi
  unfold leash;omega

theorem Floor.terms (u : Floor n C F g r e) (hi : e ≤ i) (hk : k ≤ lg n)
    (hq : Q ≤ lg n) (hh : h ≤ lg n) :
    2^g ≤ mag i ∧ k ≤ roomCap i ∧ k*Q ≤ mag i ∧ 2*(2^g*h) ≤ mag i := by
  have h₁ := u.leash_bound hi
  unfold demand at h₁
  have hm : Bits (lg n) (lg (lg n)+1) := (lg_hi _).le
  have ht := hm.sub hk
  rw [roomCap,Nat.le_div_iff_mul_le (by decide : 0 < 8)]
  exact ⟨(Bits.refl g).mono (by omega),
    (ht.mul (Bits.nat _)).mono (by omega),
    (ht.mul (hm.sub hq)).mono (by omega),
    ((Bits.nat _).mul ((Bits.refl _).mul (hm.sub hh))).mono (by omega)⟩

theorem Floor.ticket (u : Floor n C F g r e) (hi : e ≤ i)
    {d : ℕ} (hd : d ≤ 319*stretch i) :
    token C F r (d+1) ≤ credit i := by
  have h₁ := u.leash_bound hi
  unfold demand leash at h₁
  have ht := ((Bits.nat C).mul (Bits.nat F).succ).mul (Bits.refl (r+(d+1)))
  exact (ht.mul (Bits.refl (r+1))).mono (by omega)


variable (v : Kit H)

theorem Floor.local_bill (u : Floor (P.length wt) C F g r e)
    (hw : ∀ x, 0 < wt x) (hp : (P.shifts wt).card ≤ 2^g) (hk : k ≤ lg (P.length wt))
    (hq : 0 < Q) (hl : Q ≤ lg (P.length wt)) (hh : h ≤ lg (P.length wt))
    (hd : ∀ i, loss i ≤ 319*stretch i) :
    LocalBill (screened v m e B (P.length wt) loss) P wt Q h k r C F := by
  have hs (i : ↥(v.book.hidden m e)) := u.terms (Layout.mem_hidden.mp i.property).2.1 hk hl hh
  refine ⟨fun i _ => hp.trans (hs i).1,?_,?_⟩
  · intro i _
    obtain ⟨_,h₁,h₂,h₃⟩ := hs i
    have hc : Fintype.card ↥P.carry ≤ 2^g := ((Nat.le_succ _).trans (P.carry_le hw)).trans hp
    exact ⟨hq,h₁.trans (Nat.le_add_right _ 2),h₂,
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right h hc)).trans h₃⟩
  · intro i _
    exact Nat.cast_le.mpr (u.ticket (Layout.mem_hidden.mp i.property).2.1 (hd _))

theorem resolved (hg : R.Gate e₀ L x) (hp : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s)
    (hm : m' ≤ m) (he : R.F.c ≤ e) :
    noFar s.P R.wt ((rack v m' e (middle v m' e R.B (s.P.length R.wt)) loss).slots
      (s.P.length R.wt)) := by
  have hc : Clear (screened v m' e R.B (s.P.length R.wt) loss) s.P R.wt Q :=
    universal_clear v hg hp hz hm he
  exact hc.distant (exterior v hp) R.pos (hp.reached.feasible.homogeneous.trans (filter_subset _ _))

end
end Erdos1183.Tree.Remote


