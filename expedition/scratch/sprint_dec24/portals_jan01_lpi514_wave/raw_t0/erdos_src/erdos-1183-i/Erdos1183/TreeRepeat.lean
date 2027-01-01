import Erdos1183.TreeAnchor
import Erdos1183.TreeSlide
import Erdos1183.TreeAux

/-! Every position of every copy in the first source satisfies a
single common motion test with an enumerated auxiliary coefficient. -/

namespace Erdos1183.Tree.Remote
open Finset Erdos1183.Angle Terminal Terminal.Giant Incoming Slot
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P : Node α} {wt : α → ℕ} {M : ℤ} {V : Channel M}
    {H A Q h b u k Y z : ℕ} {D : Finset ℕ} {I : Finset ↥P.carry}

structure Room (P : Node α) (k Q h H A : ℕ) : Prop where
  pos : 0 < Q
  length : k ≤ A+1
  slope : k*Q ≤ H
  weight : 2*(Fintype.card ↥P.carry*h) ≤ H

namespace Connection
variable (s : Connection P wt Q h b u k V Y)

def receives (H : ℕ) (D : Finset ℕ) (z : ℕ) :=
  ∃ a ∈ extra H Q D, ((motion V (reading s.x s.y)).test V.D 0 a.1 a.2).Fits
    (period V) (8*width V Y H) z

theorem heavy (f : Focus V Y H A) (h₀ : Room P k Q h H A)
    (hx : s.d ∈ D) (hi : I ∈ source (P.carrywt wt) s.d Q h s.first.Z)
    (hz : P.Copy wt (extend I) z) : s.receives H D z := by
  obtain ⟨c,hc,he⟩ := difference s.pos h₀.pos s.first.mem hi
  have hh : |c| ≤ H := hc.trans (by have := h₀.weight;omega)
  have ht := s.first.site
  have hj := Node.level_lt s.level
  obtain ⟨i,hiz,hz⟩ := hz
  rw [Node.start,extend_weight] at hz
  change P.base + weight (P.carrywt wt) I + i = z at hz
  refine ⟨_,extra_shift h₀.pos hx hh he,?_⟩
  apply s.slow.slide (u := s.x) (c := 0) (by have := f.margin.scale;omega) s.slow.toAlias
  · have hu := f.unique
    rw [sub_self,abs_zero]
    have : 0 ≤ ((A:ℤ)+1)*Threshold.cutoff V := by positivity
    exact lt_of_le_of_lt (by omega) hu
  · simp;have := f.positive;omega
  · simp;have := f.positive;omega
  · simp [reading]
  · change |(z:ℤ)+((weight (P.carrywt wt) s.first.I:ℤ)-weight (P.carrywt wt) I)-s.x| ≤ _
    rw [abs_le]
    omega



theorem all (f : Focus V Y H A) (h₀ : Room P k Q h H A)
    (hd : Threshold.cutoff V ≤ s.d → s.d ∈ D)
    (hi : I ∈ source (P.carrywt wt) s.d Q h s.first.Z)
    (hz : P.Copy wt (extend I) z) : s.receives H D z := by
  rcases s.transfer with ht|⟨x,y,c,hc,hck,hx,hy,hl⟩
  · exact s.heavy f h₀ (hd ht) hi hz
  obtain ⟨a,ha,hq⟩ := difference s.pos h₀.pos hi s.first.mem
  let B : ℤ := c*Q
  have hb : B ≠ 0 := mul_ne_zero hc (by have := h₀.pos;omega)
  have hu : |B| ≤ H := by
    unfold B
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg Q)]
    exact (mul_le_mul_of_nonneg_right hck (Int.natCast_nonneg _)).trans
      (by exact_mod_cast h₀.slope)
  let w := P.base + weight (P.carrywt wt) I + s.j
  have he : (w:ℤ)-s.x = (weight (P.carrywt wt) I:ℤ) - weight (P.carrywt wt) s.first.I := by
    unfold w
    have := s.first.site
    omega
  refine ⟨(B,0),extra_scaled hb hu,?_⟩
  apply s.slow.slide (u := w) (c := a) (by have := f.margin.scale;omega) hy
  · apply lt_of_le_of_lt _ f.unique
    have he := mul_le_mul_of_nonneg_right (show 2*(k:ℤ) ≤ 2*(A+1:ℤ) by
      have := h₀.length;omega) (Int.natCast_nonneg (Threshold.cutoff V))
    rw [mul_assoc 2 ((A:ℤ)+1)] at he
    exact add_le_add (hl.trans he) le_rfl
  · exact hu
  · change |B-a|+|a| ≤ _
    have := abs_sub B a
    have := h₀.weight
    omega
  · change B*((w:ℤ)-s.x) = a*((x:ℤ)-s.x)
    rw [he,hx]
    unfold B
    rw [mul_assoc,hq];ring
  · obtain ⟨i,hiz,hz⟩ := hz
    rw [Node.start,extend_weight] at hz
    change P.base + weight (P.carrywt wt) I + i = z at hz
    have := Node.level_lt s.level
    change |(z:ℤ)+0-w| ≤ _
    unfold w
    rw [abs_le]
    omega

end Connection
end Erdos1183.Tree.Remote


