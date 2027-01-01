import Erdos1183.TerminalJointTransfer
import Erdos1183.TerminalJointDensity

/-! Unequal ranks still force two distinct shared letters when
the union is small. Two matches trap the entire second row,
even when its step was not bounded in advance. -/
namespace Erdos1183.Terminal.Giant
open Finset Angle
open scoped Classical
noncomputable section

variable {γ δ : Type*} {f : ℤ → γ} {g : ℤ → δ}
    {p q : RunRow} {X : Finset ℕ} {D R j n a b w : ℕ}

theorem AliasBound.two_hits (h : AliasBound f X D)
    (hs : p.sites j ⊆ X) (ht : q.sites j ⊆ X)
    (hp : p.gaps*p.step ≤ D)
    (h₁ : a ≤ (letters f p j).card) (h₂ : b ≤ (letters f q j).card)
    (hw : w+2 ≤ a+b) (hm : ¬ Many f p q w j)
    (hR : D+D+q.gaps*(3*D) ≤ R) : Span (p.sites j ∪ q.sites j) R := by
  have hc : 1 < (letters f p j ∩ letters f q j).card := by
    have := card_union_add_card_inter (letters f p j) (letters f q j)
    unfold Many at hm
    omega
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp hc
  obtain ⟨x,hx,y,hy,he,hu'⟩ := match_pair u hu
  obtain ⟨r,hr,s,hs',he',hv'⟩ := match_pair v hv
  have hxy := h _ (hs hx) _ (ht hy) he
  have hrs := h _ (hs hr) _ (ht hs') he'
  have hyz : y ≠ s := fun hy => hn (hu'.symm.trans ((congrArg (fun z : ℕ => f z) hy).trans hv'))
  have hyv : |(y:ℤ)-s| ≤ ((3*D:ℕ):ℤ) := by
    have := row_span hp j _ hx _ hr
    rw [abs_le] at hxy hrs this ⊢
    omega
  have hf := Nat.mul_le_mul_left q.gaps (gap_span hy hs' hyz hyv)
  exact union_span (row_span hp j) (row_span hf j) hx hy hxy hR

theorem Respects.thin_eq (hr : Respects R f g)
    (h : Span (p.sites j ∪ q.sites j) R) (n a b w : ℕ) :
    thin f p q n a b w = thin g p q n a b w := by
  ext k
  have ht := h.rows (p := p) (q := q) (m := j) subset_union_left subset_union_right k
  obtain ⟨h₁,h₂,h₃⟩ := hr.three ht
  simp only [thin,mem_filter,h₁,h₂,h₃]

variable {ι : Type*} [Fintype ι] {M : ℤ} {U : Frame ι M f}
    {A H C k Z c : ℕ}

theorem Budget.thin_price (B : Budget U A H C k Z)
    (hp : p.gaps ≤ A) (hq : q.gaps ≤ A)
    (hu : (p.gaps:ℤ) ≤ M) (hv : (q.gaps:ℤ) ≤ M)
    (hm : p.gaps*p.step < (c+1)*q.step)
    (hw : w+2+c ≤ a+b) (hd : p.step ≤ H*n) :
    (thin f p q n a b w).card * C ≤ n+1 := by
  by_contra! h
  rw [mul_comm] at h
  have hcc : (thin f p q n a b w).card*Z ≤
      (p.gaps+1)*(q.gaps+1)*Fintype.card ι*(0*Z+(16+112*H)*n) := by
    rw [zero_mul,zero_add]
    have hh := thin_count hu hv hm hw (Int.natCast_nonneg H)
      (by exact_mod_cast hd) B.gain
    exact_mod_cast hh
  have := count_fraction B.pos h.le (B.size hp hq) B.error hcc
  omega

end
end Erdos1183.Terminal.Giant
