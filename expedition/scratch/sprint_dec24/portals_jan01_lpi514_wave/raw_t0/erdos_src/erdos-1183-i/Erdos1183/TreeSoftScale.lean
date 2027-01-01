import Erdos1183.TreeSoft

/-! A logarithmic rank cost with explicit polynomial in lg lg n.
The local square threshold can be much smaller than the padded
threshold used to control horizontal shifts. -/

namespace Erdos1183.Tree.Pieces
open Finset Terminal Erdos1183.Tree.Dyadic Compare.Clock Growth
open scoped Classical BigOperators
noncomputable section

variable {α : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {S : Finset ℕ} {wt : α → ℕ} {a x n B i m : ℕ}
    {bad : Finset ℕ → Prop}

def spanBits (i : ℕ) := 128*i^3
def dim (i : ℕ) := 2*(i^2+1)
def square (i : ℕ) := 2^(i^2)
def power (B n : ℕ) := (B+1)*(idx n+1)^5

theorem product (hi : 0 < i) (hb : B ≤ i) (hm : m ≤ 2^i) :
    ProductBound 2 ((spanBits i+1)*(B*m+1)) (dim i) (spanBits i) := by
  have hd := ((show Bits 128 7 from le_rfl).mul ((Bits.nat i).pow 3)).succ
  have hl := (((Bits.nat B).mono hb).mul (show Bits m i from hm)).succ
  have hr := ((show Bits 2 1 from le_rfl).mul (hd.mul hl)).succ
  refine ProductBound.of_bits (Bits.refl 1).le (hr.mono (by omega : _ ≤ 16*i)).le ?_
  have hx : i^2+1 ≤ 2*i^2 := by
    have : 0 < i^2 := by positivity
    omega
  refine (Nat.mul_le_mul (show 1+16*i ≤ 17*i by omega)
    (Nat.mul_le_mul_left 2 hx)).trans ?_
  unfold spanBits
  nlinarith only [Nat.zero_le (i^3)]

theorem algebra (hi : 0 < i) (hm : 0 < m) (hn : 2^m ≤ n) (B : ℕ) :
    (square i)^((spanBits i+1)*(B*m+1)) ≤ n^(1024*((B+1)*i^5)) := by
  apply le_trans _ (Nat.pow_le_pow_left hn _)
  rw [square,← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hx : spanBits i+1 ≤ 129*i^3 := by
    have : 0 < i^3 := by positivity
    unfold spanBits
    omega
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul hx
    (show B*m+1 ≤ (B+1)*m by rw [Nat.succ_mul];omega))).trans ?_
  nlinarith only [Nat.zero_le (i^5*(B+1)*m)]

theorem few (hw : ∀ i, 0 < wt i) (hn : weight wt univ+1 ≤ n)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hm : 0 < lg n) (hb : B ≤ idx n+1) (hr : RectangleFree S (square (idx n+1)))
    (hc : ∀ d, 0 < d → RowBound S d (B*lg n)) :
    (ideals α).card ≤ n^(1024*power B n+1) := by
  have hh : CubeFree S (dim (idx n+1)) :=
    cube hr (d := (idx n+1)^2+1) le_rfl (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hw' := capped_width hw hs hh (product (Nat.succ_pos _) hb (lg_hi _).le) hc
  rw [pow_succ']
  have hy : 0 < n := by omega
  exact (by_rank hw hn hs hr hw').trans
    (Nat.mul_le_mul_left _ (algebra (Nat.succ_pos _) hm (lg_lo hy) _))

theorem capped (hw : ∀ i, 0 < wt i) (h : S ⊆ interval x n)
    (hm : 0 < lg n) (hb : B ≤ idx n+1)
    (ht : ∀ Y ⊆ S, ¬bad Y →
      RectangleFree Y (square (idx n+1)) ∧ ∀ d, 0 < d → RowBound Y d (B*lg n)) :
    Control bad wt S (n^(1024*power B n+1)) := by
  intro A a ha hy
  obtain ⟨hr,hc⟩ := ht _ ha hy
  rw [card_traces_ideals]
  refine few (a := a) (fun i => hw i.val) ?_ ?_ hm hb hr hc
  · rw [extend_weight_full]
    exact Pieces.span (ha.trans h)
  intro I hi
  exact mem_image.mpr ⟨extend I,extend_ideal hi,by rw [extend_weight]⟩

end
end Erdos1183.Tree.Pieces


