import Erdos1183.TreeSavings

/-! A secondary row of exactly 2b gaps ending at a distant peak.
If its step is too large to use disjoint intervals, the ordinary
overlap test already applies to the full row. -/

namespace Erdos1183.Tree.Compare
open Finset Terminal Terminal.Giant Terminal.Run Remote
open scoped Classical BigOperators
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Erdos1183.Angle.Frame ι M key} {Y : ι → ℕ}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {P : Recipe} {I : Finset β}
    {n a b c z e d y i : ℕ} {A S : Finset ℕ}

def Unlinked (U : Erdos1183.Angle.Frame ι M key) (Y : ι → ℕ)
    (cw : β → ℕ) (a n : ℕ) (A : Finset ℕ) :=
  ∀ K, IsIdeal K → ∀ b ∈ A, ∀ x < n, ∀ y < n, ∀ i,
    ¬ Slow (U.data i) (Y i) n (reading (a+weight cw K+x) (b+y))

omit [Fintype β] in
theorem peaks_row (hp : Rich cw e b I) (hA : ∀ K, IsIdeal K → a+weight cw K ∈ A) :
    ∃ y, row y e b ⊆ A ∧ y+b*e = a+weight cw I := by
  obtain ⟨G,hp,hg⟩ := hp
  obtain ⟨L,hl,rfl⟩ := exists_subset_card_eq hg
  have hv := hp.restrict hl
  refine ⟨_,hv.cube.row_shift hA le_rfl,?_⟩
  have hh := add_weight cw hv.cube.disj hv.equal
  rw [sdiff_union_of_subset hv.sub] at hh
  omega

def reach (P : Recipe) := P.F^4*P.N

def Far (P : Recipe) (a z : ℕ) :=
  a+4*reach P < z ∨ z+4*reach P < a

theorem short_width (H : P.Valid) (hi : i ∈ P.bands) :
    P.F^3*2^i ≤ reach P :=
  (Nat.mul_le_mul_left _ ((H.high hi).trans (Nat.mul_le_mul_right _ H.unit))).trans_eq
    (by unfold reach;ring)

theorem step_width (H : P.Valid) (hg : P.gap ≤ P.w) :
    2*P.b*2^P.gap ≤ P.F^3 :=
  (Nat.mul_le_mul (Nat.mul_le_mul (le_trans (by decide : 2 ≤ 256) H.bits) (H.room.trans H.cap))
    (show 2^P.gap ≤ P.F from Nat.pow_le_pow_right (by decide) hg)).trans_eq (by ring)

omit [PartialOrder β] [DecidableEq β] in
theorem apart (H : P.Valid) (hi : i ∈ P.bands) (hg : P.gap ≤ P.w)
    (hs : weight cw univ ≤ reach P) (hf : Far P a (y+2*P.b*e))
    (he : e < 2^P.gap*2^i) (K : Finset β) :
    a+weight cw K+P.F^3*2^i < y ∨ y+P.F^3*2^i < a+weight cw K := by
  have hh := (weight_mono cw (subset_univ K)).trans hs
  have ht := short_width H hi
  have hu : 2*P.b*e ≤ reach P :=
    (Nat.mul_le_mul_left _ he.le).trans (by rw [← mul_assoc]
                                            exact (Nat.mul_le_mul_right _ (step_width H hg)).trans ht)
  unfold Far at hf
  omega

omit [DecidableEq α] [DecidableEq β] in
theorem partner (H : P.Valid) (hi : i ∈ P.bands) (hg : P.gap ≤ P.w)
    (hn : weight wt univ < P.N) (hs : weight cw univ ≤ reach P)
    (hA : ∀ K, IsIdeal K → a+weight cw K ∈ A)
    (hS : ∀ b ∈ A, ∀ I, IsIdeal I → b+weight wt I ∈ S)
    (hu : Unlinked U Y cw a P.N A)
    (he : 0 < e) (hy : row y e (2*P.b) ⊆ A) (hf : Far P a (y+2*P.b*e)) :
    Nonempty (Companion wt cw a P.N (P.F^3) S A (P.plan i) U Y) := by
  have hw : P.cap*2 ≤ P.F^3 := by
    refine (Nat.mul_le_mul H.cap (le_trans (by decide : 2 ≤ 256) H.bits)).trans ?_
    rw [← sq]
    exact P.power (by decide)
  refine ⟨⟨y,e,he,hn,fun I hI b hb => hS b (hy hb) I hI,hy row_first,hA,
    (by change P.b/128 ≤ 2*P.b;omega),hw,step_width H hg,?_,?_⟩⟩
  · exact fun ht K _ => apart H hi hg hs hf ht K
  exact fun _ K hK t ht => hu K hK _ (hy (mem_row.mpr ⟨t,ht,rfl⟩))

end
end Erdos1183.Tree.Compare
