import Erdos1183.TreeRivals
import Erdos1183.TreeApproval
import Erdos1183.TreeSpread

/-! The rank names, width and full-copy support of a dominant
block. A common translation is included in the names. -/

namespace Erdos1183.Tree.Compare
open Finset Terminal Terminal.Giant Terminal.Run Remote Incoming
open scoped Classical BigOperators
noncomputable section

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {Q : Node α} {wt : α → ℕ} {P : Recipe}
    {a b c e h x y z n p g : ℕ} {S : Finset ℕ}
    {I : Finset ↥Q.carry} {W : Finset (Finset ↥Q.carry)} {ok : ℕ → Prop}

def bases (Q : Node α) (wt : α → ℕ) :=
  (Q.shifts wt).image (Q.base + ·)

theorem bases_card (Q : Node α) (wt : α → ℕ) :
    (bases Q wt).card ≤ (Q.shifts wt).card := card_image_le

theorem bases_support (hs : Q.places wt ⊆ S)
    (ha : a ∈ bases Q wt) (I : Finset ↥Q.active) (hi : IsIdeal I) :
    a+weight (Q.subwt wt) I ∈ S := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  exact hs (Node.place hv (Node.level_mem I hi))

theorem bases_foot (ha : a ∈ bases Q wt) (hx : x < Q.length wt) :
    a+x ∈ Q.footprint wt := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  obtain ⟨V,hV,rfl⟩ := mem_image.mp hv
  exact Node.mem_footprint.mpr ⟨_,hV,x,hx,rfl⟩

theorem named (Q : Node α) (wt : α → ℕ) (I : Finset ↥Q.carry) (hi : IsIdeal I) :
    Q.base + weight (Q.carrywt wt) I ∈ bases Q wt :=
  mem_image_of_mem _ (Node.carry_mem I hi)

variable (D : Incoming.Block (Q.carrywt wt) W ok b)

theorem lower_in (K : Finset ↥D.live) (hk : IsIdeal K) :
    Q.base+weight (Q.carrywt wt) D.C+weight D.incoming K ∈ bases Q wt := by
  rw [Nat.add_assoc,← D.add_rank hk]
  exact named _ _ _ (mem_box.mp (D.up hk)).1

theorem near_block (hi : I ∈ W)
    (hz : Q.Copy wt (extend I) z) (hx : x < Q.length wt)
    (K : Finset ↥D.live) :
    |(z:ℤ)-(Q.base+weight (Q.carrywt wt) D.C+weight D.incoming K+x:ℕ)| ≤
      (weight D.incoming univ:ℤ)+Q.length wt := by
  obtain ⟨t,ht,he⟩ := hz
  rw [Node.start,extend_weight] at he
  change Q.base + weight (Q.carrywt wt) I + t = z at he
  have hp : IsIdeal (restrict D.live I) := mem_ideals.mp (D.legal (mem_image_of_mem _ hi))
  have h₁ : weight (Q.carrywt wt) I = weight (Q.carrywt wt) D.C +
      weight D.incoming (restrict D.live I) := by
    rw [← D.add_rank hp,D.recover hi]
  have h₂ := weight_mono D.incoming (subset_univ (restrict D.live I))
  have h₃ := weight_mono D.incoming (subset_univ K)
  rw [abs_le]
  omega

theorem coefficient_bound (H : P.Valid) (hg : P.gap ≤ P.w) :
    P.coefficient ≤ P.F^3 := by
  have h₁ : P.gap+1 ≤ P.F :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) hg)
  have h₂ : P.allowance ≤ 6*P.F := by
    unfold Recipe.allowance
    have := H.root
    omega
  have h₃ : (P.gap+1)*P.allowance ≤ 6*P.F^2 :=
    (Nat.mul_le_mul h₁ h₂).trans_eq (by ring)
  have h₄ : 7*P.F^2 ≤ P.F^3 := by
    rw [pow_succ' P.F 2]
    exact Nat.mul_le_mul_right _ (le_trans (by decide) H.bits)
  have h₅ := Nat.pow_pos P.positive (n := 2)
  unfold Recipe.coefficient
  omega

def diameter (P : Recipe) := P.F^5*P.N

omit [PartialOrder α] [Fintype α] [DecidableEq α] in
theorem span_room (ht : Fintype.card ↥Q.carry ≤ P.F) :
    Fintype.card ↥Q.carry*diameter P ≤ P.F^6*P.N :=
  (Nat.mul_le_mul_right _ ht).trans_eq (by unfold diameter;ring)

omit [PartialOrder α] [Fintype α] [DecidableEq α] in
theorem narrow (ht : Fintype.card ↥Q.carry ≤ P.F)
    (hn : Q.length wt = P.N) (hh : h ≤ P.F) :
    Fintype.card ↥Q.carry*(h*Q.length wt) ≤ reach P := by
  rw [hn]
  refine (Nat.mul_le_mul ht (Nat.mul_le_mul_right _ hh)).trans ?_
  rw [← mul_assoc,← sq]
  exact Nat.mul_le_mul_right _ (P.power (by decide))

theorem twice (H : P.Valid) : 4*reach P+4*reach P ≤ diameter P := by
  rw [show 4*reach P+4*reach P = 8*reach P by ring]
  exact (Nat.mul_le_mul_right _ (le_trans (by decide : 8 ≤ 256) H.bits)).trans_eq
    (by unfold diameter reach;ring)

end
end Erdos1183.Tree.Compare

