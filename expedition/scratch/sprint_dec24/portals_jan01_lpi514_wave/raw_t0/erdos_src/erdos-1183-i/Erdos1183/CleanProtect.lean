import Erdos1183.CleanTail
import Erdos1183.CleanOldCost

/-!
One fresh term after its current gate. A site outside stale is charged
at most once even if many late masks can affect it. The symbolic
price is independent of all previous row assignments once old Y is fixed.
-/
namespace Erdos1183.Near.Fresh
open Finset Law
open scoped Classical
noncomputable section

variable {s d m b k h : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {a : Fresh s ι} {p : Bank ι} {n : ℝ} {old ext : Finset ι}
  {f : (ι → Bool) → ℝ} {B : Set (ι → Bool)}
  {W Z : (ι → Bool) → Word s} {L : (ι → Bool) → List (Step s)}
  {H : Fin s → Set (ι → Bool)} {slots : Fin s → Finset ι} {fee : Fin s → ℝ}

theorem Valid.protect (v : a.Valid p d) (hn : 1 ≤ n) (hs : (s:ℝ) ≤ n)
    (hf : Reads old f) (hnf : ∀ x, 0 ≤ f x) (ha : Disjoint old a.scope)
    (hw : Reads ext (fun x => projected h (W x) (L x))) (hz : Reads ext Z)
    (hi : Reads ext (fun x => outside k (L x))) (hd : Disjoint ext a.scope)
    (ht : Avoids slots a.stale old) (hx : openSlots slots a.stale ⊆ ext)
    (hr : ∀ i ∈ univ \ a.stale,
      Reads (κ := fun _ : ι => Bool) (slots i) (fun x => x ∈ H i))
    (hsep : Separate (univ \ a.stale) slots)
    (hp : ∀ i ∈ univ \ a.stale, p.law.P (H i) ≤ fee i)
    (cost : ∀ x ∈ B, liveCost (L x) ≤ b ∧
      (lateUnion k (L x) \ a.stale) ⊆ select (univ \ a.stale) H x)
    (bad : ∀ x ∈ B, ordered k (L x) ∧ shortLive k (L x) ∧
      let q := run (State.clear (flip (W x) (draw a.key x)) k) (L x)
      q.level ≤ h ∧ ¬q.Good (Z x) m) :
    p.law.E (fun x => f x * ind B x) ≤
      freshPrice n s m d * 2^b * ((∏ i ∈ univ \ a.stale, (1 + fee i)) * p.law.E f) := by
  let J := univ \ a.stale
  let g := fun x => (2:ℝ)^b * toll J H x
  have hg : Reads ext g := by
    intro x y he
    exact congrArg (fun v => (2:ℝ)^b * v) ((toll_reads hr).mono hx x y he)
  have hng : ∀ x, 0 ≤ g x := fun _ => mul_nonneg (by positivity) (toll_nn _ _ _)
  have hcost : ∀ x ∈ B, 2^(liveCost (L x) + (lateUnion k (L x) \ a.stale).card) ≤ g x := by
    intro x he
    unfold g
    rw [toll_eq,← pow_add]
    exact pow_le_pow_right₀ (by norm_num)
      (Nat.add_le_add (cost x he).1 (card_le_card (cost x he).2))
  refine (v.later hn hs hf hnf ha hw hz hi hd hg hng hcost bad).trans ?_
  have htoll := toll_price hf hnf ht.fresh hr hsep hp
  have he : p.law.E (fun x => f x * g x) =
      2^b * p.law.E (fun x => f x * toll J H x) := by
    rw [← Law.E_mul]
    exact p.law.E_congr (fun _ => mul_left_comm _ _ _)
  rw [he,← mul_assoc]
  exact mul_le_mul_of_nonneg_left htoll (mul_nonneg (freshPrice_nn hn _ _ _) (by positivity))

end
end Erdos1183.Near.Fresh
