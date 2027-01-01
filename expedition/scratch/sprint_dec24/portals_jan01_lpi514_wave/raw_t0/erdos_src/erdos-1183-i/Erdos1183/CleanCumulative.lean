import Erdos1183.CleanChain
import Erdos1183.CleanFreshCharge

/-!
Substitute the cumulative post-Z tail into the fresh-sign extension.
Only the genuinely short mask is charged free in the Hamming test.
The coverage of Z, by contrast, is an eligibility condition.
-/
namespace Erdos1183.Near.Fresh
open Finset Law
open scoped Classical
noncomputable section

variable {s d m b : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {a : Fresh s ι} {p : Bank ι} {n e u rate : ℝ} {old ext prev : Finset ι}
  {f : (ι → Bool) → ℝ} {B C : Set (ι → Bool)}
  {W Z : (ι → Bool) → Word s} {M I : (ι → Bool) → Sites s}
  {slots : Fin s → Finset ι}

theorem Valid.cumulative (h : a.Valid p d) (hn : 1 ≤ n) (hs : (s:ℝ) ≤ n)
    (hf : Reads old f) (hnf : ∀ x, 0 ≤ f x) (ha : Disjoint old a.scope)
    (hw : Reads ext W) (hz : Reads ext Z) (hi : Reads ext M) (hd : Disjoint ext a.scope)
    (hc : Reads ext (fun x => x ∈ C))
    (cost : ∀ x ∈ B, x ∈ C ∧ (M x).card < b)
    (bad : ∀ x ∈ B, (errors (flip (W x) (draw a.key x)) (Z x) \ M x).card ≤ m)
    (hi' : Reads prev I) (ha' : Avoids slots a.stale old) (hp : Avoids slots a.stale prev)
    (he : 0 ≤ e) (he' : e ≤ 1) (hb : (b:ℝ) ≤ (1-e)*u)
    (ht : Separate (univ \ a.stale) slots)
    (hr : ∀ i ∉ a.stale, rate ≤ ∏ k ∈ slots i, (p k).1)
    (hu : ∀ x ∈ C, u ≤ ((I x \ a.stale).card:ℝ)*rate)
    (hm : ∀ x ∈ C, select (I x \ a.stale) (fun i => passes (slots i)) x ⊆ M x) :
    p.law.E (fun x => f x * ind B x) ≤
      freshPrice n s m d * 2^b * (Real.exp (-(e^2)*u/4) * p.law.E f) := by
  refine (h.cut_shortage hn hs hf hnf ha hw hz hi hd hc cost bad).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (freshPrice_nn hn _ _ _) (by positivity))
  exact chain_charge (Z := I) (M := M) (B := C ∩ shortMask M b) hf hnf ha' hi' hp he he'
    hb ht hr (fun x hx => hu x hx.1) (fun x hx => hm x hx.1) (fun _ hx => hx.2)

end
end Erdos1183.Near.Fresh
