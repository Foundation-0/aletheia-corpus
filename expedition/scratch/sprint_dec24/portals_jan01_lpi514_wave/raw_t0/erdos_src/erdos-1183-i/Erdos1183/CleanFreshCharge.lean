import Erdos1183.CleanFresh
import Erdos1183.CleanProxy

/-!
Fresh-sign moment extensions keep all exterior mask costs inside the
expectation. This is essential for averaging the common old-Y tables.
-/
namespace Erdos1183.Near.Fresh
open Finset Law
open scoped Classical
noncomputable section

variable {s d m b : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {a : Fresh s ι} {p : Bank ι} {n : ℝ} {old ext : Finset ι}
  {f g : (ι → Bool) → ℝ} {B : Set (ι → Bool)}
  {W Z : (ι → Bool) → Word s} {M : (ι → Bool) → Sites s}

/-- The price of the extra free sites can be any exterior weight,
provided it dominates the mask cost wherever the event occurs. -/
theorem Valid.extend (h : a.Valid p d) (hn : 1 ≤ n) (hs : (s:ℝ) ≤ n)
    (hf : Reads old f) (hnf : ∀ x, 0 ≤ f x) (ha : Disjoint old a.scope)
    (hw : Reads ext W) (hz : Reads ext Z) (hi : Reads ext M) (hd : Disjoint ext a.scope)
    (hr : Reads ext g) (hng : ∀ x, 0 ≤ g x)
    (cost : ∀ x ∈ B, 2^(M x \ a.stale).card ≤ g x)
    (bad : ∀ x ∈ B, (errors (flip (W x) (draw a.key x)) (Z x) \ M x).card ≤ m) :
    p.law.E (fun x => f x * ind B x) ≤ freshPrice n s m d * p.law.E (fun x => f x * g x) := by
  have hprice := freshPrice_nn hn s m d
  calc
    _ ≤ p.law.E (fun x => f x * (freshPrice n s m d * g x)) := by
      refine slice_le p.trial hf ha hnf ?_
      intro x _
      change p.law.P (sectionAt B a.scope x) ≤ _
      by_cases he : (sectionAt B a.scope x).Nonempty
      · obtain ⟨y,hy⟩ := he
        have hg := cost (renew a.scope x y) hy
        rw [fixed hi hd,fixed hr hd] at hg
        refine le_trans (h.price_trim (M := M x) (req := opposite (W x) (Z x)) hn hs ?_)
          (mul_le_mul_of_nonneg_left hg hprice)
        intro v hv
        rw [← a.near_renew x v]
        apply a.from_errors
        have hh := bad (renew a.scope x v) hv
        rwa [fixed hw hd,fixed hz hd,fixed hi hd] at hh
      · rw [Set.not_nonempty_iff_eq_empty.mp he]
        simpa [P,Law.E,ind,cut] using mul_nonneg hprice (hng x)
    _ = _ := by
      rw [← Law.E_mul]
      exact p.law.E_congr (fun _ => mul_left_comm _ _ _)

def shortMask (M : (ι → Bool) → Sites s) (b : ℕ) := {x | (M x).card < b}

theorem Valid.shortage (h : a.Valid p d) (hn : 1 ≤ n) (hs : (s:ℝ) ≤ n)
    (hf : Reads old f) (hnf : ∀ x, 0 ≤ f x) (ha : Disjoint old a.scope)
    (hw : Reads ext W) (hz : Reads ext Z) (hi : Reads ext M) (hd : Disjoint ext a.scope)
    (cost : ∀ x ∈ B, (M x).card < b)
    (bad : ∀ x ∈ B, (errors (flip (W x) (draw a.key x)) (Z x) \ M x).card ≤ m) :
    p.law.E (fun x => f x * ind B x) ≤
      freshPrice n s m d * 2^b * p.law.E (fun x => f x * ind (shortMask M b) x) := by
  let g := fun x => (2:ℝ)^b * ind (shortMask M b) x
  have hr : Reads ext g := by
    intro x y he
    have hread : Reads ext (fun z => z ∈ shortMask M b) := by
      intro v u hv
      change ((M v).card < b) = ((M u).card < b)
      rw [hi v u hv]
    exact congrArg (fun t => (2:ℝ)^b * t) (readInd hread x y he)
  have hng : ∀ x, 0 ≤ g x := fun x => mul_nonneg (by positivity) (ind_nn _ _)
  have hc : ∀ x ∈ B, 2^(M x \ a.stale).card ≤ g x := by
    intro x hx
    have he : x ∈ shortMask M b := cost x hx
    unfold g
    rw [ind_of_mem he,mul_one]
    exact pow_le_pow_right₀ (by norm_num) ((card_le_card sdiff_subset).trans (cost x hx).le)
  refine (h.extend hn hs hf hnf ha hw hz hi hd hr hng hc bad).trans_eq ?_
  rw [mul_assoc]
  apply congrArg (fun t => freshPrice n s m d * t)
  rw [← Law.E_mul]
  exact p.law.E_congr (fun _ => mul_left_comm _ _ _)

theorem Valid.later {k h : ℕ} {L : (ι → Bool) → List (Step s)}
    (v : a.Valid p d) (hn : 1 ≤ n) (hs : (s:ℝ) ≤ n)
    (hf : Reads old f) (hnf : ∀ x, 0 ≤ f x) (ha : Disjoint old a.scope)
    (hw : Reads ext (fun x => projected h (W x) (L x))) (hz : Reads ext Z)
    (hi : Reads ext (fun x => outside k (L x))) (hd : Disjoint ext a.scope)
    (hr : Reads ext g) (hng : ∀ x, 0 ≤ g x)
    (cost : ∀ x ∈ B, 2^(liveCost (L x) + (lateUnion k (L x) \ a.stale).card) ≤ g x)
    (bad : ∀ x ∈ B, ordered k (L x) ∧ shortLive k (L x) ∧
      let q := run (State.clear (flip (W x) (draw a.key x)) k) (L x)
      q.level ≤ h ∧ ¬q.Good (Z x) m) :
    p.law.E (fun x => f x * ind B x) ≤ freshPrice n s m d * p.law.E (fun x => f x * g x) := by
  apply v.extend hn hs hf hnf ha hw hz hi hd hr hng
  · intro x hx
    exact (pow_le_pow_right₀ (by norm_num) (outside_bill k (L x) a.stale)).trans (cost x hx)
  · intro x hx
    obtain ⟨ho,hs,hl,hf⟩ := bad x hx
    exact projected_failure ho hs hl hf



/-- In a post-Z shortage the preceding Z coverage is retained. The
cumulative lower tail will use it after the private signs are removed. -/
theorem Valid.cut_shortage {C : Set (ι → Bool)}
    (h : a.Valid p d) (hn : 1 ≤ n) (hs : (s:ℝ) ≤ n)
    (hf : Reads old f) (hnf : ∀ x, 0 ≤ f x) (ha : Disjoint old a.scope)
    (hw : Reads ext W) (hz : Reads ext Z) (hi : Reads ext M) (hd : Disjoint ext a.scope)
    (hc : Reads ext (fun x => x ∈ C))
    (cost : ∀ x ∈ B, x ∈ C ∧ (M x).card < b)
    (bad : ∀ x ∈ B, (errors (flip (W x) (draw a.key x)) (Z x) \ M x).card ≤ m) :
    p.law.E (fun x => f x * ind B x) ≤
      freshPrice n s m d * 2^b * p.law.E (fun x => f x * ind (C ∩ shortMask M b) x) := by
  let g := fun x => (2:ℝ)^b * ind (C ∩ shortMask M b) x
  have hr : Reads ext g := by
    intro x y he
    have hread : Reads ext (fun z => z ∈ C ∩ shortMask M b) := by
      intro v u hv
      have ht : (v ∈ C) = (u ∈ C) := hc v u hv
      change (v ∈ C ∧ (M v).card < b) = (u ∈ C ∧ (M u).card < b)
      rw [hi v u hv,ht]
    exact congrArg (fun t => (2:ℝ)^b * t) (readInd hread x y he)
  have hng : ∀ x, 0 ≤ g x := fun x => mul_nonneg (by positivity) (ind_nn _ _)
  have cost' : ∀ x ∈ B, 2^(M x \ a.stale).card ≤ g x := by
    intro x hx
    have he : x ∈ C ∩ shortMask M b := cost x hx
    unfold g
    rw [ind_of_mem he,mul_one]
    exact pow_le_pow_right₀ (by norm_num)
      ((card_le_card sdiff_subset).trans (cost x hx).2.le)
  refine (h.extend hn hs hf hnf ha hw hz hi hd hr hng cost' bad).trans_eq ?_
  rw [mul_assoc]
  apply congrArg (fun t => freshPrice n s m d * t)
  rw [← Law.E_mul]
  exact p.law.E_congr (fun _ => mul_left_comm _ _ _)

end
end Erdos1183.Near.Fresh
