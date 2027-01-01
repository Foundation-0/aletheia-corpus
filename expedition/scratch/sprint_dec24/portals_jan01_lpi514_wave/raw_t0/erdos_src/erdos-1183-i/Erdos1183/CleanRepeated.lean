import Erdos1183.CleanTrigger

/-!
One step of a literal-list moment for a repeated term. The activating
support, signs and target can depend on the entire exterior. Prior
moment factors may even be non-indicator weights. No successful
activating comparison is conditioned on in the private trial estimate.
-/
namespace Erdos1183.Near.Series
open Finset Law
open scoped Classical
noncomputable section

variable {s m b L d : ℕ} {K ι : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq K]
  {a : Series s K ι} {p : Bank ι} {rate u : ℝ} {B : Set (ι → Bool)}
  {old ext : Finset ι} {f : (ι → Bool) → ℝ} {W Z : (ι → Bool) → Word s}
  {I : (ι → Bool) → Sites s}

def Credit (a : Series s K ι) (rate u : ℝ) (w z : Word s) (I : Sites s) :=
  u ≤ ((I.card - a.stale.card : ℕ) : ℝ) * (rate/2) ∨
  u ≤ (((errors w z \ I).card - a.stale.card : ℕ) : ℝ) * (1/2)

omit [DecidableEq ι] [Fintype ι] [DecidableEq K] in
theorem paid {w z : Word s} {A : Sites s} (hr : 0 ≤ rate) (hd : a.stale.card ≤ d)
    (hb : u ≤ ((b-d:ℕ):ℝ) * (rate/2)) (hL : u ≤ ((L+1-d:ℕ):ℝ) * (1/2))
    (h : b ≤ A.card ∨ L < (errors w z \ A).card) : a.Credit rate u w z A := by
  rcases h with h|h
  · exact Or.inl (hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
      (by positivity)))
  · exact Or.inr (hL.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
      (by positivity)))

theorem Valid.repeated (h : a.Valid p rate) (hm : (m:ℝ) ≤ u/2)
    (hf : Reads old f) (hn : ∀ x, 0 ≤ f x) (ha : Avoids a.slots a.stale old)
    (hw : Reads ext W) (hz : Reads ext Z) (hi : Reads ext I) (hd : Disjoint ext a.scope)
    (trigger : ∀ x ∈ B, a.Credit rate u (W x) (Z x) (I x))
    (failure : ∀ x ∈ B, a.slips x (W x) (Z x) (I x) m) :
    p.law.E (fun x => f x * ind B x) ≤ Real.exp (-u/32) * p.law.E f := by
  apply h.charge hf hn ha hm
  intro x _ he
  obtain ⟨y,hy⟩ := he
  have ht := trigger (renew a.scope x y) hy
  rw [fixed hw hd,fixed hz hd,fixed hi hd] at ht
  have hs : ∀ v ∈ sectionAt B a.scope x, a.slips (renew a.scope x v) (W x) (Z x) (I x) m := by
    intro v hv
    have hh := failure (renew a.scope x v) hv
    rwa [fixed hw hd,fixed hz hd,fixed hi hd] at hh
  rcases ht with hc|hc
  · exact ⟨I x,some (opposite (W x) (Z x)),hc,fun v hv => (hs v hv).coin⟩
  · exact ⟨errors (W x) (Z x) \ I x,none,hc,fun v hv => (hs v hv).short⟩

theorem Valid.origin (h : a.Valid p rate) {o : (ι → Bool) → Origin s}
    {gs : (ι → Bool) → List (Step s)} (hm : (m:ℝ) ≤ u/2)
    (hf : Reads old f) (hn : ∀ x, 0 ≤ f x) (ha : Avoids a.slots a.stale old)
    (hw : Reads ext (fun x => (o x).word)) (hz : Reads ext Z)
    (hi : Reads ext (fun x => (o x).mask (o x).last)) (hd : Disjoint ext a.scope)
    (hh : a.stale.card ≤ d)
    (hb : u ≤ ((b-d:ℕ):ℝ) * (rate/2)) (hL : u ≤ ((L+1-d:ℕ):ℝ) * (1/2))
    (elig : ∀ x ∈ B, b ≤ (o x).quota (o x).last ∧ L ≤ (o x).large ∧
      (o x).guarded (Z x) ((o x).last+1))
    (bad : ∀ x ∈ B, ordered (o x).last (gs x) ∧ a.Tracks x (o x).last (gs x) ∧
      (o x).masks.trial (o x).last = draw a.first x ∧
      ¬ (run (o x).initial (gs x)).Good (Z x) m) :
    p.law.E (fun x => f x * ind B x) ≤ Real.exp (-u/32) * p.law.E f := by
  refine h.repeated hm hf hn ha hw hz hi hd ?_ ?_
  · intro x hx
    obtain ⟨he,hl,hg⟩ := elig x hx
    apply paid h.rate_nn hh hb hL
    exact (Origin.guarantee hg).imp (he.trans ·) (lt_of_le_of_lt hl ·)
  · intro x hx
    obtain ⟨ho,ht,he,hf⟩ := bad x hx
    exact original ho ht he hf

theorem Valid.promoted (h : a.Valid p rate) {q : (ι → Bool) → State s}
    {g : (ι → Bool) → Step s} {gs : (ι → Bool) → List (Step s)}
    (hm : (m:ℝ) ≤ u/2)
    (hf : Reads old f) (hn : ∀ x, 0 ≤ f x) (ha : Avoids a.slots a.stale old)
    (hw : Reads ext (fun x => (q x).word)) (hz : Reads ext Z)
    (hi : Reads ext (fun x => (g x).masks.through (q x).level)) (hd : Disjoint ext a.scope)
    (hh : a.stale.card ≤ d) (hb : u ≤ ((b-d:ℕ):ℝ) * (rate/2))
    (elig : ∀ x ∈ B, b ≤ (g x).threshold ∧ (g x).promotes (q x) ∧
      (g x).last ≤ (q x).level+1)
    (bad : ∀ x ∈ B, ordered (g x).last (gs x) ∧ a.Tracks x (g x).last (gs x) ∧
      (g x).masks.trial (g x).last = draw a.first x ∧
      ¬ (run ((g x).evolve (q x)) (gs x)).Good (Z x) m) :
    p.law.E (fun x => f x * ind B x) ≤ Real.exp (-u/32) * p.law.E f := by
  refine h.repeated hm hf hn ha hw hz hi hd ?_ ?_
  · intro x hx
    obtain ⟨he,hg,_⟩ := elig x hx
    have hs := he.trans hg.2.2
    exact Or.inl (hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
      (div_nonneg h.rate_nn (by norm_num))))
  · intro x hx
    obtain ⟨_,hg,hw⟩ := elig x hx
    obtain ⟨ho,ht,he,hf⟩ := bad x hx
    exact (promotion hg hw ho ht he hf).2

end
end Erdos1183.Near.Series
