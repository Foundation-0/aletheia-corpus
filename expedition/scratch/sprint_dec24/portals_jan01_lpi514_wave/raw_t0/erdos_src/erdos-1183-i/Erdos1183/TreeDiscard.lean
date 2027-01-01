import Erdos1183.TreeWaste

/-! Rejected-time budget on an actual active order. The fine
and coarse entropy tests are separate, including their thresholds
for what counts as a long item. -/

namespace Erdos1183.Tree.Dyadic
open Finset Nest
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt : α → ℕ} {n a u p b c A M M' K d o k : ℕ}
    {V β κ Ω J γ : Type*} [DecidableEq γ]
    {S : Words.System V β κ Ω} {v : V} {ω : Ω}
    {Y : Finset J} {tag : J → ℕ → γ} {name : ℕ → Tile → V}

def Regular (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α]
    (n A a p M : ℕ) : Prop :=
  M^(8*16384) ≤ 2^a ∧
    (Active.exception α (volume a) M).card ≤
      Active.allowance n A (block a) (volume a) (ratio p)

theorem Regular.active (h : Regular α n A a p M)
    {t : ℕ} (ht : t ≤ Fintype.card α)
    (he : t ∉ Active.exception α (volume a) M) :
    (traces (busy α (volume a) t)).card^(8*16384) ≤ 2^a :=
  Band.pow_bound (Active.outside ht he) h.1

omit [PartialOrder α] [DecidableEq α] in
theorem scaled_width (h : ∀ x, 0 < wt x) (hn : weight wt univ+1 = n) :
    Fintype.card α+1 ≤ (rows n).D 0 := by
  have := weight_card h (univ : Finset α)
  rw [card_univ] at this
  exact le_trans (by omega : Fintype.card α+1 ≤ n) (base_low n)

theorem Scales.omitted_count (t : Scales n a u p b c)
    (hn : weight wt univ+1 = n) (hwt : ∀ x, 0 < wt x) (ha : Cap α A)
    (ext : Extension α)
    (hc : Counts a b A M Y.card K (S.arity v) (S.kinds v).card)
    (hf : Regular α n A a p M) (hl : Regular α n A u b M')
    (hK : ∀ j ∈ Y, ∀ x, ((range n).filter fun z => tag j z = x).card ≤ K)
    (hpass : ¬ S.fails (d+1) v ω) (hk : k < a/4)
    (hb : S.Branch v ((t.fine_fit.band.initial wt M (mass a)).chosen o k) (name o)
      (project Y tag (fun T => T.foot wt))) :
    (omitted α ((t.fine_fit.band.plan wt M (mass a)
      (fun o T => S.fails d (name o T) ω)).chosen o k)).card * 2^p ≤ 8*n := by
  have h₁ := gain_quota t.pos t.fine_fit t.fine
  have h₂ := gain_quota t.pos t.coarse t.overlap
  have h₃ := scaled_width hwt hn
  have he := t.fine_fit.band.rejection_bound t.coarse.band hb hpass hwt ha ext hk h₃ h₃
    (fun _ hi => t.fine_fit.spans hi) (fun _ ht he => Active.outside ht he) hf.1
    (le_trans (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ) ≤ 4) (Nat.cast_nonneg _)) h₁)
    (t.coarse_fits hc.optional) (fun _ hi => t.coarse.spans hi)
    (fun _ ht he => hl.active ht he) h₂ (by rw [hn];exact hK)
  exact (Nat.mul_le_mul_right _ he).trans
    (t.discarded hc hf.2 hl.2 ((heavy_count wt _).trans (by omega)))

end Erdos1183.Tree.Dyadic


