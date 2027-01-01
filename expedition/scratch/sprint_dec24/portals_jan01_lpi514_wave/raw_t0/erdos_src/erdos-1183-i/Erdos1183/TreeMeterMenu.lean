import Erdos1183.TreeMeterScale

/-! The sum of all angular prices admits one portion of the crossing
budget on any policy, independently of the order of the decisions. -/

namespace Erdos1183.Tree.Sweep
open Finset Terminal.Giant Growth Growth.Design Remote Word
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {m c L H : ℕ} (v : Kit H)

abbrev Slots (v : Kit H) (m c : ℕ) := ↥(v.book.hidden m (max c first))

def bound (i : Slots v m c) :=
  Threshold.cutoff (openChannel v (Layout.mem_hidden.mp i.property).2.2)

def book (i : Slots v m c) :=
  fixed v (Layout.mem_hidden.mp i.property).2.2
    (safe ((le_max_right _ _).trans (Layout.mem_hidden.mp i.property).2.1))

def fees (v : Kit H) (m c : ℕ) (wt : α → ℕ) (s : Tree.Stage α) :=
  ∑ i : Slots v m c, (book v i).price s.P wt

theorem fees_nn (m c : ℕ) (wt : α → ℕ) (s : Tree.Stage α) :
    0 ≤ Sweep.fees v m c wt s :=
  sum_nonneg fun _ _ => Meter.positive .. 

def due (L n : ℕ) (i : Slots v m c) :=
  if Board.Overlap c L (bound v i) n then (book v i).bill else 0

theorem due_nn (L n : ℕ) (i : Slots v m c) : 0 ≤ Sweep.due v L n i := by
  unfold Sweep.due
  split
  · exact Meter.bill_nn _
  exact le_rfl

theorem budget (m L n : ℕ) (hc : 0 < c) :
    (∑ i : Slots v m c, Sweep.due v L n i) ≤ Rate.error n := by
  apply price_sum _ Subtype.val Subtype.val_injective
  intro i hi
  unfold Sweep.due at hi ⊢
  split
  · next ho =>
    have hx := Layout.mem_hidden.mp i.property
    obtain ⟨hl,hu⟩ := band_place v hx.2.2
    obtain ⟨h₁,h₂⟩ := overlap_range hc hl hu ho
    exact ⟨h₁,(mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h₂) _)
      (book v i).bill_nn).trans (Sweep.bill v hx.2.2 _ ((le_max_left _ _).trans hx.2.1))⟩
  · next ho => rw [ite_eq_right ho] at hi;exact (lt_irrefl _ hi).elim

def CapAt (v : Kit H) (m : ℕ) (R : Board α β κ Ω ι) (e₀ : ℕ → ℕ) (L : ℕ) :=
  ∀ s, R.Pending e₀ L s → ∀ i : Slots v m R.F.c, Board.Overlap R.F.c L
    (bound v i) (s.P.length R.wt) → Cap ↥s.P.active (small i)

def portion (m : ℕ) (p : R.Policy) (hg : R.Gate e₀ L f)
    (hc : Sweep.CapAt v m R e₀ L) :
    Board.Portion p 1 (Sweep.fees v m R.F.c R.wt) where
  Index := Slots v m R.F.c
  I := univ.filter fun i => bound v i ≤ weight R.wt univ+1
  level := bound v
  cost := fun i s => (book v i).price s.val.P R.wt
  allowance := fun i s => Sweep.due v L (s.val.P.length R.wt) i
  nonneg := zero_le_one
  positive := fun _ _ => Threshold.pos _
  small := fun _ hi => (mem_filter.mp hi).2
  below := fun i _ _ hu => (book v i).free_above hu
  pay := by
    intro s
    apply Eq.ge
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have h := lt_of_not_ge (fun hh => hn (mem_filter.mpr ⟨hi,hh⟩))
    exact (book v i).free_root s.property.parent rfl h
  prices := fun i _ _ => Sweep.due_nn _ _ _ i
  bill := by
    intro s
    rw [one_mul]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => Sweep.due_nn _ _ _ i)).trans (budget v m L _ R.F.positive.2.2.1)
  panels := by
    intro D _ he i _ u hu hs hD
    obtain ⟨hp,ho⟩ := p.overlap hg he hu hs
    rw [Sweep.due,ite_eq_left ho]
    exact (book v i).release p he (hc u.val hp i ho) hu hD

end
end Erdos1183.Tree.Sweep
