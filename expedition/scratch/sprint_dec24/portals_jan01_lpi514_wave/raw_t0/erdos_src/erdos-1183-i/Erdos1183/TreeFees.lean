import Erdos1183.TreePortion
import Erdos1183.TreeRelief

/-! The same charged sum simultaneously invalidates all expensive
matches at unpaid nodes and admits one policy-independent panel
estimate at every crossing. -/

namespace Erdos1183.Tree.Remote
open Finset Erdos1183.Angle Terminal.Giant Word
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {K : ℝ} {v : Stage α}
    {e₀ : ℕ → ℕ} {L Q m e : ℕ} {x : ℕ → ℕ → ℝ}
    {U : Layout} {T : Shelf U m e} {S : Menu T}

def per (S : Menu T) (wt : α → ℕ) (Q : ℕ) (i : ↥(U.hidden m e)) (v : Stage α) :=
  claim v.P wt Q (S i).G (S i).a (S i).f

def fees (S : Menu T) (wt : α → ℕ) (Q : ℕ) (v : Stage α) :=
  ∑ i : ↥(U.hidden m e), per S wt Q i v

theorem fees_nn (S : Menu T) (wt : α → ℕ) (Q : ℕ) (v : Stage α) : 0 ≤ fees S wt Q v :=
  sum_nonneg fun _ _ => claim_nn .. 

theorem per_le (S : Menu T) (wt : α → ℕ) (Q : ℕ) (v : Stage α)
    (i : ↥(U.hidden m e)) : per S wt Q i v ≤ fees S wt Q v :=
  single_le_sum (f := fun j => per S wt Q j v) (fun _ _ => claim_nn ..) (mem_univ i)

theorem clear (hg : R.Gate e₀ L x) (hc : fees S R.wt Q v ≤ R.cross v)
    (hu : ¬R.Closed v) : Clear S v.P R.wt Q := by
  intro i hi
  have hh := (per_le S _ _ v i).trans hc
  rw [per,claimed hi] at hh
  exact hu (close hg hh)

def due (S : Menu T) (c L n : ℕ) (i : ↥(U.hidden m e)) :=
  if Board.Overlap c L (Threshold.cutoff (T.channel i)) n then
    bill (S i).A (S i).G (S i).Z (S i).a else 0

theorem due_nn (S : Menu T) (c L n : ℕ) (i : ↥(U.hidden m e)) :
    0 ≤ due S c L n i := by
  unfold due
  split
  · exact bill_nn _ _ _ (S i).rate.nn
  · exact le_rfl

def Budget (S : Menu T) (c L : ℕ) (K : ℝ) : Prop :=
  ∀ n, (∑ i : ↥(U.hidden m e), due S c L n i) ≤ K * Rate.error n

def CapAt (S : Menu T) (R : Board α β κ Ω ι) (e₀ : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ v, R.Pending e₀ L v → ∀ i, Board.Overlap R.F.c L
    (Threshold.cutoff (T.channel i)) (v.P.length R.wt) → Cap ↥v.P.active (S i).A


def portion (p : R.Policy) (hg : R.Gate e₀ L x) (hk : 0 ≤ K)
    (hh : Budget S R.F.c L K) (hc : CapAt S R e₀ L)
    (hz : ∀ v, fees S R.wt Q v ≤ R.cross v) :
    Board.Portion p K (fees S R.wt Q) where
  Index := ↥(U.hidden m e)
  I := univ.filter fun i => Threshold.cutoff (T.channel i) ≤ weight R.wt univ + 1
  level := fun i => Threshold.cutoff (T.channel i)
  cost := fun i v => per S R.wt Q i v.val
  allowance := fun i v => due S R.F.c L (v.val.P.length R.wt) i
  nonneg := hk
  positive := fun i _ => (T.channel i).pos.trans_le (Threshold.lower _)
  small := fun _ hi => (mem_filter.mp hi).2
  below := fun _ _ _ hu => free_over hu
  pay := by
    intro v
    apply Eq.ge
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have h := lt_of_not_ge (fun hh => hn (mem_filter.mpr ⟨hi,hh⟩))
    exact free_root v.property.parent rfl h
  prices := fun i _ v => due_nn S _ _ _ i
  bill := fun v => (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => due_nn S _ _ _ i)).trans (hh _)
  panels := by
    intro D _ he i _ u hu hs hD
    obtain ⟨hp,ho⟩ := p.overlap hg he hu hs
    rw [due,ite_eq_left ho]
    exact (S i).rate.release hg p he (hc u.val hp i ho)
      (fun v => (per_le S _ _ v.val i).trans (hz v.val)) hu hD

end
end Erdos1183.Tree.Remote

