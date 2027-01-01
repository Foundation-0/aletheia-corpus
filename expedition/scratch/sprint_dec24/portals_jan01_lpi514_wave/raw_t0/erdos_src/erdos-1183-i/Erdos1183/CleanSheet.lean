import Erdos1183.CleanEvidence
import Erdos1183.CleanTransport

/-!
A single comparison list is sufficient. Its old law, selected sites,
frozen assignments and literal supports may all be specific to this
list. Evidence is required only along the successive extensions of
that list. The upper numerical prices are fixed before the leaf.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

def Along {τ : Type*} (P : List τ → τ → Prop) : List τ → Prop
  | [] => True
  | j::h => Along P h ∧ P h j

variable {τ ι α Y : Type*} {κ : ℕ → ℕ → Type*} [∀ t h, Fintype (κ t h)]
    [DecidableEq ι] [DecidableEq α] [Fintype ι] [Fintype Y]
    {h : List τ} {q : List τ → τ → Price}

def listPrice (q : List τ → τ → Price) (h : List τ) (j : τ) := (q h j).upper

def baseCost (q : List τ → τ → Price) (h : List τ) (j : τ) := (q h j).base

structure Sheet (κ : ℕ → ℕ → Type*) [∀ t h, Fintype (κ t h)]
    (ι α Y : Type*) [DecidableEq ι] [DecidableEq α] [Fintype Y]
    (q : List τ → τ → Price) (h : List τ) where
  old : Law Y
  bank : Y → Bank ι
  fees : Fees α Y
  sites : List τ → τ → Finset α
  events : Y → List τ → τ → Set (ι → Bool)
  scope : Y → List τ → τ → Finset ι
  distinct : Distinct sites h
  selected : Selected old (priorScope sites h) fees.times fees.hit fees.mass
  justified : ∀ y, Along (fun l j =>
    Reads (κ := fun _ => Bool) (scope y l j) (ind (events y l j)) ∧
    Evidence κ (bank y) (priorScope (scope y) l) fees y (events y l j) (q l j)
      (sites l j)) h

namespace Sheet

variable {scope : List τ → τ → Finset ι} {E : List τ → τ → Set (ι → Bool)}
    {sites : List τ → τ → Finset α} {bank : Bank ι} {b : Fees α Y} {y : Y}

omit [Fintype Y] in
theorem fold (he : Along (fun l j =>
    Reads (κ := fun _ => Bool) (scope l j) (ind (E l j)) ∧
    Evidence κ bank (priorScope scope l) b y (E l j) (q l j) (sites l j)) h) :
    Reads (κ := fun _ => Bool) (priorScope scope h) (literal E h) ∧
    bank.law.E (literal E h) ≤
      ledger (perSite (baseCost q) sites (b.actual y)) h ∧
    ledger (perSite (baseCost q) sites b.average) h ≤ ledger (listPrice q) h := by
  induction h with
  | nil =>
    refine ⟨fun _ _ _ => rfl,?_,le_rfl⟩
    simp [literal,ledger]
  | cons j h ih =>
    obtain ⟨hr,hi,hb⟩ := ih he.1
    have hn : 0 ≤ perSite (baseCost q) sites (b.actual y) h j :=
      mul_nonneg (q h j).base_nn (prod_nonneg fun i _ => b.nn y i)
    have hg : ∀ l j, 0 ≤ perSite (baseCost q) sites b.average l j :=
      fun l k => mul_nonneg (q l k).base_nn (prod_nonneg fun i _ => b.positive i)
    refine ⟨hr.mul he.2.1,?_,?_⟩
    · exact (he.2.2.step hr (literal_nn E h)).trans (mul_le_mul_of_nonneg_left hi hn)
    · exact mul_le_mul he.2.2.bound hb (ledger_nn hg h) (q h j).upper_nn

def value (S : Sheet κ ι α Y q h) :=
  S.old.E (fun y => (S.bank y).law.E (literal (S.events y) h))

theorem price (S : Sheet κ ι α Y q h) : S.value ≤ ledger (listPrice q) h := by
  obtain ⟨y,hy⟩ := supported S.old
  let _ : Nonempty Y := ⟨y⟩
  have hpay := S.selected.ledger (base := baseCost q) (w := S.fees.weight)
    S.distinct (fun l k => (q l k).base_nn)
    (fun i _ => S.fees.weight_nn i) (fun i _ => S.fees.mass_nn i)
  refine le_trans ?_ (hpay.trans (fold (S.justified y)).2.2)
  apply S.old.E_mono
  exact fun v => (fold (S.justified v)).2.1

end Sheet
end
end Erdos1183.Near.Schedule
