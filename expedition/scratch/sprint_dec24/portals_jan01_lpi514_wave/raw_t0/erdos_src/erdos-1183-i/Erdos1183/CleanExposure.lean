import Erdos1183.CleanFlatten
import Erdos1183.CleanSheetBudget
import Erdos1183.CleanBankPrice

/-!
Combine the residual seed trials, ordinary slot trials, and replicated
current columns into one bank for a full ordered-list comparison.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

abbrev Full (ι : Type*) (κ : ℕ → ℕ → Type*) (U : Finset Slot) (g : Slot) (k : ℕ) :=
  ι ⊕ ((Σ u : U, κ u.val.1 u.val.2) ⊕ (Σ _ : Fin k, κ g.1 g.2))

variable {ι α τ : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  {g : Slot} {k : ℕ}

namespace Full

def seed (x : Full ι κ U g k → Bool) := Bank.left x
def stored (x : Full ι κ U g k → Bool) : Packed κ U := Bank.split (Bank.left (Bank.right x))
def copies (x : Full ι κ U g k → Bool) : Fin k → Column κ g :=
  Bank.split (Bank.right (Bank.right x))

end Full

namespace Machine

variable (M : Machine α τ κ U)

def whole (p : Bank ι) (g : Slot) (k : ℕ) : Bank (Full ι κ U g k) :=
  p.join ((Bank.collect (fun u : U => fun _ => M.rate u.val)).join
    (Bank.collect (fun _ : Fin k => fun _ => M.rate g)))

variable [Fintype ι] [DecidableEq ι] [∀ t h, Fintype (κ t h)]

theorem whole_E (p : Bank ι) (g : Slot) (k : ℕ)
    (f : (ι → Bool) → Packed κ U → (Fin k → Column κ g) → ℝ) :
    (M.whole p g k).law.E (fun x => f (Full.seed x) (Full.stored x) (Full.copies x)) =
      p.law.E (fun z => (product M.rowLaw).E (fun w =>
        (many (toss _ (M.rate g).2) k).E (f z w))) := by
  let a := fun u : U => (fun _ : κ u.val.1 u.val.2 => M.rate u.val)
  let b := fun _ : Fin k => (fun _ : κ g.1 g.2 => M.rate g)
  have he := Bank.join_E p ((Bank.collect a).join (Bank.collect b))
    (fun z x => f z (Bank.split (Bank.left x)) (Bank.split (Bank.right x)))
  refine he.trans ?_
  apply p.law.E_congr
  intro z
  rw [Bank.join_E (Bank.collect a) (Bank.collect b)
    (fun x y => f z (Bank.split x) (Bank.split y))]
  refine (Bank.collect_E a (fun w =>
    (Bank.collect b).law.E (fun y => f z w (Bank.split y)))).trans ?_
  apply (product M.rowLaw).E_congr
  intro w
  exact Bank.collect_E b (f z w)

end Machine
end
end Erdos1183.Near.Schedule
