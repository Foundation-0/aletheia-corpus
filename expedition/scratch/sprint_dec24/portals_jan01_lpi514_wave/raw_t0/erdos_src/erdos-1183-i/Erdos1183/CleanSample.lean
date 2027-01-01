import Erdos1183.CleanExposure

/-!
Decode a seed from a frozen exterior, an old process and a collection
of independent Bernoulli entries. The exterior and allocation law can
be chosen anew for every complete list.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

structure Source (α Ξ Y ι : Type*) [Fintype Ξ] [Fintype Y] where
  outside : Law Ξ
  old : Ξ → Law Y
  bank : Ξ → Y → Bank ι
  decode : Ξ → Y → (ι → Bool) → α

variable {ι α τ Ξ Y : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι] [Fintype α]
  [∀ t h, Fintype (κ t h)]

namespace Source

variable (A : Source α Ξ Y ι)

def law : Law α :=
  transport ((A.outside.step A.old).step (fun z => (A.bank z.1 z.2).law))
    (fun z => A.decode z.1.1 z.1.2 z.2)

def read {g : Slot} {k : ℕ} (ξ : Ξ) (y : Y) (x : Full ι κ U g k → Bool) :
    Store α κ U := (A.decode ξ y (Full.seed x),Full.stored x)

theorem reference (M : Machine α τ κ U) (g : Slot) (k : ℕ)
    (f : Store α κ U → (Fin k → Column κ g) → ℝ) :
    (M.independent A.law).E (fun w =>
        (many (toss _ (M.rate g).2) k).E (f w)) =
      A.outside.E (fun ξ => (A.old ξ).E (fun y =>
        (M.whole (A.bank ξ y) g k).law.E
          (fun x => f (A.read ξ y x) (Full.copies x)))) := by
  rw [Machine.independent,E_step,law,transport_E,E_step,E_step]
  apply A.outside.E_congr
  intro ξ
  apply (A.old ξ).E_congr
  intro y
  exact (M.whole_E (A.bank ξ y) g k (fun z w => f (A.decode ξ y z,w))).symm

end Source

theorem literal_full {Ω : Type*} {h : List τ} {E : List τ → τ → Set Ω}
    {x : Ω} (he : Along (fun l j => x ∈ E l j) h) : literal E h x = 1 := by
  induction h with
  | nil => rfl
  | cons j h ih => rw [literal,ih he.1,ind_of_mem he.2,mul_one]

end
end Erdos1183.Near.Schedule
