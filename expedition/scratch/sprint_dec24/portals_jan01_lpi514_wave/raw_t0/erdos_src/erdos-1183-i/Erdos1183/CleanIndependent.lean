import Erdos1183.CleanEnsemble
import Erdos1183.CleanTraceFee

/-!
The product reference bank is invariant under every one-column draw.
This gives a comparison to the original product on complete banks
without a distributional assumption on the unread future columns.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {α τ : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  {g : Slot} {L : List Slot}

theorem record_update (hg : g ∈ U) (a : α) (x : Packed κ U) (v : Column κ g) :
    record g (a,x) v =
      (a,Function.update x (⟨g,hg⟩ : U) v) := by
  refine Prod.ext rfl ?_
  funext j
  obtain ⟨j,hj⟩ := j
  by_cases he : g = j
  · subst j
    simp [record]
  · have he' : (⟨j,hj⟩ : U) ≠ ⟨g,hg⟩ := fun e => he (congrArg Subtype.val e.symm)
    simp [record,he,Function.update_of_ne he']

theorem law_eq [Fintype α] {μ ν : Law α} (h : ∀ f, μ.E f = ν.E f) : μ = ν := by
  cases μ
  cases ν
  congr 1
  funext x
  simpa [Law.E] using h (fun y => if x = y then 1 else 0)

namespace Machine
variable [Fintype α] [∀ t h, Fintype (κ t h)]
  (M : Machine α τ κ U) (ν : Law α)

def rowLaw (k : U) := toss (κ k.val.1 k.val.2) (M.rate k.val).2

def independent := ν.step (fun _ => product M.rowLaw)

theorem prior_fixed (hg : g ∈ U) :
    M.prior g (M.independent ν) = M.independent ν := by
  apply law_eq
  intro f
  rw [prior_E,independent,E_step,E_step]
  apply ν.E_congr
  intro a
  let k : U := ⟨g,hg⟩
  have he := E_replace M.rowLaw k (M.rowLaw k) (fun x => f (a,x))
  rw [Function.update_eq_self] at he
  refine Eq.trans ?_ he.symm
  apply (product M.rowLaw).E_congr
  intro x
  apply (M.rowLaw k).E_congr
  intro y
  rw [record_update hg]

theorem reference_fixed (h : ∀ g ∈ L, g ∈ U) :
    M.reference (M.independent ν) L = M.independent ν := by
  induction L with
  | nil => rfl
  | cons g gs ih =>
    unfold reference
    rw [List.foldl_cons,M.prior_fixed ν (h _ List.mem_cons_self)]
    exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg))

end Machine
end
end Erdos1183.Near.Schedule
