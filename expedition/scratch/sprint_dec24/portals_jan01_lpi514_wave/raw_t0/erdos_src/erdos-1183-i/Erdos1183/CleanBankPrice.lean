import Erdos1183.CleanIndependent
import Erdos1183.CleanSelectedKeys

/-!
Compare every reached prefix and the final corrected law with the
full independent bank. The seed may itself come from an earlier
comparison, with only its specified part available for key selection.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {α τ β : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  [Fintype α] [Fintype τ] [∀ t h, Fintype (κ t h)]
  {L : List Slot} {ν ρ : Law α} {c : ℝ}
  {π : α → β} {b : Keys β κ} {v : Slot → ℕ}

theorem Machine.Trace.scheduled {M : Machine α τ κ U} {base μ : Law (Store α κ U)}
    (tr : M.Trace base L μ) : ∀ g ∈ L, g ∈ U := by
  induction tr with
  | start => simp
  | @next P g μ ν _ hg _ _ _ ih =>
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact ih a ha
    · exact (List.mem_singleton.mp ha).symm ▸ hg

namespace Plan
variable {p : Plan α τ κ} {μ : Law p.Space}

omit [Fintype τ] in
theorem initial_project (p : Plan α τ κ) (b : Keys β κ)
    (hd : Dominates ν ρ Set.univ π c) :
    Dominates (p.initial ν) (p.code.independent ρ) Set.univ (project π b []) c := by
  intro f hr hn
  let F : α → ℝ := fun a => f (a,fun _ _ => false)
  have he : Sees π F := fun _ _ h => hr _ _ (project_empty h)
  have h := hd F he (fun _ => hn _)
  rw [cut_univ] at h
  rw [cut_univ,initial,transport_E,Machine.independent,E_step]
  refine h.trans_eq ?_
  congr 1
  apply ρ.E_congr
  intro a
  rw [← (product p.code.rowLaw).E_const (F a)]
  apply (product p.code.rowLaw).E_congr
  intro x
  exact hr _ _ (project_empty rfl)

theorem bank_upper (tr : p.code.Trace (p.initial ν) L μ)
    (hd : Dominates ν ρ Set.univ π c) (hc : 0 ≤ c)
    (hv : ∀ g ∈ L, ∀ a, (b (π a) g).card ≤ v g)
    (hu : ∀ g ∈ L, ∑ k, p.fee g k ≤ 1/2) :
    Dominates μ (p.code.independent ρ) Set.univ (project π b L)
      (Real.exp (L.map (p.code.payment v)).sum * c) := by
  have h := tr.upper (project_closure hv) (p.initial_project b hd) hc hu
  rwa [p.code.reference_fixed ρ tr.scheduled] at h

theorem corrected.bank (h : p.corrected ν μ)
    (hd : Dominates ν ρ Set.univ π c) (hc : 0 ≤ c)
    (hv : ∀ g ∈ p.slots, ∀ a, (b (π a) g).card ≤ v g)
    (hu : ∀ g ∈ p.slots, ∑ k, p.fee g k ≤ 1/2) :
    Dominates μ (p.code.independent ρ) Set.univ (project π b p.slots)
      (Real.exp (p.slots.map (p.code.payment v)).sum * c) :=
  bank_upper h.1 hd hc hv hu

end Plan
end
end Erdos1183.Near.Schedule
