import VerificationMaster.Complement
import ExteriorHigh.FlowDistinct

namespace VerificationMaster.Selection
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small ExteriorHigh Foundations Descriptive
variable {M X K A B U Z' : Z} {χ : Ord} {μ : List (Letter X) → Z} {x : Play (Letter X)}

/-- One assignment of measures works in both conventions. The sequence
of positions at which to take tower labels is an internal sequence. -/
def Both (M X A : Z) (χ : Ord) :=
  ∃ K : Z, ∃ μ : List (Letter X) → Z, System M X K χ μ ∧
    WeakSystem M X K χ List.length μ ∧ Function.Injective μ ∧
    (∀ x : Play (Letter X), playZ x ∈ M →
      (∀ ρ, Selects M K List.length μ x ρ ↔ ρ = fun n => μ (prefixAt x n)) ∧
      ((∃ ρ, Selects M K List.length μ x ρ ∧ WellFoundedTower M K ρ) ↔ playZ x ∈ A) ∧
      (WellFoundedTower M K (fun n => μ (prefixAt x n)) ↔ playZ x ∈ A)) ∧
    ∃ t : tree (Letter X × Letter K), treeZ t ∈ M ∧
      (∀ l : List (Letter X), ∃ B ∈ μ l, ∀ p ∈ B, pair (posZ l) p ∈ treeZ t) ∧
      ∀ x : Play (Letter X), playZ x ∈ M →
        (Projects t (Tracks M K) x ↔ playZ x ∈ A)

theorem from_rich (m : ModelsZF M) (hx : X ∈ M) (h : Flow.Rich M X A χ) :
    Both M X A χ := by
  obtain ⟨K,μ,s,d,w,t⟩ := h
  exact ⟨K,μ,s,weak m hx s d,d,fun x p =>
    ⟨unique m hx s p,(representation m hx s p).trans (w x p),w x p⟩,t⟩

theorem strong (h : Both M X A χ) : Homogeneous M X A χ := by
  obtain ⟨K,μ,s,_,_,w,t⟩ := h
  exact ⟨K,μ,s,fun x p => (w x p).2.2,t⟩

theorem weakly (h : Both M X A χ) :
    ∃ K : Z, ∃ d : List (Letter X) → ℕ, ∃ μ : List (Letter X) → Z,
      WeakSystem M X K χ d μ ∧ ∀ x : Play (Letter X), playZ x ∈ M →
        ((∃ ρ, Selects M K d μ x ρ ∧ WellFoundedTower M K ρ) ↔ playZ x ∈ A) := by
  obtain ⟨K,μ,_,s,_,w,_⟩ := h
  exact ⟨K,_,μ,s,fun x p => (w x p).2.1⟩

end
end VerificationMaster.Selection
