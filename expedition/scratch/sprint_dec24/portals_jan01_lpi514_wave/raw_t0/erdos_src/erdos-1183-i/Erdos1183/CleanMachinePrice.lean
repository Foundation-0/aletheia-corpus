import Erdos1183.CleanMachineTrace

/-!
A change of reading maps may be necessary when a new column is
revealed. The map may depend on the old history, subject to the
backward closure and query-size conditions below.
-/
namespace Erdos1183.Near.Schedule.Machine
open Finset Law
open scoped Classical
noncomputable section

variable {α τ β γ : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  [Fintype α] [Fintype τ] [∀ t h, Fintype (κ t h)]
  {M : Machine α τ κ U} {g : Slot} {μ ν ρ : Law (Store α κ U)}
  {π : Store α κ U → β} {σ : Store α κ U → γ} {v : ℕ} {c : ℝ}

def ReadsAt (g : Slot) (π : Store α κ U → β) (σ : Store α κ U → γ) (v : ℕ) :=
  (∀ x, ∃ q : Finset (κ g.1 g.2), q.card ≤ v ∧
    Reads (κ := fun _ => Bool) q (fun y => σ (record g x y))) ∧
  (∀ x x', π x = π x' → ∀ y, σ (record g x y) = σ (record g x' y))

def prior (M : Machine α τ κ U) (g : Slot) (ρ : Law (Store α κ U)) :=
  transport (ρ.step (fun _ => toss (κ g.1 g.2) (M.rate g).2))
    (fun z => record g z.1 z.2)

def factor (M : Machine α τ κ U) (g : Slot) (v : ℕ) :=
  Real.exp (M.cost g*v) / (1-∑ k, M.fee g k)

omit [Fintype τ] in
theorem prior_E (M : Machine α τ κ U) (g : Slot) (ρ : Law (Store α κ U))
    (f : Store α κ U → ℝ) :
    (M.prior g ρ).E f = ρ.E (fun x =>
      (toss (κ g.1 g.2) (M.rate g).2).E (fun y => f (record g x y))) := by
  rw [prior,transport_E,E_step]

theorem draws.dominates (h : M.draws g μ ν) (ho : M.ok g)
    (hr : ReadsAt g π σ v) (hd : Dominates μ ρ Set.univ π c) :
    Dominates ν (M.prior g ρ) Set.univ σ (M.factor g v * c) := by
  intro f hsee hnn
  let z := fun x => (toss (κ g.1 g.2) (M.rate g).2).E (fun y => f (record g x y))
  have hz : Sees π z := by
    intro x x' he
    exact (toss _ (M.rate g).2).E_congr fun y => hsee _ _ (hr.2 x x' he y)
  have hn : ∀ x, 0 ≤ z x := fun _ => (toss _ (M.rate g).2).E_nn (fun _ => hnn _)
  have he := hd z hz hn
  rw [cut_univ] at he
  have hq : (1-∑ k, M.fee g k) * ν.E f ≤ Real.exp (M.cost g*v) * μ.E z := by
    refine h.2 v f hnn ?_
    intro x _
    obtain ⟨q,hq,ht⟩ := hr.1 x
    refine ⟨q,hq,?_⟩
    exact fun y y' hy => hsee _ _ (ht y y' hy)
  rw [cut_univ,prior_E,factor,div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ (sub_pos.mpr ho.2.2.2),mul_comm (ν.E f),mul_assoc]
  exact hq.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)

end
end Erdos1183.Near.Schedule.Machine
