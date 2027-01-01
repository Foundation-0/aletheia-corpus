import Erdos1183.CleanYKernel

/-!
A separate first-conditioning kernel for each pre-remote record,
chosen before exposing any other randomness. Using the whole
pre-record as the domain allows dummy records at impossible inputs.
-/
namespace Erdos1183.Near.Remote.Plane
open Finset Law
open scoped Classical
noncomputable section

variable {W : Type} {Ω D G α : Type*} {Λ : G → Type*} {J n : ℕ}
    [Fintype G] [Fintype W] [DecidableEq W]
    {p : Plane W G Λ D J n}

variable {X : Sigma Λ → Type*} {T : ∀ z, X z → Type*}
    [∀ z x, Fintype (T z x)]

theorem inspect (old : Ω → ∀ z, X z)
    (rows : ∀ z x, T z x → Restriction W)
    (record : ∀ z x, Nonempty (Records (rows z x) (p.band z.1) J n α)) :
    ∃ r : p.Kernel Ω,
      (∀ x y z, old x z = old y z → r.first x z = r.first y z) ∧
      (∀ x z y, 0 < (r.first x z).mass y → ∀ j, (rows z (old x z) j).keeps y) := by
  have ha : ∀ z x, ∃ μ : Law (W → Bool), (∀ y, 0 < μ.mass y → ∀ j,
      (rows z x j).keeps y) ∧ Controls μ (rate_nn J) (charge (p.band z.1) J) := by
    intro z x
    obtain ⟨a⟩ := record z x
    exact a.solve
  choose first hs hc using ha
  exact ⟨⟨fun x z => first z (old x z),fun x z => hc z (old x z)⟩,
    fun _ _ z he => congrArg (first z) he,fun x z => hs z (old x z)⟩

namespace Kernel
variable [DecidableEq G] [∀ g, DecidableEq (Λ g)] [∀ g, Fintype (Λ g)]
    (r : p.Kernel Ω)

theorem component {x : Ω} {y : Draws W Λ} (h : 0 < (product (r.law x)).mass y)
    (z : Sigma Λ) : 0 < (r.first x z).mass (y (.inr z)) := by
  by_contra! he
  have hz : (r.law x (.inr z)).mass (y (.inr z)) = 0 :=
    le_antisymm he ((r.first x z).nonneg _)
  exact h.ne' (prod_eq_zero (mem_univ (.inr z)) hz)

end Kernel
end
end Erdos1183.Near.Remote.Plane
