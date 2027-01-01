import Continuum.BlockArithmetic
namespace CanonicalContinuum.Diagram
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q w l m₁ b₁ p₁ : Z}

namespace Blocks
open UniversalDet.Recurrence
variable {γ₀ : UniversalDet.Ord → UniversalDet.Ord}
variable {β₀ σ₀ : UniversalDet.Ord}
local notation "ℓ" => (fun i => Ordinal.toZFSet (γ₀ i))

open CanonicalContinuum.Matrix

/-- Numerical conclusions required after all tails, stated one block at a time. -/
def Pattern (M N : Z) (g : UniversalDet.Ord → UniversalDet.Ord) :=
  ∀ i : UniversalDet.Ord, i.toZFSet ∈ N → ∃ δ,
    Next N (g i) δ ∧ Next N δ (g (i+1)) ∧
      (¬ Bit M i.toZFSet → Lists N δ.toZFSet (space N (g i).toZFSet)) ∧
      (Bit M i.toZFSet → LargePower N (g i).toZFSet (g (i+1)).toZFSet)

theorem test (m : ModelsZF M) (n : ModelsZF N) (g : Scheme N γ₀) (h : Pattern M N γ₀)
    (a : x ∈ N) : Read N (ℓ 0) x ↔ Bit M x := by
  by_cases o : x.IsOrdinal
  · have e := o.toZFSet_rank_eq
    rw [← e] at a ⊢
    obtain ⟨δ,b,c,k,l⟩ := h _ a
    rw [read_iff n g a]
    exact ⟨fun w => Classical.byContradiction fun v =>
      w ((small_iff n (g.present _ a) b).mpr (k v)),
      fun w => conflict n (g.present _ a) b c (l w)⟩
  exact ⟨fun w => (o (Listing.ordinal_iff.mp w.1)).elim,fun w => (o (ordinal m w)).elim⟩

theorem visible (m : ModelsZF M) (n : ModelsZF N) (g : Scheme N γ₀) (h : Pattern M N γ₀) :
    Visible M N := by
  have d : Def N ZFSet.IsOrdinal (ℓ 0) := parameter (initial n g) (isOrdinal_toZFSet _)
  exact ((Pred.of_code n (read_code none (some ()))).fix d).change (fun _ a => test m n g h (a ()))

theorem same (p : Prefixes M N) (g : Scheme N γ₀) (h : Pattern M N γ₀) :
    HOD N = HOD M :=
  le_antisymm p.hod_down (from_class p.ground p.model.1 p.sub (visible p.ground p.model.1 g h))

theorem shared {γ₁ : UniversalDet.Ord → UniversalDet.Ord}
    (p : Prefixes M N) (q : Prefixes M B)
    (g : Scheme N γ₀) (h : Pattern M N γ₀) (j : Scheme B γ₁) (k : Pattern M B γ₁) :
    HOD N = HOD M ∧ HOD B = HOD M := ⟨same p g h,same q j k⟩

end Blocks
end
end CanonicalContinuum.Diagram
