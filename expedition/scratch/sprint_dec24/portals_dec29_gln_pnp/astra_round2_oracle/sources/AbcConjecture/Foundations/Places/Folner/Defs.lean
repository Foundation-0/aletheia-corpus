module

public import AbcConjecture.Foundations.Places.Pointed
public import AbcConjecture.Foundations.Places.Folner.Lindeberg

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

def KeptByPowers (f : SysFun Name) : Prop :=
  ∀ {m : ℕ} (c : Copies m) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → LeveledPartitionParty Name) (β : κ → ℝ), HasUnits v → (∀ i j, (x i j).IsOn (c.I j)) →
    f ⟨v, fun i => c.pow (x i), β⟩ = f ⟨v, fun i => LeveledPartitionParty.addList (List.ofFn (x i)), β⟩

structure Full extends PModel where
  normal : ∀ x x' : LeveledPartitionParty Name, x.Plus → x'.Plus → ∃ p q r, ∀ a b,
    FiniteLengthSystem.lg (M := M) ((F x).step a ⊓ (F x').step b) = normalCorner p q r a b
  powJ : KeptByPowers J
  powΔ : ∀ ℓ, ℓ.Prime → KeptByPowers (Δ ℓ)

namespace PModel
variable (P : PModel) (W : ℕ → CopyWord) (𝒰 : Ultrafilter ℕ)
def IsWordLim (J : SysFun Name) (Δ : ℕ → SysFun Name) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys Name ρ κ), s.Valid LeveledPartitionParty.Plus →
    Tendsto (fun i => P.J (s.mapLeveledPartitionParty (W i).ap)) 𝒰 (𝓝 (J s)) ∧
      ∀ ℓ : ℕ, ℓ.Prime → Tendsto (fun i => P.Δ ℓ (s.mapLeveledPartitionParty (W i).ap)) 𝒰 (𝓝 (Δ ℓ s))
end PModel

end AbcFoundations
