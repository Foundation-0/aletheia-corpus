import Mathlib

noncomputable section
namespace GaussianFoundations.Existence
open Filter Topology
variable {X G H : Type*} [TopologicalSpace X] [Group G] [Group H]

scoped notation3 "∀ᵍ " (...) ", " r:(scoped p => Filter.Eventually p Filter.cocountable) => r

instance instCountableInterFilterCocountable_gaussianModel_1 {X : Type*} : CountableInterFilter (cocountable : Filter X) :=
  ⟨fun S c h => mem_cocountable.2 (by simpa [Set.compl_sInter] using c.biUnion fun s m => mem_cocountable.1 (h s m))⟩

instance instNeBotCocountableOfUncountable_gaussianModel {X : Type*} [Uncountable X] : (cocountable : Filter X).NeBot :=
  ⟨fun h => Set.not_countable_univ (α := X) (by simpa using mem_cocountable.1 (empty_mem_iff_bot.2 h))⟩

instance instUncountableComplex : Uncountable ℂ := Complex.ofReal_injective.uncountable

theorem cocountable_le_cofinite {X : Type*} : (cocountable : Filter X) ≤ cofinite := fun _ h => mem_cocountable.2 (mem_cofinite.1 h).countable

theorem ae_le_cocountable : MeasureTheory.ae (MeasureTheory.volume (α := ℂ)) ≤ cocountable :=
  fun _ h => (mem_cocountable.1 h).measure_zero _

variable (X G) in
structure Flat where
  toFun : X → X → G
  flat : ∀ᶠ x in cofinite, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, toFun x y * toFun y z = toFun x z

namespace Flat

instance : CoeFun (Flat X G) fun _ => X → X → G := ⟨toFun⟩

variable (ρ : Flat X G)

theorem self : ∀ᶠ x in cofinite, ρ x x = 1 := ρ.flat.mono fun _ h => by simpa using h.self_of_nhds.self_of_nhds

@[simps] def map (f : G →* H) : Flat X H :=
  ⟨fun x y => f (ρ x y), ρ.flat.mono fun _ h => h.mono fun _ h => h.mono fun _ h => by rw [← map_mul, h]⟩

@[simps] def prod (σ : Flat X H) : Flat X (G × H) :=
  ⟨fun x y => (ρ x y, σ x y), by
    filter_upwards [ρ.flat, σ.flat] with x h k
    filter_upwards [h, k] with y h k
    filter_upwards [h, k] with z h k using Prod.ext h k⟩

@[simps] def gauge (g : X → G) : Flat X G :=
  ⟨fun x y => g x * ρ x y * (g y)⁻¹, ρ.flat.mono fun _ h => h.mono fun _ h => h.mono fun _ h => by rw [← h]; group⟩

def Iso (σ : Flat X G) : Prop := ∃ g, ∀ᶠ x in cofinite, ∀ᶠ y in 𝓝 x, ρ.gauge g x y = σ x y

def Reduces (A : Subgroup G) : Prop := ∃ g, ∀ᶠ x in cofinite, ∀ᶠ y in 𝓝 x, ρ.gauge g x y ∈ A

end Flat
end GaussianFoundations.Existence
