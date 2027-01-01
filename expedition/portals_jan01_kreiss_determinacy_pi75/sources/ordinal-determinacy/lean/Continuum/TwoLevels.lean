import Continuum.LongInitialLevel
namespace CanonicalContinuum.Referee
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
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Gap CanonicalContinuum.Coding CanonicalContinuum.Matrix
variable {ρ μ : UniversalDet.Ord} {n : ℕ} {s₁ : Strategy (Letter X)}
local notation "Κ" => ρ.toZFSet

theorem ListsFrom.two_levels (d : ListsFrom K V ρ) (w : Next V Ω₀ α) (r : Next V ρ κ) :
    Next K Ω₀ α ∧ Rows.Level K α ∧ Next K ρ κ ∧ Rows.Level K κ := by
  have a := (d.successor d.ground.omega_mem d.infinite).mpr w
  have c := Rows.after d.ground d.ground.omega_mem le_rfl (Limit.Runs.omega_dc d.ground d.dc) a
  obtain ⟨g,b,t⟩ := d.level r
  exact ⟨a,c,g,⟨b.uncountable,b.card,b.reg,t⟩⟩

theorem ListsFrom.successors (d : ListsFrom K V ρ) (w : Next V Ω₀ α)
    (r : Next V α β) (u : Next V β γ) :
    Next K Ω₀ α ∧ (α ≤ ρ → Next K α β ∧ (β ≤ ρ → Next K β γ)) := by
  have a := (d.successor d.ground.omega_mem d.infinite).mpr w
  refine ⟨a,?_⟩
  intro l
  have b := (d.successor a.mem l).mpr r
  exact ⟨b,fun j => (d.successor b.mem j).mpr u⟩

theorem ListsFrom.bounded_scheme (d : ListsFrom K V ρ) (w : Next V ρ κ) :
    (∀ (φ : Form (Fin 2)) (α : UniversalDet.Ord), α < κ → 0 < α →
      ∀ A, Defines K φ α.toZFSet A → IsPayoff K α.toZFSet A → Weak.Determined K α.toZFSet A) ↔
    (∀ α < κ, α.toZFSet ∈ K → 0 < α →
      ∀ A, IsPayoff K α.toZFSet A → OD K A → WinnerIn V α.toZFSet A) := by
  rw [scheme_below d.ground]
  have e (α) (l : α < κ) (v : α.toZFSet ∈ K) (A) :
      WinnerIn V α.toZFSet A ↔ Weak.Determined K α.toZFSet A :=
    or_congr (d.small_referee v (w.small _ l)) (d.small_referee v (w.small _ l))
  exact ⟨fun f α l v b A a h => (e α l v A).mpr (f α l v b A a h),
    fun f α l v b A a h => (e α l v A).mp (f α l v b A a h)⟩

end
end CanonicalContinuum.Referee
