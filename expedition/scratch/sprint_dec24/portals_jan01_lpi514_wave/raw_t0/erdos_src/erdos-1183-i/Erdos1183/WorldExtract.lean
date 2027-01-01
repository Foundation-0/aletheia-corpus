import Erdos1183.WorldPins
import Erdos1183.CleanPhysical

/-! Seed extraction works for arbitrary key types. -/
namespace Erdos1183.Near.Schedule.Full
open Finset Law
open scoped Classical
noncomputable section

variable {ι α τ : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  {g d e : Slot} {n : ℕ} {f : ∀ u l, κ u l → ι}
  {a b : Fin n} {k : κ d.1 d.2} {k' : κ e.1 e.2}

theorem seed_extract [DecidableEq ι] [∀ u l, Fintype (κ u l)]
    {s : Finset ι} {e : Full ι κ U g n} (he : e ∈ seedSet U g n s) :
    ∃ i ∈ s, Sum.inl i = e := mem_image.mp he

theorem double_at {s : ℕ} {K : Type*} {D E : DecidableEq K} {k : Fin s → K}
    (h : @Double s K D k) : @Double s K E k := by
  rw [Subsingleton.elim E D]
  exact h

end
end Erdos1183.Near.Schedule.Full
