import Erdos1183.TreeClockEligible

/-! Deterministic addresses that can ever be eligible, independently
of the signs or of the defect account. -/

namespace Erdos1183.Tree.Address
open Finset Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {B N L : ℕ} {F : Profile B} {e₀ : ℕ → ℕ}
    {f : ℕ → ℕ → ℝ} {w : ℕ → Bool} {b : Bool} {r : Address}

structure Legal (F : Profile B) (N L : ℕ) (r : Address) : Prop where
  enough : L ≤ r.n
  start : 0 ∈ r.shifts
  inside : ∀ t ∈ r.shifts, r.x+t+r.n ≤ N+1
  few : r.shifts.card^F.c ≤ r.n
  old : r.old ⊆ r.shifts

theorem Eligible.legal (h : Eligible F e₀ N L w b f r) : Legal F N L r :=
  ⟨h.enough,h.start,h.inside,h.few,h.old⟩

namespace Legal
variable (h : Legal F N L r)
include h

theorem size : r.n ≤ N+1 := by have := h.inside _ h.start; omega

theorem support : r.region ⊆ range (N+1) := by
  intro y hy
  obtain ⟨a,ha,i,hi,rfl⟩ := region_mem.mp hy
  exact mem_range.mpr (lt_of_lt_of_le (Nat.add_lt_add_left hi _) (h.inside _ ha))

theorem shifts : r.shifts.card ≤ r.n :=
  (Nat.le_self_pow F.positive.2.2.1.ne' _).trans h.few

end Legal
end
end Erdos1183.Tree.Address
