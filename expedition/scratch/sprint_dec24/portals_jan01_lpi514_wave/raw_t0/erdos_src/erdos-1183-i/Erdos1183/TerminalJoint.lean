import Erdos1183.TerminalOverlap

/-! Row conventions for JOINT. Bases are absolute at offset zero,
gaps are one less than the number of sites for a positive step.
All rows receive the same offset in [0,M]. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

structure RunRow where
  base : ℕ
  step : ℕ
  gaps : ℕ
  deriving DecidableEq

def RunRow.sites (u : RunRow) (j : ℕ) : Finset ℕ :=
  row (u.base+j) u.step u.gaps

@[simp] theorem RunRow.mem_sites {u : RunRow} {j x : ℕ} :
    x ∈ u.sites j ↔ ∃ t ≤ u.gaps, u.base+j+t*u.step = x := mem_row

def success (S : Finset ℕ) (M : ℕ) (rs : List RunRow) : Finset ℕ :=
  (range (M+1)).filter fun j => ∀ u ∈ rs, u.sites j ⊆ S

@[simp] theorem mem_success {S : Finset ℕ} {M j : ℕ} {rs : List RunRow} :
    j ∈ success S M rs ↔ j ≤ M ∧ ∀ u ∈ rs, u.sites j ⊆ S := by
  simp only [success,mem_filter,mem_range,Nat.lt_succ_iff]

end Erdos1183.Terminal
