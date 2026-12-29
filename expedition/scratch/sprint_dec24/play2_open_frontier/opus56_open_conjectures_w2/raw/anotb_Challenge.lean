/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Two statements extracted from FormalConjectures/ErdosProblems/388.lean,
revision 685248b9d6c7d694d8f07fa39723ebd7d4c32768. The imports and
comments have been adapted for standalone comparison. This module
describes the problems. The proofs in Solution do not import it.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Basic

/-!
# Equal products of consecutive positive integers

Erdős asked whether two disjoint blocks, each containing at least
four positive integers, can have equal products in infinitely many
ways. The two lengths may vary independently. The second statement
also fixes a ratio between the products and lowers both thresholds
to three. The request for a list of all solutions is separate.
-/

@[expose] public section

namespace Erdos388

/-- Only finitely many pairs of disjoint blocks of length at least four
have equal products. -/
theorem erdos_388 :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite := by
  sorry

/-- For each pair of positive multipliers there are only finitely many
solutions in disjoint blocks of length at least three. -/
theorem erdos_388.variants.general (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 2 < k₁ ∧ 2 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      a * ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = b * ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite := by
  sorry

end Erdos388
