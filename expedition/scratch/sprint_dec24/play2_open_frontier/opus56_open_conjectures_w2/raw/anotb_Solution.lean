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

The two theorem statements are from the Formal Conjectures project.
Proofs added for this development. See NOTICE for the source revision.
-/
module

public import Runs.FinalEndpoint
public import Runs.TransportEstimate
public import Runs.GammaFinal

@[expose] public section

/-!
# Equal products of consecutive positive integers

The two finiteness statements are those of Google DeepMind's
Formal Conjectures, ErdosProblems/388.lean. The question of
enumerating all solutions is separate.
-/

namespace Erdos388

theorem erdos_388 :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite := by
  exact Consecutive.Final.erdos_388_of_divisor_estimates
    (Consecutive.Gamma.fixed_exclusion zero_lt_one)
    Consecutive.Final.pair_estimate

theorem erdos_388.variants.general (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 2 < k₁ ∧ 2 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      a * ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = b * ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite := by
  exact Consecutive.Final.erdos_388_general_of_divisor_estimates a b ha hb
    (Consecutive.Gamma.fixed_exclusion hb)
    Consecutive.Final.pair_estimate

end Erdos388
