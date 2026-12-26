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

This file was modified.
-/
module
public import Mathlib
public import OAI.NumberTheory.BSD.Assembly
import OAI.NumberTheory.EllipticRank.UpperOfArithmetic
import OAI.NumberTheory.RankCircuits.Analytic.HW.Radial
@[expose] public section

namespace HasseWeil

variable {K : Type*} [Field K] [NumberField K]

/-- The $L$-series of `E` has the meromorphic continuation `L` if `L` is meromorphic on
$\mathbb{C}$ and agrees with `E.LSeries` on $\operatorname{Re} s > 3/2$, where the series
converges absolutely. -/
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

end HasseWeil

namespace WeierstrassCurve.Affine

open HasseWeil

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : Affine K)

/-- Weak BSD asserts that the L-series admits a meromorphic continuation
whose order at one equals the Mordell–Weil rank. -/
def WeakBSD : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

end NumberField

namespace Rat

variable (E : Affine ℚ) [E.IsElliptic]

/-- The **weak Birch and Swinnerton-Dyer conjecture** over `ℚ`, a Clay Millennium Prize Problem. -/
theorem weakBSD_of_inputs
    (rankInput : OAI.NumberTheory.BSD.MainStatement)
    (seriesInput : ∀ {L : ℂ → ℂ}, OAI.NumberTheory.EllipticRank.IsLFunction E L →
        ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) : NumberField.WeakBSD E := by
  obtain ⟨hex, hrank⟩ := rankInput E inferInstance
  obtain ⟨L, hL, _⟩ := hex
  obtain ⟨a, ha, hr⟩ := hrank L hL
  refine ⟨L, ⟨fun z => (hL.1.analyticAt z).meromorphicAt, seriesInput hL⟩, ?_⟩
  change Module.rank ℤ E.Point = (a : Cardinal) at hr
  have hf := Module.finrank_eq_of_rank_eq hr
  rw [(hL.1.analyticAt 1).meromorphicOrderAt_eq, ha, ENat.map_natCast, hf]
  rfl

end Rat

end WeierstrassCurve.Affine

#print axioms WeierstrassCurve.Affine.Rat.weakBSD_of_inputs
#print axioms OAI.NumberTheory.EllipticRank.upper_of_arithmetic
#print axioms OAI.NumberTheory.RankCircuits.HW.Radial.rankBound
#print axioms OAI.NumberTheory.RankCircuits.HW.Radial.ellipticRH
#print axioms OAI.NumberTheory.RankCircuits.HW.IsCompletion.radial_iff
