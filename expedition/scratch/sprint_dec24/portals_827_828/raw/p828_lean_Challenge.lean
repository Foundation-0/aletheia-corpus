module

public import Mathlib

@[expose] public section

/-! # Challenge: the Mandelbrot set is locally connected

This file imports only Mathlib. `lake comparator` checks that `Solution.lean` proves exactly these statements (configuration: `comparator.json`).

* `mandelbrot_locallyConnected`: the set of all `c` for which the orbit of `0` under `z ↦ z ^ 2 + c` is bounded, with the topology of `ℂ`, is a locally connected space;
* `mandelbrot_locallyConnected_metric`: the same without a topology on a subtype: in terms of `‖w - c‖` and connected subsets of `ℂ`. -/

/-- **The Mandelbrot set is locally connected.** -/
theorem mandelbrot_locallyConnected : LocallyConnectedSpace {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)} := by
  sorry

/-- each point `c` of the Mandelbrot set has, in each `ε`-disk, a connected set `V` of points of the Mandelbrot set that contains all its points near `c` -/
theorem mandelbrot_locallyConnected_metric (S : Set ℂ) (hS : ∀ c : ℂ, c ∈ S ↔ ∃ C : ℝ, ∀ n : ℕ, ‖(fun z : ℂ => z ^ 2 + c)^[n] 0‖ ≤ C) :
    ∀ c ∈ S, ∀ ε > 0, ∃ V : Set ℂ, V ⊆ S ∧ IsConnected V ∧ c ∈ V ∧ (∀ w ∈ V, ‖w - c‖ < ε) ∧ ∃ δ > 0, ∀ w ∈ S, ‖w - c‖ < δ → w ∈ V := by
  sorry
