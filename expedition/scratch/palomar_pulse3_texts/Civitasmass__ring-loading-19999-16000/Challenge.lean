/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

/-!
# Palomar Challenge: Ring Loading Constant Upper Bound ($C_{95} \le \frac{19999}{16000}$)

States the one-dimensional sequence discrepancy theorem defining the
Schrijver–Seymour–Winkler ring loading constant $\beta = C_{95}$
(Schrijver–Seymour–Winkler 1998; Skutella 2016; Däubel 2022), establishing the
unconditional upper bound

$$C_{95} \le \frac{5}{4} - \frac{1}{16000} = \frac{19999}{16000} = 1.2499375.$$

The theorem is stated directly using only standard Mathlib types (`ℕ`, `Fin`,
`ℝ`, `Finset.sum`), with no custom definitions. By the classical uncrossing
reduction of Schrijver, Seymour, and Winkler (1998) (not separately mechanized
here), any upper bound $C_{95} \le \alpha$ implies that every fractional (split)
routing of a Ring Loading instance can be rounded to an unsplittable routing
increasing every edge load by at most $\alpha D$, and in particular
$L \le L^* + \frac{19999}{16000} D$.
-/

@[expose] public section

/-- **Theorem 1.1 (Ring Loading Constant Upper Bound).**
For every $m \ge 0$ and all real numbers $u_i, v_i \ge 0$ with $u_i + v_i \le 1$
($1 \le i \le m$), there exist signs $z_i \in \{v_i, -u_i\}$ such that
$$\left|\sum_{i < k} z_i - \sum_{i \ge k} z_i\right| \le \frac{19999}{16000}$$
for every cut $k \in \{0, 1, \dots, m\}$. -/
theorem ring_loading_19999_16000
    (m : ℕ) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u i + v i ≤ 1) :
    ∃ z : Fin m → ℝ, (∀ i, z i = v i ∨ z i = -u i) ∧
      ∀ k : Fin (m + 1),
        |(∑ i : Fin m with i.1 < k.1, z i) - (∑ i : Fin m with k.1 ≤ i.1, z i)|
          ≤ 19999 / 16000 := by
  sorry
