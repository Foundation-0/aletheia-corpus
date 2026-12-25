import Conjectures.RandomClusterRegular.Axis

/-!
# The Tutte growth rate of locally tree-like regular graphs

For `d ≥ 2` and every sequence of `d`-regular simple graphs on `n i → ∞` vertices with `o(n i)`
vertices on cycles of each bounded length, `T(G i; x, y) ^ (1 / n i)` converges to a limit that
does not depend on the sequence.

* `universal_limit`: all `x > 0` and `y > 0`.
* `universal_limit_of_pos`: all `x > 0` and `y ≥ 0`.
* `universal_limit_axis`: `x = 0` and `y > 0`, for graphs without bridges.
* `universal_limit_origin`: the limit at the origin is zero.
* `universal_limit_bridgeless`: all `x ≥ 0` and `y ≥ 0`, for graphs without bridges.

The proof splits the range into parts.

* `x ≥ 1`, `y ≥ 1` and `(x - 1) (y - 1) < 2`: component interpolation (`Interpolation`).
* `x ≥ 1`, `y > 1` and `(x - 1) (y - 1) ≥ 2`: comparison with a ferromagnetic two-spin model and
  the free energy of that model (`TwoSpin`, `FreeEnergy`, `Comparison`).
* `0 < x < 1`, `y > 1`, `d ≥ 3`: signed cluster sums with one pinned vertex per component
  (`SignedBase`, `SignedMarks`, `SignedForest`, `SignedError`, `SignedBound`, `SignedRec`,
  `SignedNode`, `SignedGraph`, `SignedEnd`).
* `0 < x < 1`, `y > 1`, `d = 2`: comparison with `x = 1` through spanning forests, and `y = 1`
  from `y > 1` by a two-sided bound, for every `d ≥ 2` (`SignedFinal`).
* `x > 0`, `0 < y < 1` (and `y = 0`): comparison with `y = 1` through Tutte's activity expansion
  (`Activities`).
* `x = 0`, `y > 0`, without bridges: the signed cluster sums also work at this endpoint, where
  pinning costs a bounded factor because no edge is a bridge (`SignedEnd`, `SignedFinal`), and
  for `y < 1` the activity expansion is reordered using a representative of each cut (`Axis`).
-/

open Filter SimpleGraph Finset
open scoped Classical Topology

namespace RandomClusterRegular

/-- Passing from the logarithm to the root when positivity is known for nonempty graphs. -/
lemma tutte_root_limit' {x y t : ℝ} {n : ℕ → ℕ} {G : (i : ℕ) → SimpleGraph (Fin (n i))}
    (top : Tendsto n atTop atTop) (pos : ∀ i, 0 < n i → 0 < T (G i).edgeFinset x y)
    (h : Tendsto (fun i => Real.log (T (G i).edgeFinset x y) / n i) atTop (𝓝 t)) :
    Tendsto (fun i => tutteValue (G i) x y ^ (1 / (n i : ℝ))) atTop (𝓝 (Real.exp t)) := by
  refine (Real.continuous_exp.tendsto _ |>.comp h).congr' ?_
  filter_upwards [top.eventually_ge_atTop 1] with i hi
  simp only [Function.comp]
  rw [tutteValue_eq, Real.rpow_def_of_pos (pos i hi), mul_one_div]

/-- **The Tutte growth rate on locally tree-like regular graphs, for `x ≥ 1` and `y ≥ 0`.** -/
theorem universal_limit_of_one_le (d : ℕ) (hd : 2 ≤ d) (x y : ℝ) (hx : 1 ≤ x) (hy : 0 ≤ y) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))),
      Tendsto n atTop atTop → (∀ i v, (G i).degree v = d) →
      (∀ L : ℕ, Tendsto (fun i => shortFraction (G i) L) atTop (𝓝 0)) →
      Tendsto (fun i => tutteValue (G i) x y ^ (1 / (n i : ℝ))) atTop (𝓝 t) := by
  rcases le_or_gt 1 y with h1 | h1
  · obtain ⟨t, ht⟩ := log_limit_of_one_le d hd x y hx h1
    exact ⟨Real.exp t, fun n G a b c => tutte_root_limit (ht n G ⟨a, b, c⟩)⟩
  · obtain ⟨t, ht⟩ := log_limit_of_one_le d hd x 1 hx le_rfl
    refine ⟨Real.exp t, fun n G a b c => tutte_root_limit ?_⟩
    have hG : LargeGirthSeq d n G := ⟨a, b, c⟩
    exact ylow_limit (by linarith) hy h1.le hG (ht n G hG).2

/-- **The Tutte growth rate on locally tree-like regular graphs, for `x > 0`, `y ≥ 0`.** -/
theorem universal_limit_of_pos (d : ℕ) (hd : 2 ≤ d) (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))),
      Tendsto n atTop atTop → (∀ i v, (G i).degree v = d) →
      (∀ L : ℕ, Tendsto (fun i => shortFraction (G i) L) atTop (𝓝 0)) →
      Tendsto (fun i => tutteValue (G i) x y ^ (1 / (n i : ℝ))) atTop (𝓝 t) := by
  rcases le_or_gt 1 x with hx1 | hx1
  · exact universal_limit_of_one_le d hd x y hx1 hy
  have nb : ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))), x = 0 → ∀ i,
      Bridgeless (G i) := fun _ _ h => absurd h hx.ne'
  rcases le_or_gt 1 y with h1 | h1
  · obtain ⟨t, ht⟩ := log_limit_of_lt_one d hd x y hx.le hx1 h1
    refine ⟨Real.exp t, fun n G a b c => ?_⟩
    obtain ⟨pos, lim⟩ := ht n G ⟨a, b, c⟩ (nb n G)
    exact tutte_root_limit' a pos lim
  · obtain ⟨t, ht⟩ := log_limit_of_lt_one d hd x 1 hx.le hx1 le_rfl
    refine ⟨Real.exp t, fun n G a b c => ?_⟩
    have hG : LargeGirthSeq d n G := ⟨a, b, c⟩
    exact tutte_root_limit (ylow_limit hx hy h1.le hG (ht n G hG (nb n G)).2)

/-- **The Tutte growth rate on locally tree-like regular graphs, for all `x > 0`, `y > 0`.** -/
theorem universal_limit (d : ℕ) (hd : 2 ≤ d) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))),
      Tendsto n atTop atTop → (∀ i v, (G i).degree v = d) →
      (∀ L : ℕ, Tendsto (fun i => shortFraction (G i) L) atTop (𝓝 0)) →
      Tendsto (fun i => tutteValue (G i) x y ^ (1 / (n i : ℝ))) atTop (𝓝 t) :=
  universal_limit_of_pos d hd x y hx hy.le

/-- **The line `x = 0`, for `y > 0` and graphs without bridges.** -/
theorem universal_limit_axis (d : ℕ) (hd : 2 ≤ d) (y : ℝ) (hy : 0 < y) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))),
      Tendsto n atTop atTop → (∀ i v, (G i).degree v = d) →
      (∀ L : ℕ, Tendsto (fun i => shortFraction (G i) L) atTop (𝓝 0)) →
      (∀ i u v, (G i).Adj u v → ¬ (G i).IsBridge s(u, v)) →
      Tendsto (fun i => tutteValue (G i) 0 y ^ (1 / (n i : ℝ))) atTop (𝓝 t) := by
  have bl : ∀ (m : ℕ) (H : SimpleGraph (Fin m)), (∀ u v, H.Adj u v → ¬ H.IsBridge s(u, v)) →
      Bridgeless H := fun m H h u v a => not_not.1 (mt isBridge_iff.2 (h u v a))
  rcases le_or_gt 1 y with h1 | h1
  · obtain ⟨t, ht⟩ := log_limit_of_lt_one d hd 0 y le_rfl zero_lt_one h1
    refine ⟨Real.exp t, fun n G a b c br => ?_⟩
    obtain ⟨pos, lim⟩ := ht n G ⟨a, b, c⟩ fun _ i => bl _ _ (br i)
    exact tutte_root_limit' a pos lim
  · obtain ⟨t, ht⟩ := log_limit_of_lt_one d hd 0 1 le_rfl zero_lt_one le_rfl
    refine ⟨Real.exp t, fun n G a b c br => ?_⟩
    have hG : LargeGirthSeq d n G := ⟨a, b, c⟩
    obtain ⟨pos1, lim1⟩ := ht n G hG fun _ i => bl _ _ (br i)
    obtain ⟨pos, lim⟩ := axis_ylow le_rfl zero_le_one hy h1.le hG (fun i => bl _ _ (br i)) pos1 lim1
    exact tutte_root_limit' a pos lim

/-- **The origin:** the limit is zero. -/
theorem universal_limit_origin (d : ℕ) (hd : 2 ≤ d) (n : ℕ → ℕ)
    (G : (i : ℕ) → SimpleGraph (Fin (n i))) (top : Tendsto n atTop atTop)
    (reg : ∀ i v, (G i).degree v = d) :
    Tendsto (fun i => tutteValue (G i) 0 0 ^ (1 / (n i : ℝ))) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [top.eventually_ge_atTop 1] with i hi
  have card : 2 * (G i).edgeFinset.card = n i * d := by
    have h := (G i).sum_degrees_eq_twice_card_edges
    rw [sum_congr rfl fun v _ => reg i v, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at h
    exact h.symm
  have ne : (G i).edgeFinset.Nonempty := by
    rw [← card_pos]
    have := Nat.mul_le_mul hi hd
    omega
  have n0 : (1 : ℝ) / n i ≠ 0 := by
    have : (0 : ℝ) < n i := by exact_mod_cast hi
    positivity
  rw [tutteValue_eq, T_zero_zero _ ne, Real.zero_rpow n0]

/-- **The Tutte growth rate on locally tree-like regular graphs without bridges, for all `x ≥ 0`
and `y ≥ 0`.** -/
theorem universal_limit_bridgeless (d : ℕ) (hd : 2 ≤ d) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))),
      Tendsto n atTop atTop → (∀ i v, (G i).degree v = d) →
      (∀ L : ℕ, Tendsto (fun i => shortFraction (G i) L) atTop (𝓝 0)) →
      (∀ i u v, (G i).Adj u v → ¬ (G i).IsBridge s(u, v)) →
      Tendsto (fun i => tutteValue (G i) x y ^ (1 / (n i : ℝ))) atTop (𝓝 t) := by
  rcases hx.eq_or_lt with h | h
  · subst h
    rcases hy.eq_or_lt with h' | h'
    · subst h'
      exact ⟨0, fun n G a b _ _ => universal_limit_origin d hd n G a b⟩
    · exact universal_limit_axis d hd y h'
  · obtain ⟨t, ht⟩ := universal_limit_of_pos d hd x y h hy
    exact ⟨t, fun n G a b c _ => ht n G a b c⟩

end RandomClusterRegular
