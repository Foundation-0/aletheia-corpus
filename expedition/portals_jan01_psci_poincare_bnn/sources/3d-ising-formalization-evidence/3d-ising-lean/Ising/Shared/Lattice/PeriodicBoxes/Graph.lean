import Ising.Shared.Foundations.CollectedResults
import Ising.Shared.Lattice.PeriodicBoxes.GraphZero
import Ising.Shared.Lattice.PeriodicBoxes.GraphTorus

/-!
# Periodic boxes and graphs of bounded degree

Two lemmas of Section `sec:graph` of `manuscript/ising_obstructions_combined.tex`.

* **Lemma `lem:int`, periodic boxes** (`combR_torus_coeff_eq`). For the periodic box
  `(ℤ/n₀) × (ℤ/n₁) × (ℤ/n₂)` with sides `n_i ≥ 3` exceeding `2k`, the coefficient of `z^k` in
  the even-subgraph polynomial equals that of `G^{n₀ n₁ n₂}`, `G(z) = E(z²) = e^{F(z)}`.
  The proof (`CombRGraphTorusBox`, `CombRGraphTorusCount`, `CombRGraphTorus`) is the cubic-torus
  argument of `TorusHtMain` run with the sides `n_i`: by Möbius inversion `log D_X` is the sum
  of the cluster weights of the edge sets of `X`; a cluster with nonzero coefficient at `z^j` is
  connected with at most `j < n_i` edges, and the signed number of embedded boxes with sides
  `n_i - ε_i` containing it is `1`, so `[z^j] log D_X` is `n₀ n₁ n₂` times the eight-box mixed
  difference, which is `[z^j] p(z²)`. Only `k < n_i` is used.
* **Lemma `lem:analytic`, finite graphs** (`combR_graph_deletion_ratio`,
  `combR_graph_log_bound`). For a finite loopless graph of maximal degree at most `Δ ≥ 1` and
  `|z| ≤ (8Δ²)⁻¹`, deleting the edges at a vertex changes the even-subgraph polynomial by a
  nonvanishing ratio within `1/3` (in fact `1/7`) of `1`, whose principal logarithm has modulus at
  most `log (3/2)`; the telescoped sum of these logarithms is a continuous logarithm of the
  polynomial on the closed disc, vanishing at `0` and bounded by `|V| log (3/2)`. The proof
  (`CombRGraphZero`) is the edge-deletion induction of `ZeroFreeDisc` for abstract graphs: with
  `(1 - |z|) q = 1` one has `W^∅ ≠ 0` and `|W^{xy}| ≤ (q^{deg x} - 1) |W^∅|` for the source
  sums, and adding back the `d ≤ Δ` edges at a vertex one at a time multiplies `D` by factors
  `1 + w` with `|w| ≤ |z|`, so the ratio is within `(1 + |z|)^Δ - 1 ≤ 1/7` of `1`.
-/

open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

/-- The nearest-neighbour edges of the periodic box `(ℤ/n₀) × (ℤ/n₁) × (ℤ/n₂)`. -/
def combR_torusEdges (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] :
    Finset (Sym2 ((i : Fin 3) → ZMod (n i))) :=
  Finset.univ.image fun p : ((i : Fin 3) → ZMod (n i)) × Fin 3 ↦ s(p.1, p.1 + Pi.single p.2 1)

/-- **Lemma `lem:int`, periodic boxes** (l.315, l.358-361): for a periodic box with arbitrary
side lengths `n_i ≥ 3` exceeding `2k`, the coefficient of `z^k` in its even-subgraph polynomial
equals that of `G^{|V|}`, `G(z) = E(z²) = e^{F(z)}`; equivalently
`[z^k] |V|^{-1} log D_X = [z^k] F`, so all periodic boxes give the same coefficientwise limit. -/
theorem combR_torus_coeff_eq (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (hn : ∀ i, 3 ≤ n i)
    (E : PowerSeries ℤ) (hE1 : PowerSeries.constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = PowerSeries.map (Int.castRingHom ℚ) E)
    (k : ℕ) (hk : ∀ i, 2 * k < n i) :
    (evenDetEnum ℤ (combR_torusEdges n)).coeff k =
      PowerSeries.coeff k ((E.subst (PowerSeries.X ^ 2 : PowerSeries ℤ)) ^ (n 0 * n 1 * n 2)) := by
  have hedges : combR_torusEdges n = Finset.univ.image (combR_gtor_bond n) := rfl
  rw [hedges]
  exact combR_gtor_coeff_eq hn E hE1 hE k fun d ↦ by have := hk d; omega

section GraphBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma `lem:analytic`, internal bounds** (l.380-391): for a finite simple graph of maximal
degree at most `Δ ≥ 1` and `|z| ≤ (8Δ²)⁻¹`, deleting a vertex `v` changes the even-subgraph
polynomial by a ratio within `1/3` of `1` (the deleted graph keeps `v` as an isolated vertex,
which does not change the polynomial), and the principal logarithm of the ratio is at most
`log(3/2)` in modulus. -/
theorem combR_graph_deletion_ratio (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ Δ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (8 * (Δ : ℝ) ^ 2)) (v : V) :
    (evenDetEnum ℂ (E.filter fun e ↦ v ∉ e)).eval z ≠ 0 ∧
      ‖(evenDetEnum ℂ E).eval z / (evenDetEnum ℂ (E.filter fun e ↦ v ∉ e)).eval z - 1‖ ≤
        1 / 3 ∧
      ‖Complex.log ((evenDetEnum ℂ E).eval z /
          (evenDetEnum ℂ (E.filter fun e ↦ v ∉ e)).eval z)‖ ≤ Real.log (3 / 2) := by
  obtain ⟨hne, hr⟩ := combR_gsrc_ratio hE hΔ hdeg hz v
  refine ⟨hne, hr.trans (by norm_num), ?_⟩
  have h := combR_gsrc_norm_log_le _ hr
  rwa [add_sub_cancel] at h

/-- **Lemma `lem:analytic`, the zero-free bound** (l.365-366, l.392): for a finite simple graph
of maximal degree at most `Δ ≥ 1` the even-subgraph polynomial has no zero on
`|z| ≤ (8Δ²)⁻¹`, and its logarithm normalised at `0` (the continuous branch with `ℓ(0) = 0`)
satisfies `|ℓ(z)| ≤ |V| log(3/2)`: the normalised logarithms are bounded uniformly in the
graph. -/
theorem combR_graph_log_bound (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ Δ) :
    ∃ ℓ : ℂ → ℂ, ℓ 0 = 0 ∧ ContinuousOn ℓ (Metric.closedBall 0 (1 / (8 * (Δ : ℝ) ^ 2))) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / (8 * (Δ : ℝ) ^ 2)),
        Complex.exp (ℓ z) = (evenDetEnum ℂ E).eval z ∧
          ‖ℓ z‖ ≤ Fintype.card V * Real.log (3 / 2) := by
  obtain ⟨h0, hcont, hball⟩ :=
    combR_gsrc_logChain_spec hΔ (Finset.univ.toList : List V) E hE hdeg
  refine ⟨combR_gsrc_logChain Finset.univ.toList E, h0, hcont, fun z hz ↦ ?_⟩
  obtain ⟨hexp, hnorm⟩ := hball z hz
  have hf : E.filter (fun e ↦ ∀ w ∈ (Finset.univ.toList : List V), w ∉ e) = ∅ := by
    refine Finset.filter_false_of_mem fun e _ h ↦ ?_
    induction e using Sym2.ind with
    | h x y => exact h x (Finset.mem_toList.2 (Finset.mem_univ x)) (Sym2.mem_mk_left x y)
  rw [hf, ← combR_gsrc_sum_empty_eq, combR_gsrc_sum_empty_empty, mul_one] at hexp
  rw [Finset.length_toList, Finset.card_univ] at hnorm
  exact ⟨hexp, hnorm⟩

end GraphBound

end

end Ising3D
