import Ising.Shared.Arithmetic.MeromorphicFunctions.Germ

/-!
# Proposition 9.3 by plane complex analysis: definitions

The objects of the proof of Proposition 9.3 of the article (arithmetic algebraisation,
`artMer_algebraizationStatement` in `ArtMerCond.lean`) along "Route P": local holomorphic roots
of a monic polynomial over `Mer(ℂ)`, chains of root discs, a mean-value Harnack inequality for
`log ‖g‖` and Jensen's formula on plane discs, then the transcendence argument (Siegel's lemma,
Cauchy bounds, integrality). No Riemann surface and no Green function of a surface is used.

* `artAlgCoeffPoly A z = Σ_{j<k} A_j(z) Yʲ` and `artAlgPoly a z = Yⁿ + Σ_{j<n} a_j(z) Yʲ` for
  coefficient functions `a_j : ℂ → ℂ`; `artAlgPoly` is monic of degree `n`.
* `artAlgBad a`: the points where some `a_j` is not analytic or `P_z` has a repeated root.
* `artAlgMinRel F n a`: a monic minimal relation of `F` over the ring of meromorphic germs at
  `0` (no `minpoly`, since the ambient ring of germs is not a domain).
* `artAlgGermPoly a ha`: the same polynomial with coefficients in `artMerMer`.
* `artAlgSheet a c r y`: a root disc, `y` holomorphic near `closedBall c r` with `P_z(y(z)) = 0`
  there and no bad point in the closed disc.
* `artAlgMove a s s'`: an elementary move between root discs (centres within a quarter of the
  smaller radius, functions equal on the overlap); `artAlgReach a s₀ z`: the roots of `P_z`
  reached from `s₀` by finitely many moves, through a root disc CENTRED at `z`.
* `artAlgEval m β z y = Σ_{j ≤ m} β_j(z) yʲ` and its norm `artAlgNorm` over all roots of `P_z`.
* `artAlgSchwarzBound a F`: the conclusion of the plane form of Lemma 9.2 (Lemma 9.2′),
  `log ‖α‖ ≤ log M - τ (c log R - C)`.

The few facts proved here are bookkeeping (`artAlgPoly` is monic of degree `n`, the bad set is
closed when it has no accumulation point, moves are symmetric).
-/

noncomputable section

open Filter Topology
open scoped Polynomial

namespace Ising3D

/-! ## Polynomials with function coefficients -/

/-- The polynomial `Σ_{j<k} A_j(z) Yʲ` in `Y` with coefficients `A_j(z)`. -/
def artAlgCoeffPoly {k : ℕ} (A : Fin k → ℂ → ℂ) (z : ℂ) : ℂ[X] :=
  ∑ j : Fin k, Polynomial.C (A j z) * Polynomial.X ^ (j : ℕ)

/-- The monic polynomial `P_z(Y) = Yⁿ + Σ_{j<n} a_j(z) Yʲ`. -/
def artAlgPoly {n : ℕ} (a : Fin n → ℂ → ℂ) (z : ℂ) : ℂ[X] :=
  Polynomial.X ^ n + artAlgCoeffPoly a z

/-- `P_z` is monic. -/
theorem artAlgPoly_monic {n : ℕ} (a : Fin n → ℂ → ℂ) (z : ℂ) : (artAlgPoly a z).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt fun j ↦ a j z)

/-- `P_z` has degree `n`. -/
theorem artAlgPoly_natDegree {n : ℕ} (a : Fin n → ℂ → ℂ) (z : ℂ) :
    (artAlgPoly a z).natDegree = n := by
  rw [artAlgPoly, Polynomial.natDegree_add_eq_left_of_degree_lt, Polynomial.natDegree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact Polynomial.degree_sum_fin_lt fun j ↦ a j z

/-- `P_z` has exactly `n` roots counted with multiplicity. -/
theorem artAlgPoly_card_roots {n : ℕ} (a : Fin n → ℂ → ℂ) (z : ℂ) :
    Multiset.card (artAlgPoly a z).roots = n := by
  rw [IsAlgClosed.card_roots_eq_natDegree, artAlgPoly_natDegree]

/-- The value `P_z(w) = wⁿ + Σ_j a_j(z) wʲ`. -/
theorem artAlgPoly_eval {n : ℕ} (a : Fin n → ℂ → ℂ) (z w : ℂ) :
    (artAlgPoly a z).eval w = w ^ n + ∑ j : Fin n, a j z * w ^ (j : ℕ) := by
  simp [artAlgPoly, artAlgCoeffPoly, Polynomial.eval_finsetSum]

/-- The bad set of `P`: the points `z` where some coefficient `a_j` is not analytic or `P_z` has
a repeated root. -/
def artAlgBad {n : ℕ} (a : Fin n → ℂ → ℂ) : Set ℂ :=
  {z | ¬ ((∀ j, AnalyticAt ℂ (a j) z) ∧ (artAlgPoly a z).roots.Nodup)}

/-- A set without accumulation points in `ℂ` is closed. -/
theorem artAlg_isClosed_of_discrete {S : Set ℂ} (hS : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ S) :
    IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_eventually]
  intro z hz
  filter_upwards [eventually_nhdsWithin_iff.mp (hS z)] with w hw
  by_cases hwz : w = z
  · rw [hwz]
    exact hz
  · exact hw hwz

/-! ## The monic minimal relation -/

/-- `n, a` is a monic minimal relation of `F` over the meromorphic germs at `0`: the `a_j` are
meromorphic on `ℂ`, `P_z(F(z)) = 0` on a punctured neighbourhood of `0`, and no monic polynomial
of smaller degree with coefficients meromorphic on `ℂ` vanishes at `F` there. -/
def artAlgMinRel (F : ℂ → ℂ) (n : ℕ) (a : Fin n → ℂ → ℂ) : Prop :=
  (∀ j, MeromorphicOn (a j) Set.univ) ∧
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), (artAlgPoly a z).IsRoot (F z)) ∧
    ∀ m < n, ∀ b : Fin m → ℂ → ℂ, (∀ j, MeromorphicOn (b j) Set.univ) →
      ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), (artAlgPoly b z).IsRoot (F z)

/-- The polynomial `Yⁿ + Σ_j [a_j] Yʲ` over the ring `artMerMer` of meromorphic germs at `0`. -/
def artAlgGermPoly {n : ℕ} (a : Fin n → ℂ → ℂ) (ha : ∀ j, MeromorphicOn (a j) Set.univ) :
    artMerMer[X] :=
  Polynomial.X ^ n + ∑ j : Fin n,
    Polynomial.C (⟨(a j : Germ (𝓝[≠] (0 : ℂ)) ℂ), artMer_coe_mem_mer (ha j)⟩ : artMerMer) *
      Polynomial.X ^ (j : ℕ)

/-! ## Root discs, moves and reachability -/

/-- `(c, r, y)` is a root disc (sheet) of `P`: `r > 0`, the closed disc `closedBall c r`
contains no bad point, `y` is analytic at every point of it, and `y(z)` is a root of `P_z`
there. -/
def artAlgSheet {n : ℕ} (a : Fin n → ℂ → ℂ) (c : ℂ) (r : ℝ) (y : ℂ → ℂ) : Prop :=
  0 < r ∧ (∀ z ∈ Metric.closedBall c r, z ∉ artAlgBad a) ∧
    AnalyticOnNhd ℂ y (Metric.closedBall c r) ∧
    ∀ z ∈ Metric.closedBall c r, (artAlgPoly a z).IsRoot (y z)

/-- An elementary move between the root discs `s = (c, r, y)` and `s' = (c', r', y')`: both are
root discs, `‖c - c'‖ ≤ min r r' / 4`, and `y = y'` on `ball c r ∩ ball c' r'`. The relation is
symmetric (`artAlgMove_symm`). -/
def artAlgMove {n : ℕ} (a : Fin n → ℂ → ℂ) (s s' : ℂ × ℝ × (ℂ → ℂ)) : Prop :=
  artAlgSheet a s.1 s.2.1 s.2.2 ∧ artAlgSheet a s'.1 s'.2.1 s'.2.2 ∧
    ‖s.1 - s'.1‖ ≤ min s.2.1 s'.2.1 / 4 ∧
    Set.EqOn s.2.2 s'.2.2 (Metric.ball s.1 s.2.1 ∩ Metric.ball s'.1 s'.2.1)

/-- Moves are symmetric. -/
theorem artAlgMove_symm {n : ℕ} (a : Fin n → ℂ → ℂ) {s s' : ℂ × ℝ × (ℂ → ℂ)}
    (h : artAlgMove a s s') : artAlgMove a s' s := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨h₂, h₁, ?_, ?_⟩
  · rw [norm_sub_rev, min_comm]
    exact h₃
  · rw [Set.inter_comm]
    exact h₄.symm

/-- The roots of `P_z` reachable from the root disc `s₀`: the values `y(z)` of root discs
`(z, r, y)` CENTRED at `z` that are reached from `s₀` by finitely many moves. -/
def artAlgReach {n : ℕ} (a : Fin n → ℂ → ℂ) (s₀ : ℂ × ℝ × (ℂ → ℂ)) (z : ℂ) : Set ℂ :=
  {w | ∃ (r : ℝ) (y : ℂ → ℂ), artAlgSheet a z r y ∧ y z = w ∧
    Relation.ReflTransGen (artAlgMove a) s₀ (z, r, y)}

/-! ## Auxiliary functions and the plane form of Lemma 9.2 -/

/-- `H(z, y) = Σ_{j ≤ m} β_j(z) yʲ`, a polynomial in `y` with coefficients `β_j(z)`. -/
def artAlgEval (m : ℕ) (β : ℕ → ℂ → ℂ) (z y : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1), β j z * y ^ j

/-- The norm `N_H(z) = Π_y H(z, y)` of `H = artAlgEval m β`, over the roots `y` of `P_z`
counted with multiplicity. -/
def artAlgNorm {n : ℕ} (a : Fin n → ℂ → ℂ) (m : ℕ) (β : ℕ → ℂ → ℂ) (z : ℂ) : ℂ :=
  ((artAlgPoly a z).roots.map (artAlgEval m β z)).prod

/-- The conclusion of the plane form of Lemma 9.2 (Lemma 9.2′) for the root `F` of `P`: there
are `c > 0`, `C` and `R₀` such that for every `R ≥ R₀`, every `H(z, Y) = Σ_{j ≤ m} β_j(z) Yʲ`
with entire `β_j` and every `M > 0` with `‖H(z, y)‖ ≤ M` for all good `z` with `‖z‖ ≤ R + 1`
and all roots `y` of `P_z`: if `H(z, F(z)) = z^τ g(z)` near `0` with `g` analytic at `0` and
`α = g(0) ≠ 0`, then `log ‖α‖ ≤ log M - τ (c log R - C)`. -/
def artAlgSchwarzBound {n : ℕ} (a : Fin n → ℂ → ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
    ∀ (m : ℕ) (β : ℕ → ℂ → ℂ), (∀ j, Differentiable ℂ (β j)) →
    ∀ M : ℝ, 0 < M →
    (∀ z ∈ Metric.closedBall (0 : ℂ) (R + 1), z ∉ artAlgBad a →
      ∀ y, (artAlgPoly a z).IsRoot y → ‖artAlgEval m β z y‖ ≤ M) →
    ∀ (τ : ℕ) (g : ℂ → ℂ), AnalyticAt ℂ g 0 → g 0 ≠ 0 →
      (∀ᶠ z in 𝓝 (0 : ℂ), artAlgEval m β z (F z) = z ^ τ * g z) →
      Real.log ‖g 0‖ ≤ Real.log M - (τ : ℝ) * (c * Real.log R - C)

end Ising3D
