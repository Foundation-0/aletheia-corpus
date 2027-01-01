import Ising.PaperII.Arithmetic.CyclotomicNorms.Int
import Ising.PaperII.Arithmetic.CyclotomicNorms.Graph

set_option autoImplicit false

/-!
# Paper II, stage P2J: definitions for Appendix A (the finite-shell formula)

Source: `appendices/A-finite-lattice.tex` of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

## Supports on a general graph (Appendix A.1)

* `p2J_U ω m A = Σ_{D ⊆ A} (-1)^{|A| - |D|} H_m[Q_D]`, the paper's `U_m(A)` (display after
  `lem:support`), for the single-fugacity polynomials `Q_D = exAH_gen ω D = Σ_{S ⊆ D} ω(S) t^{|S|}`
  of an arbitrary set weight `ω`;
* `p2J_wt G S = y^{3|S| - e_G(S)}`, the weight of the paper on a simple graph `G`, so that
  `exAH_gen (p2J_wt G) D` is `Q_D(t, y)`, the polynomial `p2B_QD G D` at `t_v = t`; and
  `p2J_gwt c G S = y^{c|S| - e_G(S)}` for the analogue with another lattice degree `2c`;
* `p2J_conn G A`: the graph induced by `G` on the finite vertex set `A` is connected;
* `p2J_QDser G D`, `p2J_logQ G D`, `p2J_L G A`: `Q_D(𝐭, y)` as a power series in the vertex
  fugacities with coefficients in `ℚ[y]`, its formal logarithm, and the Möbius transform `L_A`
  of (eq:mobius); `p2J_spec Λ f`, the specialization `t_v = t`.

## The lattice `ℤ^d` (the paper has `d = 3`; Appendix H uses `d = 4`)

* `p2J_lat d`, the nearest-neighbour graph of `ℤ^d = Fin d → ℤ`;
* `p2J_lo A i`, `p2J_hi A i`, `p2J_side A i = r_i(A)`: the bounding box of a finite set;
* `p2J_box a = ∏_i {0, …, a_i - 1}`, empty as soon as one side is nonpositive, and
  `p2J_HZ ω m a = H_m[Q_a]` for this box;
* `p2J_classes d m`: the translation classes of connected sets with at most `m` points, each
  given by its representative with minimum coordinate zero on every axis.

## The torus

* `p2J_torus L`, the nearest-neighbour graph of `(ℤ/L)³`; `p2J_place L x A`, the placement of
  `A ⊆ ℤ³` on the torus at `x`.

## Finite differences and weights (Appendix A.2)

* `p2J_bdiff`, the backward difference `Δ_a`; `p2J_dcoef = (1, -2, 1)`; `p2J_D`, the operator
  `∏_i Δ_i²` in `d` side lengths, written as the expanded sum; `p2J_D3`, the paper's
  `Δ_a² Δ_b² Δ_c²` as an iterated difference;
* `p2J_posBox d K`, the positive integer vectors of sum at most `K`; `p2J_tail d s`,
  `p2J_shellWt d K a = (-1)^r binom(2d - 1, r)`, `r = K - Σ a_i`;
* `p2J_Qbox a b c = Q_{abc}`, `p2J_nu`, `p2J_omega`, `p2J_shellBoxes N`: the objects of
  Theorem `thm:shell` (eq:weights).

## The universal recursion (cor:Hrec)

* `p2J_Qgen m`, the polynomial `1 + Σ_{j=1}^{m} q_j t^j` with indeterminate coefficients, and
  `p2J_Huniv m = H_m` of it, an integer polynomial in `q_1, …, q_m`.
-/

open Polynomial

namespace Ising3D

noncomputable section

/-! ### Supports on a general graph -/

/-- `U_m(A) = Σ_{D ⊆ A} (-1)^{|A| - |D|} H_m[Q_D]` (second expression of the display after
`lem:support`), for the polynomials `Q_D = Σ_{S ⊆ D} ω(S) t^{|S|}` of a set weight `ω`; here
`|A \ D| = |A| - |D|` since `D ⊆ A`. -/
def p2J_U {W : Type*} [DecidableEq W] {R : Type*} [CommRing R] (ω : Finset W → R) (m : ℕ)
    (A : Finset W) : R :=
  ∑ D ∈ A.powerset, (-1 : ℤ) ^ (A \ D).card • p2B_H (exAH_gen ω D) m

/-- The weight `y^{c|S| - e_G(S)}` of the set `S` of minus spins on a simple graph `G`. The
constant `c` is half the lattice degree: `c = 3` in Appendix A, `c = 4` in Appendix H. -/
def p2J_gwt {W : Type*} [DecidableEq W] (c : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj]
    (S : Finset W) : ℤ[X] :=
  (X : ℤ[X]) ^ (c * S.card - p2B_edgesIn G S)

/-- The weight `y^{3|S| - e_G(S)}` of the set `S` of minus spins on a simple graph `G`
(Appendix A.1); `exAH_gen (p2J_wt G) D` is the paper's `Q_D(t, y)`. -/
abbrev p2J_wt {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (S : Finset W) : ℤ[X] :=
  p2J_gwt 3 G S

/-- The finite vertex set `A` is connected in `G`: the graph induced on `A` is connected (in
particular `A` is not empty). -/
def p2J_conn {W : Type*} (G : SimpleGraph W) (A : Finset W) : Prop :=
  (G.induce (A : Set W)).Connected

/-- `Q_D(𝐭, y)` as a power series in the vertex fugacities with coefficients in `ℚ[y]`. -/
def p2J_QDser {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (D : Finset W) : MvPowerSeries W ℚ[X] :=
  ((MvPolynomial.map (mapRingHom (Int.castRingHom ℚ)) (p2B_QD G D) : MvPolynomial W ℚ[X]) :
    MvPowerSeries W ℚ[X])

/-- The formal logarithm `log Q_D(𝐭, y)`, a power series in the vertex fugacities with
coefficients in `ℚ[y]`. -/
def p2J_logQ {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (D : Finset W) : MvPowerSeries W ℚ[X] :=
  (PowerSeries.log ℚ[X]).subst (p2J_QDser G D - 1)

/-- **(eq:mobius).** `L_A(𝐭, y) = Σ_{D ⊆ A} (-1)^{|A| - |D|} log Q_D(𝐭, y)`. -/
def p2J_L {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (A : Finset W) : MvPowerSeries W ℚ[X] :=
  ∑ D ∈ A.powerset, (-1 : ℤ) ^ (A \ D).card • p2J_logQ G D

/-- The specialization `t_v = t` for all `v ∈ Λ` (and `t_v = 0` for `v ∉ Λ`) of a power series in
the vertex fugacities. For `A ⊆ Λ` the series `L_A` only involves the variables `t_v`, `v ∈ A`,
so that `p2J_spec Λ (p2J_L G A)` is the paper's `L_A(t, y)`. -/
def p2J_spec {W : Type*} [DecidableEq W] (Λ : Finset W) (f : MvPowerSeries W ℚ[X]) :
    PowerSeries ℚ[X] :=
  MvPowerSeries.subst (fun v ↦ if v ∈ Λ then (PowerSeries.X : PowerSeries ℚ[X]) else 0) f

/-! ### The lattice `ℤ^d` -/

/-- The nearest-neighbour graph of `ℤ^d`: `x` and `y` differ by a unit vector. -/
def p2J_lat (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj x y := ∃ i, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1
  symm := ⟨fun _ _ ⟨i, h⟩ ↦ ⟨i, h.symm⟩⟩
  loopless := ⟨fun x ⟨i, h⟩ ↦ by
    have h1 : x i = x i + 1 := by
      rcases h with h | h <;> simpa using congrFun h i
    omega⟩

/-- Adjacency in `ℤ^d` is decidable. -/
instance p2J_lat_decidableRel (d : ℕ) : DecidableRel (p2J_lat d).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (∃ i, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1))

/-- The largest `i`-th coordinate of a point of `A` (`0` for the empty set). -/
def p2J_hi {d : ℕ} (A : Finset (Fin d → ℤ)) (i : Fin d) : ℤ :=
  ((A.image fun v ↦ v i).max).unbotD 0

/-- The smallest `i`-th coordinate of a point of `A` (`0` for the empty set). -/
def p2J_lo {d : ℕ} (A : Finset (Fin d → ℤ)) (i : Fin d) : ℤ :=
  ((A.image fun v ↦ v i).min).untopD 0

/-- `r_i(A) = 1 + max_{v ∈ A} v_i - min_{v ∈ A} v_i`, the side length along axis `i` of the
smallest axis-aligned box containing `A`, measured by the number of vertices. -/
def p2J_side {d : ℕ} (A : Finset (Fin d → ℤ)) (i : Fin d) : ℤ :=
  1 + p2J_hi A i - p2J_lo A i

/-- The box `∏_i {0, …, a_i - 1}` of `ℤ^d`; it is empty when a side is nonpositive. -/
def p2J_box {d : ℕ} (a : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (a i)

/-- `H_m[Q_a]` for the box with integer sides `a`: zero when a side is nonpositive, since then
the box is empty and `Q_∅ = 1` ("set `H_{abc,m} = 0` whenever any side is nonpositive"). -/
def p2J_HZ {d : ℕ} {R : Type*} [CommRing R] (ω : Finset (Fin d → ℤ) → R) (m : ℕ)
    (a : Fin d → ℤ) : R :=
  p2B_H (exAH_gen ω (p2J_box a)) m

open Classical in
/-- The translation classes `[A]` of connected sets of `ℤ^d` with `1 ≤ |A| ≤ m`, each
represented by its translate with minimum coordinate zero on every axis; the representative lies
in `{0, …, m - 1}^d`. -/
def p2J_classes (d m : ℕ) : Finset (Finset (Fin d → ℤ)) :=
  ((Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) m).powerset).filter fun A ↦
    1 ≤ A.card ∧ A.card ≤ m ∧ (∀ i, ∃ v ∈ A, v i = 0) ∧ p2J_conn (p2J_lat d) A

/-! ### The torus -/

/-- The nearest-neighbour graph of the torus `(ℤ/L)³`: two distinct sites that differ by a unit
vector. -/
def p2J_torus (L : ℕ) : SimpleGraph (InfraSite L) :=
  SimpleGraph.fromRel (exAH_cAdj (infraUnit L))

/-- The placement of `A ⊆ ℤ³` on the torus at `x`: the image of `A` under `v ↦ (v mod L) + x`. -/
def p2J_place (L : ℕ) (x : InfraSite L) (A : Finset Site) : Finset (InfraSite L) :=
  A.image fun v ↦ infraEmbed L v + x

/-! ### Finite differences and weights -/

/-- The backward difference `Δ_a H(a) = H(a) - H(a - 1)`. -/
def p2J_bdiff {M : Type*} [AddCommGroup M] (f : ℤ → M) (a : ℤ) : M := f a - f (a - 1)

/-- The coefficients `(d_0, d_1, d_2) = (1, -2, 1)` of the second backward difference. -/
def p2J_dcoef : Fin 3 → ℤ := ![1, -2, 1]

/-- The operator `D = ∏_i Δ_i²` on functions of `d` side lengths, in expanded form:
`(D F)(a) = Σ_{ε ∈ {0,1,2}^d} (∏_i d_{ε_i}) F(a - ε)`. -/
def p2J_D {d : ℕ} {M : Type*} [AddCommGroup M] (F : (Fin d → ℤ) → M) (a : Fin d → ℤ) : M :=
  ∑ ε : Fin d → Fin 3, (∏ i, p2J_dcoef (ε i)) • F fun i ↦ a i - ((ε i : ℕ) : ℤ)

/-- The paper's `D = Δ_a² Δ_b² Δ_c²` as an iterated backward difference of a function of three
side lengths. -/
def p2J_D3 {M : Type*} [AddCommGroup M] (H : ℤ → ℤ → ℤ → M) (a b c : ℤ) : M :=
  p2J_bdiff (p2J_bdiff fun a' ↦ p2J_bdiff (p2J_bdiff fun b' ↦
    p2J_bdiff (p2J_bdiff fun c' ↦ H a' b' c') c) b) a

/-- The integer vectors with positive entries and sum at most `K`. -/
def p2J_posBox (d : ℕ) (K : ℤ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (1 : ℤ) K).filter fun a ↦ ∑ i, a i ≤ K

/-- The cumulative sum `Σ_{ε ∈ {0,1,2}^d, |ε| ≤ s} ∏_i d_{ε_i}` of (eq:weightderive). -/
def p2J_tail (d s : ℕ) : ℤ :=
  ∑ ε : Fin d → Fin 3, if ∑ i, ((ε i : ℕ)) ≤ s then ∏ i, p2J_dcoef (ε i) else 0

/-- The weight `(-1)^r binom(2d - 1, r)`, `r = K - Σ_i a_i`, of the box with sides `a` at the
cutoff `K` (for `d = 3` and `K = N + 2` this is `(-1)^r binom(5, r)` of (eq:weights)). -/
def p2J_shellWt (d : ℕ) (K : ℤ) (a : Fin d → ℤ) : ℤ :=
  (-1) ^ (K - ∑ i, a i).toNat * ((Nat.choose (2 * d - 1) (K - ∑ i, a i).toNat : ℕ) : ℤ)

/-- `Q_{abc}(t, y)`: the polynomial of the box `{0..a-1} × {0..b-1} × {0..c-1}` with plus
boundary conditions, normalised by the all-plus configuration (the library's `exAH_QV`; that it is
this normalised partition function is `p2Y_plus_boundary_partition`). -/
def p2J_Qbox (a b c : ℕ) : (ℤ[X])[X] := exAH_QV (box ![a, b, c])

/-- `ν_{abc}`: the number of distinct permutations of `(a, b, c)`. -/
def p2J_nu (a b c : ℕ) : ℕ :=
  ({(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} :
    Finset (ℕ × ℕ × ℕ)).card

/-- **(eq:weights).** `ω_{abc} = ν_{abc} (-1)^r binom(5, r)` with `r = N + 2 - a - b - c`. -/
def p2J_omega (N a b c : ℕ) : ℤ :=
  (p2J_nu a b c : ℤ) *
    ((-1) ^ (N + 2 - (a + b + c)) * ((Nat.choose 5 (N + 2 - (a + b + c)) : ℕ) : ℤ))

/-- The boxes of (eq:weights) at the cutoff `N`: the triples `1 ≤ a ≤ b ≤ c` with
`0 ≤ r ≤ 5`, `r = N + 2 - a - b - c`. -/
def p2J_shellBoxes (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 (N + 2) ×ˢ Finset.Icc 1 (N + 2) ×ˢ Finset.Icc 1 (N + 2)).filter fun p ↦
    p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ N + 2 ∧
      N + 2 ≤ p.1 + p.2.1 + p.2.2 + 5

/-! ### The universal recursion -/

/-- The polynomial `1 + Σ_{j=1}^{m} q_j t^j` whose coefficients are indeterminates `q_j`. -/
def p2J_Qgen (m : ℕ) : (MvPolynomial ℕ ℤ)[X] :=
  1 + ∑ j ∈ Finset.Icc 1 m, monomial j (MvPolynomial.X j)

/-- The universal polynomial `H_m ∈ ℤ[q_1, …, q_m]`: `H_m` of the polynomial with indeterminate
coefficients. -/
def p2J_Huniv (m : ℕ) : MvPolynomial ℕ ℤ := p2B_H (p2J_Qgen m) m

end

end Ising3D
