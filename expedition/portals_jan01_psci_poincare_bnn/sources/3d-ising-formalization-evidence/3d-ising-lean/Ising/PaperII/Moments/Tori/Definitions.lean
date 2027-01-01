import Ising.PaperII.Moments.Heights.Definitions
import Ising.Shared.Criticality.InfraredBounds.Torus
import Ising.Shared.Pressure.LeeYang.LeeYangMeasure
import Ising.PaperII.Moments.Tori.Swap

/-!
# Stage ExAH: the tori in a field in the low-temperature variables (definitions)

Definitions of section 3.3 ("From magnetic zeros to the moment polynomials", tex 526-561), of
the paragraph on the finite-volume identity (tex 801-805) and of the appendix on the fold
product (tex 3910-3916) of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`.

Variables: `y = e^{-4K}` is the inner polynomial variable, `t = e^{-2h}` the outer one; a
polynomial in `(y, t)` is an element of `(ℤ[X])[X]`, a polynomial in `t` with coefficients in
`ℤ[y]`.

## The torus

The torus `T_L` is `InfraSite L = Fin 3 → ZMod L`. Its bonds are the `3 L³` pairs `(x, i)`,
standing for `{x, x + e_i}`; for `L ≥ 3` these are the `3 L³` distinct edges `infraEdges L` of
the library (`exAH_Z_eq_edges`), for `L = 1, 2` the convention keeps the multiplicities, so that
every site has six bonds for every `L ≥ 1`.

* `exAH_torusBonds L S`: the bonds with both ends in `S`; `e(S)` is its cardinality.
* `exAH_Q L = Σ_{S ⊆ T_L} t^{|S|} y^{3|S| - e(S)}`, the paper's `Q_L^mag` (ons:field-partition).
* `exAH_Z L K h = Σ_σ exp(K Σ_{bonds} σ_x σ_y + h Σ_x σ_x)`, the partition function of the torus
  in a field, the configuration being given by its set `S` of minus spins.
* `exAH_qL L m = -[t^m] t ∂_t Q_L / (N_L Q_L) ∈ ℚ[y]`, the second expression of (ons:power-sums),
  computed in `(ℤ[y])⟦t⟧` and divided by `N_L = L³` in `ℚ[y]`.
* `exAH_rhoL L = (ζ / N) ∂_ζ log Q_L ∈ (ℚ[y])⟦ζ⟧`, the down-spin density of tex 801-805.
* `exAH_QR L K`, the real polynomial `Q_L(e^{-4K}, t)`; `exAH_zeros L K`, its complex zeros
  `ζ_{L,j}`; `exAH_fold z = (1 + Re z)/2`, the fold map (`= cos²(θ/2)` at `z = e^{iθ}`,
  `exAH_fold_exp`); `exAH_nuL L K = N_L^{-1} Σ_j δ_{fold ζ_{L,j}}`, the folded empirical measure.
* `exAH_recW`, `exAH_recSum`: the expansion of a reciprocal polynomial in the basis
  `t^j (1 + t)^{N - 2j}`, obtained successively from its lowest-degree terms;
  `exAH_W L`, the paper's `W_L(y, s)` with `Q_L = (1 + t)^N W_L(y, t/(1 + t)²)`.

## The lattice

* `exAH_QV V`, `exAH_QVo V o`: the rooted polynomials (ons:root-polynomial) of a finite
  `V ⊆ ℤ³`, with the exponent `3|S| - e(S)`, `e(S) = |bonds S|` (full lattice degree).
* `exAH_ball o r`: the graph-distance ball `{x : Σ_i |x_i - o_i| ≤ r}` of `ℤ³`.

## The thermodynamic measure

* `exAH_mu K`, the Lee–Yang measure of the library (`exists_leeYang_measure`, unique by
  `leeYang_measure_form`), and `exAH_nu K`, its image under the fold map. These are the plan's
  `exAG_mu`, `exAG_nu` (convention E6), written with the same bodies, because stage ExAG was not
  available when this stage was written.
-/

open Polynomial MeasureTheory
open scoped ENNReal PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The torus -/

/-- The bonds of the torus `T_L` with both ends in `S`; the pair `(x, i)` stands for the bond
`{x, x + e_i}`. Its cardinality is the paper's `e(S)`. -/
def exAH_torusBonds (L : ℕ) (S : Finset (InfraSite L)) : Finset (InfraSite L × Fin 3) :=
  (S ×ˢ Finset.univ).filter fun b ↦ b.1 + infraUnit L b.2 ∈ S

/-- The magnetic-fugacity polynomial `Q_L^mag(y, t) = Σ_{S ⊆ T_L} t^{|S|} y^{3|S| - e(S)}` of
(ons:field-partition): a polynomial in `t` with coefficients in `ℤ[y]`. -/
def exAH_Q (L : ℕ) [NeZero L] : (ℤ[X])[X] :=
  ∑ S : Finset (InfraSite L),
    monomial S.card ((X : ℤ[X]) ^ (3 * S.card - (exAH_torusBonds L S).card))

/-- The partition function of the torus `T_L` in a field,
`Z_{T_L}(K, h) = Σ_σ exp(K Σ_{bonds} σ_x σ_y + h Σ_x σ_x)`; the configuration `σ` is given by its
set `S` of minus spins and the bonds are the `3 L³` pairs `(x, i)`. -/
def exAH_Z (L : ℕ) [NeZero L] (K h : ℝ) : ℝ :=
  ∑ S : Finset (InfraSite L),
    Real.exp (K * ∑ b : InfraSite L × Fin 3, spin S b.1 * spin S (b.1 + infraUnit L b.2) +
      h * ∑ x : InfraSite L, spin S x)

/-- The normalised inverse power sums in polynomial form,
`q_{L,m}(y) = -[t^m] t ∂_t Q_L / (N_L Q_L) ∈ ℚ[y]` (second expression of (ons:power-sums)): the
quotient is computed in `(ℤ[y])⟦t⟧` by inversion of a series with constant term one, and the
result is divided by `N_L = L³`. -/
def exAH_qL (L : ℕ) [NeZero L] (m : ℕ) : ℚ[X] :=
  -(((L : ℚ) ^ 3)⁻¹ • (PowerSeries.coeff m
    (((X * derivative (exAH_Q L) : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) *
      PowerSeries.invOfUnit ((exAH_Q L : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) 1)).map (Int.castRingHom ℚ))

/-- `Q_L^mag` as a power series in `ζ = t` with coefficients in `ℚ[y]`. -/
def exAH_Qser (L : ℕ) [NeZero L] : (ℚ[X])⟦X⟧ :=
  PowerSeries.map (mapRingHom (Int.castRingHom ℚ)) ((exAH_Q L : (ℤ[X])[X]) : (ℤ[X])⟦X⟧)

/-- The down-spin density `ρ_L(y, ζ) = (ζ / N) ∂_ζ log Q_L^mag(y, ζ)` of tex 801-805, a power
series in `ζ` with coefficients in `ℚ[y]`; `log` is the formal logarithm. -/
def exAH_rhoL (L : ℕ) [NeZero L] : (ℚ[X])⟦X⟧ :=
  ((L : ℚ) ^ 3)⁻¹ • (PowerSeries.X *
    d⁄dX ((PowerSeries.log ℚ[X]).subst (exAH_Qser L - 1) : (ℚ[X])⟦X⟧))

/-- The real polynomial `Q_L^mag(e^{-4K}, t)` in `t`. -/
def exAH_QR (L : ℕ) [NeZero L] (K : ℝ) : ℝ[X] :=
  (exAH_Q L).map (eval₂RingHom (Int.castRingHom ℝ) (exAE_y K))

/-- The complex zeros `ζ_{L,j}` of `Q_L^mag(e^{-4K}, ·)`, with multiplicity. -/
def exAH_zeros (L : ℕ) [NeZero L] (K : ℝ) : Multiset ℂ := (exAH_QR L K).aroots ℂ

/-- The fold map (ons:fold): `λ = (1 + Re z)/2`, which is `cos²(θ/2)` at `z = e^{iθ}`. -/
def exAH_fold (z : ℂ) : ℝ := (1 + z.re) / 2

/-- The fold map at a point of the unit circle: `(1 + Re e^{iθ})/2 = cos²(θ/2)`. -/
theorem exAH_fold_exp (θ : ℝ) :
    exAH_fold (Complex.exp (θ * Complex.I)) = Real.cos (θ / 2) ^ 2 := by
  rw [exAH_fold, Complex.exp_ofReal_mul_I_re, Real.cos_sq (θ / 2)]
  ring_nf

/-- The folded empirical measure of the torus zeros,
`ν_{L,K} = N_L^{-1} Σ_j δ_{cos²(θ_{L,j}/2)}` (tex 554), `ζ_{L,j} = e^{iθ_{L,j}}`. -/
def exAH_nuL (L : ℕ) [NeZero L] (K : ℝ) : Measure ℝ :=
  ((L : ℝ≥0∞) ^ 3)⁻¹ • ((exAH_zeros L K).map fun ζ ↦ Measure.dirac (exAH_fold ζ)).sum

/-! ### The reciprocal basis `t^j (1 + t)^{N - 2j}` -/

/-- The coefficients of a reciprocal polynomial `P` of degree at most `N` in the basis
`t^j (1 + t)^{N - 2j}`, `0 ≤ j ≤ N/2`, "obtained successively from its lowest-degree terms"
(tex 3912), as a polynomial in a new variable `s`: remove `P(0) (1 + t)^N` and divide by `t`. -/
def exAH_recW {R : Type*} [CommRing R] : ℕ → R[X] → R[X]
  | 0, P => C (P.coeff 0)
  | 1, P => C (P.coeff 0)
  | N + 2, P => C (P.coeff 0) + X * exAH_recW N (divX (P - C (P.coeff 0) * (1 + X) ^ (N + 2)))

/-- The polynomial `Σ_{j ≤ N/2} w_j t^j (1 + t)^{N - 2j} = (1 + t)^N W(t/(1 + t)²)` with
coefficients `w_j = [s^j] W`. -/
def exAH_recSum {R : Type*} [CommRing R] (N : ℕ) (W : R[X]) : R[X] :=
  ∑ j ∈ Finset.range (N / 2 + 1), C (W.coeff j) * X ^ j * (1 + X) ^ (N - 2 * j)

/-- The polynomial `W_L(y, s)` of the fold product (tex 3912): the coefficients of `Q_L^mag` in
the reciprocal basis, so that `Q_L^mag = (1 + t)^N W_L(y, t/(1 + t)²)`, `N = L³`
(`exAH_W_spec`). -/
def exAH_W (L : ℕ) [NeZero L] : (ℤ[X])[X] := exAH_recW (L ^ 3) (exAH_Q L)

/-! ### The lattice -/

/-- The polynomial `Q_V^mag(y, t) = Σ_{S ⊆ V} t^{|S|} y^{3|S| - e(S)}` of (ons:root-polynomial)
for a finite `V ⊆ ℤ³`; `e(S) = |bonds S|` counts the bonds of `ℤ³` with both ends in `S`, so the
exponent keeps the full lattice degree. -/
def exAH_QV (V : Finset Site) : (ℤ[X])[X] :=
  ∑ S ∈ V.powerset, monomial S.card ((X : ℤ[X]) ^ (3 * S.card - (bonds S).card))

/-- The rooted polynomial `Q_{V,o}^mag(y, t) = Σ_{o ∈ S ⊆ V} t^{|S|} y^{3|S| - e(S)}` of
(ons:root-polynomial). -/
def exAH_QVo (V : Finset Site) (o : Site) : (ℤ[X])[X] :=
  ∑ S ∈ V.powerset.filter (fun S ↦ o ∈ S),
    monomial S.card ((X : ℤ[X]) ^ (3 * S.card - (bonds S).card))

/-- The graph-distance ball of radius `r` about `o` in `ℤ³`: the sites `x` with
`Σ_i |x_i - o_i| ≤ r`. -/
def exAH_ball (o : Site) (r : ℕ) : Finset Site :=
  (Fintype.piFinset fun i ↦ Finset.Icc (o i - r) (o i + r)).filter
    fun x ↦ ∑ i, |x i - o i| ≤ (r : ℤ)

/-- Membership in the graph-distance ball. -/
theorem exAH_mem_ball {o x : Site} {r : ℕ} :
    x ∈ exAH_ball o r ↔ ∑ i, |x i - o i| ≤ (r : ℤ) := by
  rw [exAH_ball, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  have h1 : |x i - o i| ≤ ∑ j, |x j - o j| :=
    Finset.single_le_sum (f := fun j ↦ |x j - o j|) (fun j _ ↦ abs_nonneg _)
      (Finset.mem_univ i)
  have h2 := abs_le.1 (h1.trans h)
  rw [Finset.mem_Icc]
  constructor <;> omega

/-- The centre lies in every ball. -/
theorem exAH_self_mem_ball (o : Site) (r : ℕ) : o ∈ exAH_ball o r := by
  rw [exAH_mem_ball]
  simp

/-- Balls about the same centre are nested. -/
theorem exAH_ball_mono (o : Site) {r r' : ℕ} (h : r ≤ r') : exAH_ball o r ⊆ exAH_ball o r' := by
  intro x hx
  rw [exAH_mem_ball] at hx ⊢
  exact hx.trans (by exact_mod_cast h)

/-! ### The thermodynamic measure -/

/-- The Lee–Yang measure `μ_K` of the library on the unit circle (inversion invariant, cosine
moments `-n b_n(K)`; unique by `leeYang_measure_form`); the Dirac mass at `1` for `K < 0`. The
same body as the plan's `exAG_mu` (convention E6). -/
def exAH_mu (K : ℝ) : Measure Circle :=
  if hK : 0 ≤ K then Classical.choose (exists_leeYang_measure K hK) else Measure.dirac 1

/-- The thermodynamic measure `ν_K` on `[0, 1]`: the image of the Lee–Yang measure under the
fold map `z ↦ (1 + Re z)/2 = cos²(θ/2)`. The same body as the plan's `exAG_nu` (convention
E6). -/
def exAH_nu (K : ℝ) : Measure ℝ := (exAH_mu K).map fun z : Circle ↦ (1 + (z : ℂ).re) / 2

/-! ### First bridges -/

/-- The torus polynomial is the generating polynomial of the weight `y^{3|S| - e(S)}` on the
subsets of the torus. -/
theorem exAH_Q_eq_gen (L : ℕ) [NeZero L] :
    exAH_Q L = exAH_gen
      (fun S : Finset (InfraSite L) ↦ (X : ℤ[X]) ^ (3 * S.card - (exAH_torusBonds L S).card))
      Finset.univ := by
  rw [exAH_Q, exAH_gen, Finset.powerset_univ]

/-- The lattice polynomial is the generating polynomial of the weight `y^{3|S| - e(S)}`. -/
theorem exAH_QV_eq_gen (V : Finset Site) :
    exAH_QV V = exAH_gen
      (fun S : Finset Site ↦ (X : ℤ[X]) ^ (3 * S.card - (bonds S).card)) V := rfl

/-- The rooted lattice polynomial is the rooted generating polynomial of the weight
`y^{3|S| - e(S)}`. -/
theorem exAH_QVo_eq_genRoot (V : Finset Site) (o : Site) :
    exAH_QVo V o = exAH_genRoot
      (fun S : Finset Site ↦ (X : ℤ[X]) ^ (3 * S.card - (bonds S).card)) V o := rfl

/-- For `L ≥ 3` the bonds of the torus are the edges `infraEdges L` of the library: the
partition function in a field is the sum over configurations of
`exp(Σ_{e ∈ infraEdges L} K σ_e + h Σ_x σ_x)`. -/
theorem exAH_Z_eq_edges (L : ℕ) [NeZero L] (hL : 3 ≤ L) (K h : ℝ) :
    exAH_Z L K h = ∑ S ∈ (Finset.univ : Finset (InfraSite L)).powerset,
      Real.exp (∑ e ∈ infraEdges L, K * pairSpin S e + h * ∑ x : InfraSite L, spin S x) := by
  rw [exAH_Z, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [infraEdges_sum L hL fun e ↦ K * pairSpin S e, Finset.mul_sum, ← Finset.univ_product_univ,
    Finset.sum_product]
  rfl

end

end Ising3D
