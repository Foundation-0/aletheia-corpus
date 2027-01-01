import Ising.PaperII.Arithmetic.Locality.Torus
import Ising.PaperII.Arithmetic.FoldedAlgebra.Moment
import Ising.PaperII.Pressure.Uniqueness.Binom
import Ising.PaperII.Pressure.Truncation.Pressure
import Ising.Shared.Pressure.Anisotropic.Graph

set_option autoImplicit false

/-!
# Paper II, stage P2N: the anisotropic model in dimension `d` (definitions)

Source: `appendices/G-dimensional-reduction.tex` of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/` (Appendix G, "Dimensional reduction and
Onsager's solution"). Everything is defined for an arbitrary number `d` of axes; the paper uses
`d = 2, 3` (and `d = 4` in Appendix H).

## Finite-volume polynomials

* `u : Fin d → H` are the steps of a lattice, an additive group `H`; `p2N_tu N` are the unit
  vectors of the torus with side lengths `N_1, …, N_d`, `p2N_lu d` those of `ℤ^d`.
* `p2N_ei u S i = e_i(S)`, the number of bonds `{x, x + u_i}` with both ends in `S`;
  `p2N_pi u S i = p_i(S) = |S| - e_i(S)`.
* `p2N_Q u W t y = Σ_{S ⊆ W} t^{|S|} ∏_i y_i^{p_i(S)}` is (eq:directional-Q) with values in any
  commutative ring; `p2N_QT N t y` is the torus, `p2N_QB V t y` a finite `V ⊆ ℤ^d` with plus
  boundary conditions (boxes: `p2N_box L`). `p2N_QTX N`, `p2N_QBX V ∈ ℤ[y_1, …, y_d][t]` are the
  polynomials themselves. They are the polynomials `p2A_QDir` of stage P2A (`P2NPoly.lean`).
* `p2N_QTo N o = Σ_{S ∋ o} t^{|S|} ∏_i y_i^{p_i(S)}`, the numerator `Q_{V,o}^{(d)}`.
* `p2N_G d m = G_m^{(d)} = -[t^m] Q_{V,o}/Q_V` (cube of side `2m + 1`) and
  `p2N_C d n = C_n^{(d)}`, (eq:directional-C), in `ℤ[y_1, …, y_d]`.
* `p2N_W N`, the polynomial with `Q_V(t, y) = (1 + t)^V W_V(t/(1 + t)², y)`, and
  `p2N_CV N n = C_{V,n} = -(n/V)[η^n] log W_V ∈ ℚ[y_1, …, y_d]`.
* `p2N_F d = 𝓕_d` and `p2N_B d = 𝓑_d = η ∂_η 𝓕_d`, formal series in `η` over `ℚ[y_1, …, y_d]`.

## The model

* Couplings `K : Fin d → ℝ`, field `h`; `p2N_y K i = e^{-4K_i}`. A configuration is given by its
  set `S` of minus spins (`spin S x = -1` for `x ∈ S`, `1` otherwise).
* `p2N_wT N K h S` is the Boltzmann weight on the torus (bonds `(x, i) = {x, x + e_i}`, one for each
  vertex and each axis), `p2N_ZT` the partition function and `p2N_psiT` the finite-volume pressure.
* `p2N_wP V K h S`, `p2N_ZP V K h`: plus boundary conditions on a finite `V ⊆ ℤ^d`, the bonds being
  all bonds of `ℤ^d` that touch `V` (`p2N_touch V`).
* `p2N_ZF V K h`: free boundary; `p2N_psi K h = ψ_{dD}(𝐊, h)` is the limit of `|V|⁻¹ log Z_V` over
  boxes whose sides all tend to infinity. This is the library's definition of the pressure; for
  `d = 3` it is `pressure K h` (`P2NPressure.lean`).
* `p2N_zeros N K` are the zeros of `Q_V(t, y)`, `p2N_mom N K n` the moments of the folded zeros,
  `p2N_nu N K` the corresponding probability measure, `p2N_mag N K h` the magnetization per spin.

## Operators and Onsager's formula

* `p2N_theta j = t_j ∂/∂t_j`, `p2N_P a b = (θ_a - θ_b)²`, `p2N_Multiaffine`.
* `p2N_A K₁ K₂ θ₁ θ₂` and `p2N_P2 y₁ y₂ θ₁ θ₂` are the trigonometric polynomials `A` and `P_2`;
  `p2N_OnsagerAt K₁ K₂` and `p2N_OnsagerFormula` state Onsager's formula. They are propositions,
  not assumptions. The stage P2U proves the formula (`p2U_onsager`); the statements of `P2NOnsager`
  were written before that and take it as an explicit hypothesis.
-/

open Polynomial Filter Topology MeasureTheory
open scoped PowerSeries ENNReal

namespace Ising3D

noncomputable section

/-! ### The directional polynomial of a finite part of a lattice -/

section Lattice

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {d : ℕ}

/-- `e_i(S)`: the number of edges `{x, x + u_i}` in direction `i` with both endpoints in `S`
(Appendix G l.31-32). -/
def p2N_ei (u : Fin d → H) (S : Finset H) (i : Fin d) : ℕ := (S.filter fun x ↦ x + u i ∈ S).card

/-- `p_i(S) = |S| - e_i(S)` (Appendix G l.34). -/
def p2N_pi (u : Fin d → H) (S : Finset H) (i : Fin d) : ℕ := S.card - p2N_ei u S i

/-- (eq:directional-Q) `Q_G^{(d)}(t, 𝐲) = Σ_{S ⊆ W} t^{|S|} ∏_i y_i^{p_i(S)}` for the finite part
`W` of the lattice with steps `u_1, …, u_d`, evaluated in a commutative ring. -/
def p2N_Q (u : Fin d → H) (W : Finset H) {R : Type*} [CommRing R] (t : R) (y : Fin d → R) : R :=
  ∑ S ∈ W.powerset, t ^ S.card * ∏ i, y i ^ p2N_pi u S i

end Lattice

variable {d : ℕ}

/-- The unit vectors of the `d`-dimensional torus with side lengths `N_1, …, N_d`. -/
def p2N_tu (N : Fin d → ℕ) : Fin d → p2A_TorusSite N := fun i ↦ Pi.single i 1

/-- The unit vectors of `ℤ^d`. -/
def p2N_lu (d : ℕ) : Fin d → (Fin d → ℤ) := fun i ↦ Pi.single i 1

/-- The box `[0, L_1) × ⋯ × [0, L_d)` in `ℤ^d`; for `d = 3` it is the library's `box L`. -/
def p2N_box (L : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (L i)

/-- `Q_V^{(d)}(t, 𝐲)` on the torus with side lengths `N_i`, at the points `t`, `y_i` of a
commutative ring. -/
def p2N_QT (N : Fin d → ℕ) [∀ i, NeZero (N i)] {R : Type*} [CommRing R] (t : R)
    (y : Fin d → R) : R :=
  p2N_Q (p2N_tu N) Finset.univ t y

/-- `Q_V^{(d)}(t, 𝐲)` of a finite `V ⊆ ℤ^d` with plus boundary conditions, at the points `t`, `y_i`
of a commutative ring. -/
def p2N_QB (V : Finset (Fin d → ℤ)) {R : Type*} [CommRing R] (t : R) (y : Fin d → R) : R :=
  p2N_Q (p2N_lu d) V t y

/-- The polynomial `Q_V^{(d)} ∈ ℤ[y_1, …, y_d][t]` of the torus. -/
def p2N_QTX (N : Fin d → ℕ) [∀ i, NeZero (N i)] : (MvPolynomial (Fin d) ℤ)[X] :=
  p2N_QT N X fun i ↦ C (MvPolynomial.X i)

/-- The polynomial `Q_V^{(d)} ∈ ℤ[y_1, …, y_d][t]` of a finite `V ⊆ ℤ^d` with plus boundary. -/
def p2N_QBX (V : Finset (Fin d → ℤ)) : (MvPolynomial (Fin d) ℤ)[X] :=
  p2N_QB V X fun i ↦ C (MvPolynomial.X i)

/-- `Q_{V,o}^{(d)} = Σ_{S ∋ o} t^{|S|} ∏_i y_i^{p_i(S)}` on the torus: "the numerator restricts the
sum to `S ∋ o`" (Appendix G l.84-85). -/
def p2N_QTo (N : Fin d → ℕ) [∀ i, NeZero (N i)] (o : p2A_TorusSite N) :
    (MvPolynomial (Fin d) ℤ)[X] :=
  ∑ S ∈ (Finset.univ : Finset (Finset (p2A_TorusSite N))).filter (fun S ↦ o ∈ S),
    X ^ S.card * ∏ i, C (MvPolynomial.X i) ^ p2N_pi (p2N_tu N) S i

/-- `G_m^{(d)} ∈ ℤ[y_1, …, y_d]`: `-[t^m] Q_{V,o}^{(d)}/Q_V^{(d)}` on the periodic cube of side
`2m + 1`, the smallest one with `L > 2m` (Appendix G l.81-84). That any torus with sides at least
`2m` and any root give the same polynomial is `p2N_G_spec`. -/
def p2N_G (d m : ℕ) : MvPolynomial (Fin d) ℤ :=
  -PowerSeries.coeff m
    (((p2N_QTo (fun _ : Fin d ↦ 2 * m + 1) 0 : (MvPolynomial (Fin d) ℤ)[X]) :
        (MvPolynomial (Fin d) ℤ)⟦X⟧) *
      PowerSeries.invOfUnit ((p2N_QTX (fun _ : Fin d ↦ 2 * m + 1) :
        (MvPolynomial (Fin d) ℤ)[X]) : (MvPolynomial (Fin d) ℤ)⟦X⟧) 1)

/-- `C_n^{(d)} = ½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m) G_m^{(d)} ∈ ℤ[y_1, …, y_d]`, the right
side of (eq:directional-C), for `n ≥ 1` (where the central binomial coefficient is even). -/
def p2N_C (d n : ℕ) : MvPolynomial (Fin d) ℤ := p2D_fwd (p2N_G d) n

/-! ### Rational coefficients, the field `ℚ(𝐲)`, folding -/

/-- The inclusion `ℤ[y_1, …, y_d] → ℚ[y_1, …, y_d]`. -/
def p2N_toQ (d : ℕ) : MvPolynomial (Fin d) ℤ →+* MvPolynomial (Fin d) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ)

/-- The field `ℚ(𝐲) = ℚ(y_1, …, y_d)`. -/
abbrev p2N_E (d : ℕ) : Type := FractionRing (MvPolynomial (Fin d) ℚ)

/-- The inclusion `ℤ[y_1, …, y_d] → ℚ(y_1, …, y_d)`. -/
def p2N_emb (d : ℕ) : MvPolynomial (Fin d) ℤ →+* p2N_E d :=
  (algebraMap (MvPolynomial (Fin d) ℚ) (p2N_E d)).comp (p2N_toQ d)

/-- The indeterminate `y_i` of `ℚ(y_1, …, y_d)`. -/
def p2N_yE (d : ℕ) (i : Fin d) : p2N_E d := p2N_emb d (MvPolynomial.X i)

/-- The occupation ratio `𝓡_o ∈ ℚ(𝐲)⟦t⟧` at the vertex `o` of the torus: activity `t Y_d` at every
vertex and pair weight `q_i = y_i⁻¹` on the edges in direction `i` (Appendix G l.61-73). -/
def p2N_R (N : Fin d → ℕ) [∀ i, NeZero (N i)] (o : p2A_TorusSite N) : (p2N_E d)⟦X⟧ :=
  p2G_ratio (p2G_stepGraph (p2N_tu N))
    (p2G_stepW (p2N_tu N) fun i ↦ PowerSeries.C (p2N_yE d i)⁻¹) Finset.univ
    (fun _ ↦ PowerSeries.X * PowerSeries.C (∏ i, p2N_yE d i)) o

/-- The polynomial `W_V(η, 𝐲) ∈ ℤ[𝐲][η]` with `Q_V(t, 𝐲) = (1 + t)^V W_V(t/(1 + t)², 𝐲)`: the ratio
of `Q_V` to the independent-spin value `(1 + t)^V` as a function of the invariant `η`. -/
def p2N_W (N : Fin d → ℕ) [∀ i, NeZero (N i)] : (MvPolynomial (Fin d) ℤ)[X] :=
  exAH_recW (∏ i, N i) (p2N_QTX N)

/-- `C_{V,n} = -(n/V) [η^n] log (Q_V(t, 𝐲)/(1 + t)^V) ∈ ℚ[𝐲]` (Appendix G l.104-115), the logarithm
being expanded in `η`. -/
def p2N_CV (N : Fin d → ℕ) [∀ i, NeZero (N i)] (n : ℕ) : MvPolynomial (Fin d) ℚ :=
  -(((n : ℚ) / ((∏ i, N i : ℕ) : ℚ)) • PowerSeries.coeff n (PowerSeries.logOf
    (((p2N_W N).map (p2N_toQ d) : (MvPolynomial (Fin d) ℚ)[X]) :
      (MvPolynomial (Fin d) ℚ)⟦X⟧)))

/-- `𝓕_d(η, 𝐲) = Σ_{n ≥ 1} C_n^{(d)}(𝐲) η^n/n`, a formal series in `η`. -/
def p2N_F (d : ℕ) : (MvPolynomial (Fin d) ℚ)⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else ((n : ℚ)⁻¹) • p2N_toQ d (p2N_C d n)

/-- `𝓑_d = η ∂_η 𝓕_d`. -/
def p2N_B (d : ℕ) : (MvPolynomial (Fin d) ℚ)⟦X⟧ := PowerSeries.X * d⁄dX (p2N_F d)

/-! ### The model at real couplings -/

/-- `y_i = e^{-4K_i}`. -/
def p2N_y (K : Fin d → ℝ) : Fin d → ℝ := fun i ↦ Real.exp (-4 * K i)

/-- `η = 1/(4 cosh² h)`. -/
def p2N_eta (h : ℝ) : ℝ := 1 / (4 * Real.cosh h ^ 2)

/-- The value of an integer polynomial in `y_1, …, y_d` at a point of an algebra. -/
abbrev p2N_ev {A : Type*} [CommRing A] (y : Fin d → A) (P : MvPolynomial (Fin d) ℤ) : A :=
  MvPolynomial.aeval y P

/-- The Boltzmann weight of the configuration with the set `S` of minus spins on the torus with
side lengths `N_i`. -/
def p2N_wT (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ) (h : ℝ)
    (S : Finset (p2A_TorusSite N)) : ℝ :=
  Real.exp (∑ b : p2A_TorusSite N × Fin d, K b.2 * (spin S b.1 * spin S (b.1 + p2N_tu N b.2)) +
    h * ∑ x : p2A_TorusSite N, spin S x)

/-- The partition function of the torus. -/
def p2N_ZT (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ) (h : ℝ) : ℝ :=
  ∑ S : Finset (p2A_TorusSite N), p2N_wT N K h S

/-- The finite-volume pressure `V⁻¹ log Z_V` of the torus. -/
def p2N_psiT (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ) (h : ℝ) : ℝ :=
  Real.log (p2N_ZT N K h) / ((∏ i, N i : ℕ) : ℝ)

/-- The bonds `(x, i) = {x, x + e_i}` of `ℤ^d` with at least one end in `V`. -/
def p2N_touch (V : Finset (Fin d → ℤ)) : Finset ((Fin d → ℤ) × Fin d) :=
  V ×ˢ Finset.univ ∪ (V ×ˢ Finset.univ).image fun b ↦ (b.1 - p2N_lu d b.2, b.2)

/-- The Boltzmann weight on a finite `V ⊆ ℤ^d` with plus boundary conditions: the exterior spins
are fixed to `+1` and every bond touching `V` is counted. -/
def p2N_wP (V : Finset (Fin d → ℤ)) (K : Fin d → ℝ) (h : ℝ) (S : Finset (Fin d → ℤ)) : ℝ :=
  Real.exp (∑ b ∈ p2N_touch V, K b.2 * (spin S b.1 * spin S (b.1 + p2N_lu d b.2)) +
    h * ∑ x ∈ V, spin S x)

/-- The partition function of a finite `V ⊆ ℤ^d` with plus boundary conditions. -/
def p2N_ZP (V : Finset (Fin d → ℤ)) (K : Fin d → ℝ) (h : ℝ) : ℝ :=
  ∑ S ∈ V.powerset, p2N_wP V K h S

/-- The partition function of a finite `V ⊆ ℤ^d` with free boundary. -/
def p2N_ZF (V : Finset (Fin d → ℤ)) (K : Fin d → ℝ) (h : ℝ) : ℝ :=
  ∑ S ∈ V.powerset, Real.exp
    (∑ b ∈ p2A_latBonds V, K b.2 * (spin S b.1 * spin S (b.1 + p2N_lu d b.2)) +
      h * ∑ x ∈ V, spin S x)

/-- The pressure `ψ_{dD}(𝐊, h)`: the limit of `|V|⁻¹ log Z_V(𝐊, h)` over the boxes `V` of `ℤ^d` all
of whose sides tend to infinity (free boundary, as in the library's `pressure`). -/
def p2N_psi (K : Fin d → ℝ) (h : ℝ) : ℝ :=
  limUnder atTop fun L : Fin d → ℕ ↦
    Real.log (p2N_ZF (p2N_box L) K h) / ((∏ i, L i : ℕ) : ℝ)

/-- The truncated pressure `ψ_{dD,N}` of (eq:directional-pressure). -/
def p2N_psiN (M : ℕ) (K : Fin d → ℝ) (h : ℝ) : ℝ :=
  Real.log (2 * Real.cosh h) - 1 / 4 * Real.log (∏ i, p2N_y K i) -
    ∑ n ∈ Finset.Icc 1 M, p2N_ev (p2N_y K) (p2N_C d n) / n * p2N_eta h ^ n

/-- The polynomial `Q_V(t, 𝐲) ∈ ℝ[t]` of the torus at `y_i = e^{-4K_i}`. -/
def p2N_QR (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ) : ℝ[X] :=
  p2N_QT N X fun i ↦ C (p2N_y K i)

/-- The zeros of `Q_V(t, 𝐲)` in the fugacity plane, with multiplicity. -/
def p2N_zeros (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ) : Multiset ℂ :=
  (p2N_QR N K).aroots ℂ

/-- The `n`-th moment `V⁻¹ Σ_j λ_j^n` of the folded zeros `λ_j = (2 + r_j + r_j⁻¹)/4`. -/
def p2N_mom (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ) (n : ℕ) : ℝ :=
  ((p2N_zeros N K).map fun r ↦ exAH_fold r ^ n).sum / ((∏ i, N i : ℕ) : ℝ)

/-- The measure `V⁻¹ Σ_j δ_{λ_j}` of the folded zeros. -/
def p2N_nu (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ) : Measure ℝ :=
  (((∏ i, N i : ℕ) : ℝ≥0∞))⁻¹ •
    (((p2N_zeros N K).map exAH_fold).map Measure.dirac).sum

/-- The magnetization per spin of the torus, the Gibbs average of `V⁻¹ Σ_x s_x`. -/
def p2N_mag (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ) (h : ℝ) : ℝ :=
  (∑ S : Finset (p2A_TorusSite N), (∑ x : p2A_TorusSite N, spin S x) * p2N_wT N K h S) /
    p2N_ZT N K h / ((∏ i, N i : ℕ) : ℝ)

/-! ### Operators on the vertex fugacities -/

section Operators

variable {σ R : Type*} [CommRing R]

/-- The Euler operator `θ_j = t_j ∂/∂t_j`. -/
def p2N_theta (j : σ) : Module.End R (MvPolynomial σ R) :=
  LinearMap.mulLeft R (MvPolynomial.X j) ∘ₗ (MvPolynomial.pderiv j).toLinearMap

/-- `P_{ab} = (θ_a - θ_b)²`. -/
def p2N_P (a b : σ) : Module.End R (MvPolynomial σ R) := (p2N_theta a - p2N_theta b) ^ 2

/-- Multiaffine polynomials: every variable has degree at most one in every monomial. -/
def p2N_Multiaffine (F : MvPolynomial σ R) : Prop := ∀ m ∈ F.support, ∀ j, m j ≤ 1

end Operators

/-- The torus polynomial with one fugacity `t_a` for each vertex,
`Q_V^{(d)}(𝐭, 𝐲) = Σ_S ∏_{a ∈ S} t_a ∏_i y_i^{p_i(S)}`. -/
def p2N_Qmv (N : Fin d → ℕ) [∀ i, NeZero (N i)] {R : Type*} [CommRing R] (y : Fin d → R) :
    MvPolynomial (p2A_TorusSite N) R :=
  ∑ S : Finset (p2A_TorusSite N),
    MvPolynomial.C (∏ i, y i ^ p2N_pi (p2N_tu N) S i) * ∏ a ∈ S, MvPolynomial.X a

/-! ### Onsager's formula -/

/-- `A(θ₁, θ₂) = c₁ c₂ - s₁ cos θ₁ - s₂ cos θ₂`, `c_i = cosh 2K_i`, `s_i = sinh 2K_i`. -/
def p2N_A (K₁ K₂ θ₁ θ₂ : ℝ) : ℝ :=
  Real.cosh (2 * K₁) * Real.cosh (2 * K₂) - Real.sinh (2 * K₁) * Real.cos θ₁ -
    Real.sinh (2 * K₂) * Real.cos θ₂

/-- `P_2 = (1 + y₁)(1 + y₂) - 2√y₂ (1 - y₁) cos θ₁ - 2√y₁ (1 - y₂) cos θ₂`. -/
def p2N_P2 (y₁ y₂ θ₁ θ₂ : ℝ) : ℝ :=
  (1 + y₁) * (1 + y₂) - 2 * Real.sqrt y₂ * (1 - y₁) * Real.cos θ₁ -
    2 * Real.sqrt y₁ * (1 - y₂) * Real.cos θ₂

/-- **Onsager's formula at the couplings `K₁, K₂`** (cited in Appendix G l.288-296; proved in
`p2U_onsager`): `ψ_{2D}(K₁, K₂, 0) = log 2 + (1/8π²) ∫₀^{2π}∫₀^{2π} log A(θ₁, θ₂) dθ₁ dθ₂`. -/
def p2N_OnsagerAt (K₁ K₂ : ℝ) : Prop :=
  p2N_psi ![K₁, K₂] 0 = Real.log 2 + 1 / (8 * Real.pi ^ 2) *
    ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
      Real.log (p2N_A K₁ K₂ θ₁ θ₂)

/-- **Onsager's formula** for all couplings `K₁, K₂ ≥ 0`, the theorem of Onsager that the paper
cites. A proposition; `p2U_onsager` proves it. -/
def p2N_OnsagerFormula : Prop := ∀ K₁ K₂ : ℝ, 0 ≤ K₁ → 0 ≤ K₂ → p2N_OnsagerAt K₁ K₂

end

end Ising3D
