import Ising.PaperII.Cubic.FiniteGraphs.Definitions
import Ising.Shared.Foundations.BondCovariance
import Ising.Shared.Analysis.PowerSeries.RegAt

/-!
# Finite-width transfer matrices of the planar strip: frozen definitions (stage AT)

Definitions of `manuscript/cubic_ising_ams.tex`, Section 19.2 (tex 3979-4040) and the strip
correlation of Lemma 19.4 (tex 4042-4103), in the conventions of tex 3845-3978 (`a, b, c` are
the activities of the three coordinate directions; the strip has finite width in the
`b`-direction and is infinite in the `c`-direction).

**The space.** `𝒱_W = (ℚ²)^{⊗W}` with its basis `|S⟩`, `S ⊆ {1, …, W}`, is modelled by functions
`Finset (Fin W) → R` (the paper's site `i ∈ {1, …, W}` is `i - 1 : Fin W`); `|S⟩` is
`Pi.single S 1`, operators are matrices indexed by `Finset (Fin W)`, and the transpose is
`Matrix.transpose` in this basis.

* `cubAT_X R W i`, `cubAT_Z R W i`: the operators `X_i`, `Z_i` (`X_i|T⟩ = |T ∆ {i}⟩`,
  `Z_i|S⟩ = ∓|S⟩` according as `i ∈ S` or not);
* `cubAT_N R W`: the number operator `N_W` (diagonal entry `|S|`; the paper's formula
  `N_W = Σ (I - Z_i)/2` is a theorem); `cubAT_cPowN W c`: the diagonal matrix `c^{N_W}`;
  `cubAT_Pi R W`: the parity operator `∏ Z_i` (diagonal entry `(-1)^{|S|}`);
* `cubAT_edgeL`, `cubAT_edgeR`, `cubAT_J R W e`: the edge `e : Fin (W - 1)` of the open chain
  joins the sites `e` and `e + 1`; `J_e = X_e X_{e+1}`;
* `cubAT_Hgen W b = ∏_e (I + b_e J_e)` (per-edge activities, as needed in Section 19.3),
  `cubAT_H W b = H_W(b)`; `cubAT_HhalfGen W p q = ∏_e (p_e I + q_e J_e)`,
  `cubAT_TGen W p q c = H^{1/2} c^{N_W} H^{1/2}` for given square-root factors;
* `cubAT_sqrtEven K`, `cubAT_sqrtOdd K`: the even and odd parts `p(b)`, `q(b)` of the binomial
  series `(1 + b)^{1/2}` in `K⟦b⟧`; since `J_e² = I`, `(I + b J_e)^{1/2} = p(b) I + q(b) J_e`;
  `cubAT_Hhalf K W` is the formal square root `H_W(b)^{1/2}` and `cubAT_T K W c` is
  `T_W(b, c) = H_W(b)^{1/2} c^{N_W} H_W(b)^{1/2}` (eq. sec:eq:transfer), with entries in `K⟦b⟧`
  for a commutative `ℚ`-algebra `K` and an element `c : K`. The paper's choice is
  `K = ℚ(c) = RatFunc ℚ`, `c = RatFunc.X`; `K = ℚ⟦c⟧` gives the objects in `ℚ⟦c⟧⟦b⟧`.
* `cubAT_fixPt Φ`: the fixed point of a map on `ι → K⟦b⟧` that raises the `b`-adic order of
  differences (`cubAT_Contracting Φ`; the coefficient of `b^m` is read off the `(m+1)`-st
  iterate);
* the vacuum (eq. sec:eq:vacuum-branch, by the recursion of tex 4010-4024):
  `cubAT_vacMap` is the map whose fixed point `cubAT_vacUn K W c` is the unnormalised
  eigenvector `|∅⟩ + w` (the nonvacuum equations solved for `w`, one degree at a time),
  `cubAT_lam K W c = λ_W` its eigenvalue, `cubAT_fsqrt f` the formal square root (binomial series)
  of a series with constant term `1`, and `cubAT_Omega K W c = Ω_W` the normalised vector;
* `cubAT_Odd W`, `cubAT_Todd`, `cubAT_P`, `cubAT_XOmega`, `cubAT_u`, `cubAT_S`: the odd sets,
  `T_{W,o}`, `P_W = λ_W⁻¹ T_{W,o}`, the vectors `X_i Ω_W`, `u_W` and `S_W(b, c)`
  (eq. sec:eq:strip-overlap);
* `cubAT_GapUnits W c`: the hypothesis that `1 - c^k` is a unit for `1 ≤ k ≤ 2W`, under which
  the recursion and the inverse in `S_W` make sense (it holds for `c = X` in `ℚ(c)`, `ℚ⟦c⟧` and
  `ℚ((c))`);
* the strip correlation `C_W(i, j; h)` (Lemma 19.4; fixed as in stages.md, Section 5):
  `cubAT_stripSite W i y` is the site `(0, i, y)` of the plane `x₀ = 0` (convention G3: `b = X 1`,
  `c = X 2`), `cubAT_rect W M` the open rectangle `{0} × [0, W) × [-M, M]`, `cubAT_rectCorr` the
  formal correlation `𝒞(σ_u σ_v) = N({u} ∆ {v}) / P` of the rectangle in the directional
  variables (stage AA's per-edge polynomials specialised by `cubAA_dir`), `cubAT_stabLim` the
  coefficientwise stabilised limit, and `cubAT_stripCorr W i j h` its limit as `M → ∞`;
* `cubAT_toBC R : R⟦a, b, c⟧ → R⟦c⟧⟦b⟧` (setting `a = 0`), to compare planar series with the
  transfer-matrix objects over `ℚ⟦c⟧⟦b⟧`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Matrix
open scoped PowerSeries Kronecker

/-! ### Spin operators on `𝒱_W` -/

section Operators

variable (R : Type*) [Ring R] (W : ℕ)

/-- The operator `X_i`: the matrix `[[0,1],[1,0]]` on the tensor factor `i` and the identity on
the others; `X_i |T⟩ = |T ∆ {i}⟩`, so its `(S, T)` entry is `1` if `S = T ∆ {i}` and `0`
otherwise (tex 3984-3990). -/
def cubAT_X (i : Fin W) : Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  Matrix.of fun S T ↦ if S = symmDiff T {i} then 1 else 0

/-- The operator `Z_i`: the matrix `diag(1, -1)` on the tensor factor `i`; it is diagonal with
entry `-1` on `|S⟩` if `i ∈ S` and `1` otherwise (tex 3984-3990). -/
def cubAT_Z (i : Fin W) : Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  Matrix.diagonal fun S ↦ if i ∈ S then -1 else 1

/-- The number operator `N_W = Σ_i (I - Z_i)/2`, the diagonal matrix with entry `|S|` on `|S⟩`
(tex 3991-3993; the paper's formula is `cubAT_d_two_smul_N` / `cubAT_d_N_eq_sum`). -/
def cubAT_N : Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  Matrix.diagonal fun S ↦ (S.card : R)

/-- The parity operator `∏_i Z_i`, the diagonal matrix with entry `(-1)^{|S|}` on `|S⟩`
(tex 4022; `cubAT_d_Pi_eq_prod_Z` identifies it with the product of the `Z_i`). -/
def cubAT_Pi : Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  Matrix.diagonal fun S ↦ (-1) ^ S.card

variable {R} {W}

/-- The matrix `c^{N_W}`: diagonal with entry `c^{|S|}` on `|S⟩` (tex 3998-4001). -/
def cubAT_cPowN (W : ℕ) (c : R) : Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  Matrix.diagonal fun S ↦ c ^ S.card

/-- The left end `e` of the edge `e : Fin (W - 1)` of the open chain on `Fin W`. -/
def cubAT_edgeL (e : Fin (W - 1)) : Fin W :=
  ⟨e.val, by have := e.isLt; omega⟩

/-- The right end `e + 1` of the edge `e : Fin (W - 1)` of the open chain on `Fin W`. -/
def cubAT_edgeR (e : Fin (W - 1)) : Fin W :=
  ⟨e.val + 1, by have := e.isLt; omega⟩

variable (R) (W)

/-- The horizontal bond operator `J_e = X_e X_{e+1}` of the edge `e` (tex 3991-3995). -/
def cubAT_J (e : Fin (W - 1)) : Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  cubAT_X R W (cubAT_edgeL e) * cubAT_X R W (cubAT_edgeR e)

variable {R}

/-- The horizontal row weight with independent edge activities,
`H(b) = ∏_{e} (I + b_e X_e X_{e+1})`, the product over the `W - 1` edges of the open chain in
their natural order (tex 3991-3995 and 4159-4160; the factors commute,
`cubAT_d_commute_factors`). -/
def cubAT_Hgen (b : Fin (W - 1) → R) : Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  ((List.finRange (W - 1)).map fun e ↦ 1 + b e • cubAT_J R W e).prod

/-- The horizontal row weight `H_W(b) = ∏_{i=1}^{W-1} (I + b X_i X_{i+1})` (tex 3991-3995). -/
def cubAT_H (b : R) : Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  cubAT_Hgen W fun _ ↦ b

/-- The product `∏_e (p_e I + q_e X_e X_{e+1})`. With `p_e² + q_e² = 1` and `2 p_e q_e = b_e` it
squares to `cubAT_Hgen W b` (`cubAT_d_HhalfGen_mul_self`), since `(X_e X_{e+1})² = I`; with the
binomial coefficients of `cubAT_sqrtEven`, `cubAT_sqrtOdd` it is the formal square root
`H^{1/2}` of tex 3996-3998. -/
def cubAT_HhalfGen (p q : Fin (W - 1) → R) : Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  ((List.finRange (W - 1)).map fun e ↦ p e • (1 : Matrix (Finset (Fin W)) (Finset (Fin W)) R) +
    q e • cubAT_J R W e).prod

/-- The transfer matrix `H^{1/2} c^{N_W} H^{1/2}` built from the square-root factors
`p_e I + q_e J_e` (eq. sec:eq:transfer, tex 3996-3998, in the generality of tex 4159-4160). -/
def cubAT_TGen (p q : Fin (W - 1) → R) (c : R) : Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  cubAT_HhalfGen W p q * cubAT_cPowN W c * cubAT_HhalfGen W p q

end Operators

/-! ### The formal square root and the transfer matrix `T_W(b, c)` -/

section Transfer

variable (K : Type*) [CommRing K] [Algebra ℚ K] (W : ℕ)

/-- The even part `p(b) = ((1 + b)^{1/2} + (1 - b)^{1/2})/2 = Σ_{n even} binom(1/2, n) b^n` of the
binomial series `(1 + b)^{1/2}` (Mathlib's `PowerSeries.binomialSeries`), in `K⟦b⟧`. -/
def cubAT_sqrtEven : K⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if Even n then PowerSeries.coeff n (PowerSeries.binomialSeries K (1 / 2 : ℚ)) else 0

/-- The odd part `q(b) = ((1 + b)^{1/2} - (1 - b)^{1/2})/2 = Σ_{n odd} binom(1/2, n) b^n` of the
binomial series `(1 + b)^{1/2}`, in `K⟦b⟧`. -/
def cubAT_sqrtOdd : K⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if Even n then 0 else PowerSeries.coeff n (PowerSeries.binomialSeries K (1 / 2 : ℚ))

/-- The formal matrix square root `H_W(b)^{1/2} = ∏_e (p(b) I + q(b) X_e X_{e+1})` in
`K⟦b⟧`: the unique matrix with constant term `I` whose square is `H_W(b)`
(`cubAT_d_Hhalf_mul_self`, `cubAT_d_Hhalf_unique`); it is the binomial series of tex 3996-3998,
evaluated factor by factor (the factors commute). -/
def cubAT_Hhalf : Matrix (Finset (Fin W)) (Finset (Fin W)) K⟦X⟧ :=
  cubAT_HhalfGen W (fun _ ↦ cubAT_sqrtEven K) fun _ ↦ cubAT_sqrtOdd K

/-- The transfer matrix `T_W(b, c) = H_W(b)^{1/2} c^{N_W} H_W(b)^{1/2}` (eq. sec:eq:transfer,
tex 3996-3998) with entries in `K⟦b⟧`, for an element `c` of the commutative `ℚ`-algebra `K`. -/
def cubAT_T (c : K) : Matrix (Finset (Fin W)) (Finset (Fin W)) K⟦X⟧ :=
  cubAT_TGen W (fun _ ↦ cubAT_sqrtEven K) (fun _ ↦ cubAT_sqrtOdd K) (PowerSeries.C c)

/-- The part `T_W - c^{N_W}` of the transfer matrix; its entries have zero constant term in `b`
(`cubAT_d_X_dvd_Tpert`), since `T_W(0, c) = c^{N_W}`. -/
def cubAT_Tpert (c : K) : Matrix (Finset (Fin W)) (Finset (Fin W)) K⟦X⟧ :=
  cubAT_T K W c - cubAT_cPowN W (PowerSeries.C c)

/-- The hypothesis that `1 - c^k` is a unit of `K` for `1 ≤ k ≤ 2W`: the divisors of the vacuum
recursion (`1 - c^{|S|}`, tex 4013-4017) and of the inverse in `S_W` (`1 - c^{r+s}`,
tex 4038-4040). -/
def cubAT_GapUnits (c : K) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 2 * W → IsUnit (1 - c ^ k)

end Transfer

/-! ### Fixed points of `b`-adic contractions -/

/-- The map `Φ` on vectors of power series raises the `b`-adic order of differences:
`X^k ∣ v - w` (entrywise) implies `X^{k+1} ∣ Φ v - Φ w`. -/
def cubAT_Contracting {ι K : Type*} [Ring K] (Φ : (ι → K⟦X⟧) → ι → K⟦X⟧) : Prop :=
  ∀ (k : ℕ) (v w : ι → K⟦X⟧), (∀ i, (PowerSeries.X : K⟦X⟧) ^ k ∣ v i - w i) →
    ∀ i, (PowerSeries.X : K⟦X⟧) ^ (k + 1) ∣ Φ v i - Φ w i

/-- The fixed point of a map `Φ` on vectors of power series that raises the `b`-adic order of
differences (`X^k ∣ v - w ⇒ X^{k+1} ∣ Φ v - Φ w`): its coefficient of `b^m` is that of the
`(m+1)`-st iterate of `Φ` at `0`. Under the contraction hypothesis it is the unique fixed point
(`cubAT_d_fixPt_eq`, `cubAT_d_fixPt_unique`); this is the degree-by-degree recursion of
tex 4010-4020. -/
def cubAT_fixPt {ι K : Type*} [Semiring K] (Φ : (ι → K⟦X⟧) → ι → K⟦X⟧) : ι → K⟦X⟧ :=
  fun i ↦ PowerSeries.mk fun m ↦ PowerSeries.coeff m ((Φ^[m + 1] 0) i)

/-! ### The vacuum `(Ω_W, λ_W)` -/

section Vacuum

variable (K : Type*) [CommRing K] [Algebra ℚ K] (W : ℕ)

/-- The recursion map of the unnormalised vacuum `v = |∅⟩ + w` (tex 4010-4020). Write
`T_W = c^{N_W} + T'` (`T' = cubAT_Tpert`, of positive order in `b`). The eigenvalue equation
`T_W v = μ v` with `v_∅ = 1` reads `μ = 1 + (T' v)_∅` (vacuum equation) and
`(1 - c^{|S|}) v_S = (T' v)_S - (T' v)_∅ v_S` for `S ≠ ∅` (nonvacuum equations); the map sends
`v` (with its `∅`-entry reset to `1`) to the solution of these equations for `v_S`, `S ≠ ∅`. -/
def cubAT_vacMap (c : K) (v : Finset (Fin W) → K⟦X⟧) : Finset (Fin W) → K⟦X⟧ :=
  fun S ↦ if S = ∅ then 1 else
    PowerSeries.C (Ring.inverse (1 - c ^ S.card)) *
      ((cubAT_Tpert K W c *ᵥ Function.update v ∅ 1) S -
        (cubAT_Tpert K W c *ᵥ Function.update v ∅ 1) ∅ * v S)

/-- The unnormalised vacuum eigenvector `|∅⟩ + w` of `T_W` (`w ⊥ |∅⟩`), the fixed point of the
recursion `cubAT_vacMap` (tex 4010-4020). -/
def cubAT_vacUn (c : K) : Finset (Fin W) → K⟦X⟧ :=
  cubAT_fixPt (cubAT_vacMap K W c)

/-- The vacuum eigenvalue `λ_W(b, c) = ⟨∅| T_W (|∅⟩ + w)` (the vacuum equation,
tex 4017-4018). -/
def cubAT_lam (c : K) : K⟦X⟧ :=
  (cubAT_T K W c *ᵥ cubAT_vacUn K W c) ∅

variable {K}

/-- The formal square root `f^{1/2} = Σ_n binom(1/2, n) (f - 1)^n` of a power series with constant
term `1` (the binomial series substituted at `f - 1`; tex 4019-4020). -/
def cubAT_fsqrt (f : K⟦X⟧) : K⟦X⟧ :=
  (PowerSeries.binomialSeries K (1 / 2 : ℚ)).subst (f - 1)

variable (K)

/-- The normalised even vacuum `Ω_W(b, c)` (eq. sec:eq:vacuum-branch, tex 4003-4024): the
unnormalised eigenvector divided by the formal square root of its squared norm. -/
def cubAT_Omega (c : K) : Finset (Fin W) → K⟦X⟧ :=
  Ring.inverse (cubAT_fsqrt (cubAT_vacUn K W c ⬝ᵥ cubAT_vacUn K W c)) • cubAT_vacUn K W c

/-! ### The odd sector, `P_W`, `u_W` and `S_W` -/

/-- The odd sets `S ⊆ {1, …, W}` (`|S|` odd), indexing the basis of the odd subspace
(tex 4026-4029). -/
abbrev cubAT_Odd : Type := {S : Finset (Fin W) // Odd S.card}

/-- The restriction `T_{W,o}` of `T_W` to the span of the odd sets (tex 4026-4027; `T_W`
preserves parity, `cubAT_d_T_parity`). -/
def cubAT_Todd (c : K) : Matrix (cubAT_Odd W) (cubAT_Odd W) K⟦X⟧ :=
  (cubAT_T K W c).submatrix Subtype.val Subtype.val

/-- The normalised odd transfer matrix `P_W = λ_W⁻¹ T_{W,o}` (tex 4027-4030). -/
def cubAT_P (c : K) : Matrix (cubAT_Odd W) (cubAT_Odd W) K⟦X⟧ :=
  Ring.inverse (cubAT_lam K W c) • cubAT_Todd K W c

/-- The vector `X_i Ω_W`, as a vector of the odd subspace (its even entries vanish because
`Ω_W` is even). -/
def cubAT_XOmega (c : K) (i : Fin W) : cubAT_Odd W → K⟦X⟧ :=
  fun S ↦ (cubAT_X K⟦X⟧ W i *ᵥ cubAT_Omega K W c) S.1

/-- The vector `u_W = Σ_i (X_i Ω_W) ⊗ (X_i Ω_W)` of the tensor square of the odd subspace
(tex 4027-4032). -/
def cubAT_u (c : K) : cubAT_Odd W × cubAT_Odd W → K⟦X⟧ :=
  fun ST ↦ ∑ i : Fin W, cubAT_XOmega K W c i ST.1 * cubAT_XOmega K W c i ST.2

/-- The strip overlap
`S_W(b, c) = ½ [u_Wᵀ (2 (I - P_W ⊗ P_W)⁻¹ - I) u_W - W]` (eq. sec:eq:strip-overlap,
tex 4033-4040); the inverse is the matrix inverse over `K⟦b⟧`, which exists under
`cubAT_GapUnits` (`cubAT_d_isUnit_det_one_sub_kron`). -/
def cubAT_S (c : K) : K⟦X⟧ :=
  (2⁻¹ : ℚ) • (cubAT_u K W c ⬝ᵥ
      (((2 : K⟦X⟧) • (1 - cubAT_P K W c ⊗ₖ cubAT_P K W c)⁻¹ - 1) *ᵥ cubAT_u K W c) -
    (W : K⟦X⟧))

end Vacuum

/-! ### The strip correlation `C_W(i, j; h)` -/

/-- The site `(0, i, y)` of `ℤ³`: horizontal position `i` (direction `1`, activity `b`) and
height `y` (direction `2`, activity `c`) in the plane `x₀ = 0` (convention G3). -/
def cubAT_stripSite (W : ℕ) (i : Fin W) (y : ℤ) : Site :=
  ![0, ((i : ℕ) : ℤ), y]

/-- The open `W × (2M + 1)` rectangle `{0} × [0, W) × [-M, M]` of the plane `x₀ = 0`. -/
def cubAT_rect (W M : ℕ) : Finset Site :=
  Fintype.piFinset ![({0} : Finset ℤ), Finset.Ico 0 (W : ℤ), Finset.Icc (-(M : ℤ)) M]

/-- The formal correlation `⟨σ_u σ_v⟩ = N_G({u} ∆ {v}) / P_G` of the rectangle `cubAT_rect W M`
between `u = (0, i, 0)` and `v = (0, j, h)`, with the per-edge polynomials of stage AA
specialised to the directional variables (`x_e = X (dir e)`: `b = X 1`, `c = X 2`). For `u = v`
the source set is empty and the correlation is `1`. -/
def cubAT_rectCorr (W M : ℕ) (i j : Fin W) (h : ℤ) : MvPowerSeries (Fin 3) ℤ :=
  (MvPolynomial.rename cubAA_dir (cubAA_N (latticeEdges (cubAT_rect W M))
      (symmDiff {cubAT_stripSite W i 0} {cubAT_stripSite W j h})) : MvPowerSeries (Fin 3) ℤ) *
    MvPowerSeries.invOfUnit
      (MvPolynomial.rename cubAA_dir (cubAA_P (latticeEdges (cubAT_rect W M))) :
        MvPowerSeries (Fin 3) ℤ) 1

open Classical in
/-- The coefficientwise stabilised limit of a sequence of power series: the coefficient of `x^n`
is the eventual value of the `n`-th coefficients (`0` if they do not stabilise). -/
def cubAT_stabLim {σ R : Type*} [Semiring R] (f : ℕ → MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun n ↦ if h : ∃ a : R, ∀ᶠ M in Filter.atTop, MvPowerSeries.coeff n (f M) = a then h.choose
    else 0

/-- The formal planar correlation `C_W(i, j; h)` of the strip of width `W` (open horizontal
boundary, infinite in the vertical direction) between the horizontal sites `i, j` at vertical
separation `h` (Lemma 19.4, tex 4042-4049): the coefficientwise stabilised limit, as `M → ∞`, of
the correlations of the open rectangles `cubAT_rect W M` (stages.md, Section 5). -/
def cubAT_stripCorr (W : ℕ) (i j : Fin W) (h : ℤ) : MvPowerSeries (Fin 3) ℤ :=
  cubAT_stabLim fun M ↦ cubAT_rectCorr W M i j h

/-! ### From `ℚ⟦a, b, c⟧` to `ℚ⟦c⟧⟦b⟧` -/

/-- The embedding `Option Unit ↪ Fin 3` sending `none` to the direction `1` (the activity `b`,
the outer variable) and `some ()` to the direction `2` (the activity `c`, the inner variable). -/
def cubAT_bcEmb : Option Unit ↪ Fin 3 :=
  ⟨fun o ↦ o.elim 1 fun _ ↦ 2, by
    intro x y h
    cases x <;> cases y <;> simp_all⟩

/-- The algebra map `R⟦a, b, c⟧ → R⟦c⟧⟦b⟧` that sets `a = 0` and regroups a series in `b`, `c`
as a series in `b` whose coefficients are series in `c` (convention G3: `b = X 1`, `c = X 2`):
`[b^m c^n] (cubAT_toBC R F) = [a^0 b^m c^n] F` (`cubAT_d_coeff_toBC`). It compares the planar
correlations (in `MvPowerSeries (Fin 3)`) with the transfer-matrix objects over `K⟦b⟧`,
`K = ℚ⟦c⟧`, `c = X` (where `c` is `PowerSeries.C X` in `K⟦b⟧`). -/
def cubAT_toBC (R : Type*) [CommRing R] :
    MvPowerSeries (Fin 3) R →ₐ[R] PowerSeries (PowerSeries R) :=
  (MvPowerSeries.optionEquivLeft Unit R).toAlgHom.comp (MvPowerSeries.killCompl cubAT_bcEmb)

end

end Ising3D
