import Ising.PaperII.Planar.TransferMatrices.Strip

/-!
# Clifford generators, Riccati graph and spin lift: frozen definitions (stage AU)

Definitions of `manuscript/cubic_ising_ams.tex`, Section 19.3 (tex 4149-4386), in the conventions
of stage AT (`CubATDefs.lean`): the space `𝒱_W = (ℚ²)^{⊗W}` is modelled by functions
`Finset (Fin W) → R`, `|S⟩ = Pi.single S 1`, operators are matrices indexed by
`Finset (Fin W)` acting by `mulVec`, the paper's site `i ∈ {1, …, W}` is `i - 1 : Fin W`, and the
edge `e : Fin (W - 1)` joins the sites `e` and `e + 1`.

**Generators** (tex 4161-4210), over any ring `R` (a `ℚ`-algebra for `f_i`, `d_i`):
* `cubAU_string R W i = ∏_{k<i} Z_k` (the Jordan–Wigner string), `cubAU_Ystar R W i = (Y_*)_i`
  with `Y_* = [[0, 1], [-1, 0]]` on the factor `i`;
* `cubAU_alpha R W i = α_i = (∏_{k<i} Z_k) X_i`, `cubAU_chi R W i = χ_i = (∏_{k<i} Z_k) (Y_*)_i`,
  `cubAU_maj R W` the family `(α_1, …, α_W, χ_1, …, χ_W)` indexed by `Fin W ⊕ Fin W`;
* `cubAU_f R W i = (α_i + χ_i)/2`, `cubAU_d R W i = (α_i - χ_i)/2`, and `cubAU_gen R W` the column
  `(f_1, …, f_W, d_1, …, d_W)ᵀ` indexed by `Fin W ⊕ Fin W` (`inl` = annihilators, `inr` =
  creators); `cubAU_Gmat` is the matrix `[[0, I], [I, 0]]` of their anticommutators.

**The ring** `𝒜_W = ℚ[c, c⁻¹, (1 - c²)⁻¹]⟦b_1, …, b_{W-1}⟧` (tex 4152-4156) is
`MvPowerSeries (Fin (W - 1)) cubAU_K0`, where `cubAU_K0` is the `ℚ`-subalgebra of `ℚ(c)` generated
by `c`, `c⁻¹`, `(1 - c²)⁻¹` and `cubAU_c0` is `c` in it. Every construction is made over
`MvPowerSeries (Fin (W - 1)) K` for a general commutative `ℚ`-algebra `K` and `c : K`; the paper's
objects are the instances `K = cubAU_K0`, `c = cubAU_c0`.

**Transfer matrix with edge activities** (tex 4158-4160): `cubAU_p`, `cubAU_q` are the even and odd
parts of `(1 + b_e)^{1/2}` in the variable `b_e`; `cubAU_T K W c = H^{1/2} c^{N_W} H^{1/2}` with
`H = ∏_e (I + b_e X_e X_{e+1})` (`cubAU_H`) and `H^{1/2} = ∏_e (p(b_e) I + q(b_e) X_e X_{e+1})`
(`cubAU_Hhalf`). `cubAU_spec K W` is the specialisation `b_e ↦ b` to `K⟦b⟧`.

**The conjugation matrix** `R` (tex 4211-4237): conjugation by the factor `p I + q X_e X_{e+1}`
acts on the Majorana generators by the hyperbolic rotation `χ_e ↦ C χ_e - S α_{e+1}`,
`α_{e+1} ↦ C α_{e+1} - S χ_e` with `C = (1 - b_e²)^{-1/2}` (`cubAU_ch`), `S = b_e C`
(`cubAU_sh`), and fixes the other generators (`cubAU_rotMaj`); `cubAU_chg`, `cubAU_chgInv`
change between the bases `(α, χ)` and `(f, d)`; `cubAU_edgeMat` is the rotation in the basis
`(f, d)`; `cubAU_RH` the matrix of `H^{1/2}`, `cubAU_RN` that of `c^{N_W}` (`diag(c⁻¹ I, c I)`),
and `cubAU_R = RH · RN · RH` the matrix `R` with `T γ_k T⁻¹ = Σ_l R_{kl} γ_l`. Convention: a matrix
`M` represents the operator `A` on a family `γ` when `A γ_k = (Σ_l M_{kl} γ_l) A`.

**Order and fixed points.** `cubAU_OrdGe k f`: all coefficients of `f` of total degree `< k`
vanish; `cubAU_MOrdGe k A`: the same for every entry of a matrix; `cubAU_Contracting Φ` and
`cubAU_fixPt Φ`: the degree-by-degree recursion (the coefficient of total degree `m` of the fixed
point is read off the `(m+1)`-st iterate at `0`).

**Riccati graph** (Lemma sec:lem:invariant-graph, tex 4239-4289): `cubAU_ricMap c R` is the map of
the degree recursion of the Riccati equation, `cubAU_XiOf c R` its fixed point,
`cubAU_Xi K W c = Ξ`, `cubAU_B K W c = R_aa + Ξ R_da`, `cubAU_theta K W c i = θ_i`,
`cubAU_GammaOf Ξ = (I - Ξ)⁻¹ (I + Ξ)` and `cubAU_Gamma K W c = Γ`.

**Functional calculus** (tex 4300-4306): `cubAU_eval f A` evaluates a power series `f ∈ ℚ⟦x⟧` at a
square matrix `A` over `MvPowerSeries σ K` of positive order, coefficientwise through the finite
truncations of `f`; `cubAU_mexp A = exp A`, `cubAU_mlog G = log G` (expanded at the identity).

**Spin lift and exterior powers** (tex 4300-4386): `cubAU_A0Of L = ¼ Σ_{i,j} L_{ij} χ_i χ_j`,
`cubAU_UOf Γ = exp(-cubAU_A0Of (log Γ))`; `cubAU_L K W c = log Γ`, `cubAU_A0 K W c`,
`cubAU_U K W c = U`; `cubAU_Ttil K W c = U⁻¹ T U`, `cubAU_lam K W c` its vacuum entry (the
eigenvalue `λ_W`), `cubAU_Q K W c = Q_W` (the one-particle block of `U⁻¹ (T/λ) U`), and
`cubAU_compound Q = ⊕_r ∧^r Q`, the matrix of minors in the basis `|S⟩` (rows and columns of a
minor in increasing order).

**Edge factor** (tex 4219-4227): `cubAU_arctanh K = arctanh b`, `cubAU_quarter K = (1 - b²)^{1/4}`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Matrix
open scoped PowerSeries

/-! ### Jordan–Wigner generators -/

section Generators

variable (R : Type*) [Ring R] (W : ℕ)

/-- The Jordan–Wigner string `∏_{k<i} Z_k` (the product of the `Z_k` over the sites `k < i`, in
increasing order; tex 4166-4167). -/
def cubAU_string (i : Fin W) : Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  (((List.finRange W).filter fun k ↦ decide (k < i)).map (cubAT_Z R W)).prod

/-- The operator `(Y_*)_i`: the matrix `Y_* = [[0, 1], [-1, 0]]` on the tensor factor `i` and the
identity on the others (tex 4164-4165). It sends `|T⟩` to `|T \ {i}⟩` if `i ∈ T` and to
`-|T ∪ {i}⟩` if `i ∉ T`. -/
def cubAU_Ystar (i : Fin W) : Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  Matrix.of fun S T ↦ if S = symmDiff T {i} then (if i ∈ T then 1 else -1) else 0

/-- The Clifford generator `α_i = (∏_{k<i} Z_k) X_i` (tex 4166). -/
def cubAU_alpha (i : Fin W) : Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  cubAU_string R W i * cubAT_X R W i

/-- The Clifford generator `χ_i = (∏_{k<i} Z_k) (Y_*)_i` (tex 4167). -/
def cubAU_chi (i : Fin W) : Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  cubAU_string R W i * cubAU_Ystar R W i

/-- The `2W` Clifford (Majorana) generators `(α_1, …, α_W, χ_1, …, χ_W)`, indexed by
`Fin W ⊕ Fin W` (`inl i ↦ α_i`, `inr i ↦ χ_i`). -/
def cubAU_maj : Fin W ⊕ Fin W → Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  Sum.elim (cubAU_alpha R W) (cubAU_chi R W)

/-- The vector `|S⟩` of the standard basis of `𝒱_W`. -/
def cubAU_ket (S : Finset (Fin W)) : Finset (Fin W) → R :=
  Pi.single S 1

/-- The matrix `[[0, I], [I, 0]]` of the scalar anticommutators of `(f_1, …, f_W, d_1, …, d_W)`
(`f_i d_j + d_j f_i = δ_{ij} I`, all others zero; tex 4196-4199). -/
def cubAU_Gmat : Matrix (Fin W ⊕ Fin W) (Fin W ⊕ Fin W) R :=
  Matrix.fromBlocks 0 1 1 0

end Generators

section Fermions

variable (R : Type*) [Ring R] [Algebra ℚ R] (W : ℕ)

/-- The annihilation operator `f_i = (α_i + χ_i)/2` (tex 4191-4194). -/
def cubAU_f (i : Fin W) : Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  (2⁻¹ : ℚ) • (cubAU_alpha R W i + cubAU_chi R W i)

/-- The creation operator `d_i = (α_i - χ_i)/2` (tex 4191-4194). -/
def cubAU_d (i : Fin W) : Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  (2⁻¹ : ℚ) • (cubAU_alpha R W i - cubAU_chi R W i)

/-- The column `(f_1, …, f_W, d_1, …, d_W)ᵀ` of tex 4228-4231, indexed by `Fin W ⊕ Fin W`
(`inl i ↦ f_i`, `inr i ↦ d_i`). -/
def cubAU_gen : Fin W ⊕ Fin W → Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  Sum.elim (cubAU_f R W) (cubAU_d R W)

end Fermions

/-- The linear combination `Σ_l M_{kl} γ_l` of a family `γ` of operators with the `k`-th row of a
coefficient matrix `M`; an operator `A` is represented by `M` on `γ` when
`A γ_k = (Σ_l M_{kl} γ_l) A` for all `k` (the conjugation `A γ_k A⁻¹ = Σ_l M_{kl} γ_l`). -/
def cubAU_lin {R ι N : Type*} [Semiring R] [Fintype ι] (M : Matrix ι ι R) (γ : ι → Matrix N N R)
    (k : ι) : Matrix N N R :=
  ∑ l, M k l • γ l

/-! ### The coefficient ring `ℚ[c, c⁻¹, (1 - c²)⁻¹]` and the specialisation `b_e ↦ b` -/

/-- The ring `ℚ[c, c⁻¹, (1 - c²)⁻¹]`: the `ℚ`-subalgebra of `ℚ(c)` generated by `c`, `c⁻¹` and
`(1 - c²)⁻¹` (tex 4152-4156). The paper's `𝒜_W` is `MvPowerSeries (Fin (W - 1)) cubAU_K0`. -/
def cubAU_K0 : Subalgebra ℚ (RatFunc ℚ) :=
  Algebra.adjoin ℚ {RatFunc.X, RatFunc.X⁻¹, (1 - RatFunc.X ^ 2)⁻¹}

/-- The variable `c` as an element of `ℚ[c, c⁻¹, (1 - c²)⁻¹]`. -/
def cubAU_c0 : cubAU_K0 :=
  ⟨RatFunc.X, Algebra.subset_adjoin (by simp)⟩

/-- The specialisation `b_e ↦ b` of all edge activities, `K⟦b_1, …, b_{W-1}⟧ → K⟦b⟧`
(tex 4157-4158), as the substitution of `X` for every variable. -/
def cubAU_spec (K : Type*) [CommRing K] (W : ℕ) : MvPowerSeries (Fin (W - 1)) K →ₐ[K] K⟦X⟧ :=
  MvPowerSeries.substAlgHom (a := fun _ : Fin (W - 1) ↦ (PowerSeries.X : K⟦X⟧))
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ PowerSeries.constantCoeff_X)

/-! ### The transfer matrix with edge activities -/

section Transfer

variable (K : Type*) [CommRing K] [Algebra ℚ K] (W : ℕ)

/-- `p(b_e)`: the even part of `(1 + b_e)^{1/2}` (`cubAT_sqrtEven`) in the variable `b_e`. -/
def cubAU_p (e : Fin (W - 1)) : MvPowerSeries (Fin (W - 1)) K :=
  PowerSeries.subst (MvPowerSeries.X e) (cubAT_sqrtEven K)

/-- `q(b_e)`: the odd part of `(1 + b_e)^{1/2}` (`cubAT_sqrtOdd`) in the variable `b_e`. -/
def cubAU_q (e : Fin (W - 1)) : MvPowerSeries (Fin (W - 1)) K :=
  PowerSeries.subst (MvPowerSeries.X e) (cubAT_sqrtOdd K)

/-- The row weight with edge activities, `H = ∏_e (I + b_e X_e X_{e+1})` (tex 4158-4160). -/
def cubAU_H : Matrix (Finset (Fin W)) (Finset (Fin W)) (MvPowerSeries (Fin (W - 1)) K) :=
  cubAT_Hgen W fun e ↦ MvPowerSeries.X e

/-- The square root `H^{1/2} = ∏_e (p(b_e) I + q(b_e) X_e X_{e+1})` of `cubAU_H` (each factor is
the binomial square root of `I + b_e X_e X_{e+1}`, since `(X_e X_{e+1})² = I`). -/
def cubAU_Hhalf : Matrix (Finset (Fin W)) (Finset (Fin W)) (MvPowerSeries (Fin (W - 1)) K) :=
  cubAT_HhalfGen W (cubAU_p K W) (cubAU_q K W)

/-- The transfer matrix `T_W = H^{1/2} c^{N_W} H^{1/2}` with the edge activities `b_e`
(eq. sec:eq:transfer with `H_W` replaced by `∏_e (I + b_e X_e X_{e+1})`, tex 4158-4160). -/
def cubAU_T (c : K) : Matrix (Finset (Fin W)) (Finset (Fin W)) (MvPowerSeries (Fin (W - 1)) K) :=
  cubAT_TGen W (cubAU_p K W) (cubAU_q K W) (MvPowerSeries.C c)

end Transfer

/-! ### The conjugation matrix `R` -/

section Conjugation

variable (K : Type*) [CommRing K] [Algebra ℚ K]

/-- `cosh κ = (1 - b²)^{-1/2} = (p(b)² - q(b)²)⁻¹` in `K⟦b⟧`, `κ = arctanh b`
(`p(b)² - q(b)² = (1 + b)^{1/2} (1 - b)^{1/2}`). -/
def cubAU_coshS : K⟦X⟧ :=
  Ring.inverse (cubAT_sqrtEven K ^ 2 - cubAT_sqrtOdd K ^ 2)

/-- `sinh κ = b (1 - b²)^{-1/2}` in `K⟦b⟧`, `κ = arctanh b`. -/
def cubAU_sinhS : K⟦X⟧ :=
  PowerSeries.X * cubAU_coshS K

variable (W : ℕ)

/-- `C_e = (1 - b_e²)^{-1/2}` in the variable `b_e`. -/
def cubAU_ch (e : Fin (W - 1)) : MvPowerSeries (Fin (W - 1)) K :=
  PowerSeries.subst (MvPowerSeries.X e) (cubAU_coshS K)

/-- `S_e = b_e (1 - b_e²)^{-1/2}` in the variable `b_e`. -/
def cubAU_sh (e : Fin (W - 1)) : MvPowerSeries (Fin (W - 1)) K :=
  PowerSeries.subst (MvPowerSeries.X e) (cubAU_sinhS K)

/-- The matrix, on the Majorana generators `(α, χ)`, of the conjugation by the factor
`p(b_e) I + q(b_e) X_e X_{e+1}`: `χ_e ↦ C_e χ_e - S_e α_{e+1}`, `α_{e+1} ↦ C_e α_{e+1} - S_e χ_e`,
the other generators fixed (tex 4215-4227). -/
def cubAU_rotMaj (e : Fin (W - 1)) :
    Matrix (Fin W ⊕ Fin W) (Fin W ⊕ Fin W) (MvPowerSeries (Fin (W - 1)) K) :=
  1 + Matrix.single (Sum.inr (cubAT_edgeL e)) (Sum.inr (cubAT_edgeL e)) (cubAU_ch K W e - 1) +
    Matrix.single (Sum.inl (cubAT_edgeR e)) (Sum.inl (cubAT_edgeR e)) (cubAU_ch K W e - 1) -
    Matrix.single (Sum.inr (cubAT_edgeL e)) (Sum.inl (cubAT_edgeR e)) (cubAU_sh K W e) -
    Matrix.single (Sum.inl (cubAT_edgeR e)) (Sum.inr (cubAT_edgeL e)) (cubAU_sh K W e)

variable {K}

/-- The change of basis `(f, d)ᵀ = chg (α, χ)ᵀ`: `f_i = (α_i + χ_i)/2`, `d_i = (α_i - χ_i)/2`. -/
def cubAU_chg {R : Type*} [Ring R] [Algebra ℚ R] (W : ℕ) :
    Matrix (Fin W ⊕ Fin W) (Fin W ⊕ Fin W) R :=
  Matrix.fromBlocks ((2⁻¹ : ℚ) • 1) ((2⁻¹ : ℚ) • 1) ((2⁻¹ : ℚ) • 1) (-((2⁻¹ : ℚ) • 1))

/-- The inverse change of basis `(α, χ)ᵀ = chgInv (f, d)ᵀ`: `α_i = f_i + d_i`,
`χ_i = f_i - d_i`. -/
def cubAU_chgInv {R : Type*} [Ring R] (W : ℕ) : Matrix (Fin W ⊕ Fin W) (Fin W ⊕ Fin W) R :=
  Matrix.fromBlocks 1 1 1 (-1)

variable (K)

/-- The matrix of the conjugation by `p(b_e) I + q(b_e) X_e X_{e+1}` on the column
`(f_1, …, f_W, d_1, …, d_W)ᵀ`. -/
def cubAU_edgeMat (e : Fin (W - 1)) :
    Matrix (Fin W ⊕ Fin W) (Fin W ⊕ Fin W) (MvPowerSeries (Fin (W - 1)) K) :=
  cubAU_chg W * cubAU_rotMaj K W e * cubAU_chgInv W

/-- The matrix of the conjugation by `H^{1/2} = F_0 F_1 ⋯ F_{W-2}` on `(f, d)ᵀ`: the product of
the factor matrices in the reverse order (the matrix of `A B` is that of `B` times that of `A`). -/
def cubAU_RH : Matrix (Fin W ⊕ Fin W) (Fin W ⊕ Fin W) (MvPowerSeries (Fin (W - 1)) K) :=
  ((List.finRange (W - 1)).map (cubAU_edgeMat K W)).reverse.prod

/-- The matrix `diag(c⁻¹ I, c I)` of the conjugation by `c^{N_W}` on `(f, d)ᵀ`
(`c^{N_W} f_i c^{-N_W} = c⁻¹ f_i`, `c^{N_W} d_i c^{-N_W} = c d_i`, tex 4213-4214). -/
def cubAU_RN (c : K) : Matrix (Fin W ⊕ Fin W) (Fin W ⊕ Fin W) (MvPowerSeries (Fin (W - 1)) K) :=
  Matrix.fromBlocks ((MvPowerSeries.C (Ring.inverse c) : MvPowerSeries (Fin (W - 1)) K) • 1) 0 0
    ((MvPowerSeries.C c : MvPowerSeries (Fin (W - 1)) K) • 1)

/-- The matrix `R` of the conjugation by `T_W` on the column `(f_1, …, f_W, d_1, …, d_W)ᵀ`
(tex 4228-4237): `T_W γ_k T_W⁻¹ = Σ_l R_{kl} γ_l`. Its blocks are `R_aa = R.toBlocks₁₁`,
`R_ad = R.toBlocks₁₂`, `R_da = R.toBlocks₂₁`, `R_dd = R.toBlocks₂₂`. -/
def cubAU_R (c : K) : Matrix (Fin W ⊕ Fin W) (Fin W ⊕ Fin W) (MvPowerSeries (Fin (W - 1)) K) :=
  cubAU_RH K W * cubAU_RN K W c * cubAU_RH K W

end Conjugation

/-! ### Order, contractions and fixed points in several variables -/

section Order

variable {σ K : Type*}

/-- `f` has order at least `k`: all coefficients of total degree `< k` vanish
(`f ∈ 𝔪^k`, `𝔪 = (b_1, …, b_{W-1})`). -/
def cubAU_OrdGe [Semiring K] (k : ℕ) (f : MvPowerSeries σ K) : Prop :=
  ∀ d : σ →₀ ℕ, Finsupp.degree d < k → MvPowerSeries.coeff d f = 0

/-- Every entry of the matrix `A` has order at least `k`. -/
def cubAU_MOrdGe [Semiring K] {m n : Type*} (k : ℕ) (A : Matrix m n (MvPowerSeries σ K)) :
    Prop :=
  ∀ i j, cubAU_OrdGe k (A i j)

/-- The map `Φ` raises the order of differences: if `A - B` has order `≥ k` then `Φ A - Φ B` has
order `≥ k + 1`. -/
def cubAU_Contracting [Ring K] {m n : Type*}
    (Φ : Matrix m n (MvPowerSeries σ K) → Matrix m n (MvPowerSeries σ K)) : Prop :=
  ∀ (k : ℕ) (A B : Matrix m n (MvPowerSeries σ K)), cubAU_MOrdGe k (A - B) →
    cubAU_MOrdGe (k + 1) (Φ A - Φ B)

/-- The fixed point of a contracting map `Φ` (the degree-by-degree recursion): its coefficient
of total degree `m` is that of the `(m+1)`-st iterate of `Φ` at `0`. -/
def cubAU_fixPt [Semiring K] {m n : Type*}
    (Φ : Matrix m n (MvPowerSeries σ K) → Matrix m n (MvPowerSeries σ K)) :
    Matrix m n (MvPowerSeries σ K) :=
  Matrix.of fun i j ↦ fun d ↦ MvPowerSeries.coeff d ((Φ^[Finsupp.degree d + 1] 0) i j)

end Order

/-! ### The Riccati graph `Ξ` and the orthogonal matrix `Γ` -/

section Riccati

variable {σ K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]

/-- The map of the degree recursion of the Riccati equation (eq. sec:eq:Riccati, tex 4249-4262):
`Ξ ↦ (c - c⁻¹)⁻¹ [(R_aa - c⁻¹ I) Ξ + Ξ R_da Ξ - R_ad - Ξ (R_dd - c I)]`. -/
def cubAU_ricMap (c : K) (R : Matrix (ι ⊕ ι) (ι ⊕ ι) (MvPowerSeries σ K))
    (Ξ : Matrix ι ι (MvPowerSeries σ K)) : Matrix ι ι (MvPowerSeries σ K) :=
  (MvPowerSeries.C (Ring.inverse (c - Ring.inverse c)) : MvPowerSeries σ K) •
    ((R.toBlocks₁₁ - (MvPowerSeries.C (Ring.inverse c) : MvPowerSeries σ K) • 1) * Ξ +
      Ξ * R.toBlocks₂₁ * Ξ - R.toBlocks₁₂ -
        Ξ * (R.toBlocks₂₂ - (MvPowerSeries.C c : MvPowerSeries σ K) • 1))

/-- The solution `Ξ` of the Riccati equation `R_ad + Ξ R_dd = R_aa Ξ + Ξ R_da Ξ` built by the
degree recursion (the fixed point of `cubAU_ricMap c R`). -/
def cubAU_XiOf (c : K) (R : Matrix (ι ⊕ ι) (ι ⊕ ι) (MvPowerSeries σ K)) :
    Matrix ι ι (MvPowerSeries σ K) :=
  cubAU_fixPt (cubAU_ricMap c R)

/-- The Cayley transform `Γ = (I - Ξ)⁻¹ (I + Ξ)` (eq. sec:eq:Gamma-Cayley). -/
def cubAU_GammaOf {R : Type*} [CommRing R] (Ξ : Matrix ι ι R) : Matrix ι ι R :=
  (1 - Ξ)⁻¹ * (1 + Ξ)

end Riccati

section Graph

variable (K : Type*) [CommRing K] [Algebra ℚ K] (W : ℕ)

/-- The matrix `Ξ` of Lemma sec:lem:invariant-graph (tex 4239-4245): the row span of `(I, Ξ)` is
invariant under `R`. -/
def cubAU_Xi (c : K) : Matrix (Fin W) (Fin W) (MvPowerSeries (Fin (W - 1)) K) :=
  cubAU_XiOf c (cubAU_R K W c)

/-- The matrix `B = R_aa + Ξ R_da` of the proof of Lemma sec:lem:invariant-graph (tex 4268-4270):
`T_W θ T_W⁻¹ = B θ`. -/
def cubAU_B (c : K) : Matrix (Fin W) (Fin W) (MvPowerSeries (Fin (W - 1)) K) :=
  (cubAU_R K W c).toBlocks₁₁ + cubAU_Xi K W c * (cubAU_R K W c).toBlocks₂₁

/-- The operators `θ_i = f_i + Σ_j Ξ_{ij} d_j` spanning the invariant annihilator subspace
(tex 4267-4268). -/
def cubAU_theta (c : K) (i : Fin W) :
    Matrix (Finset (Fin W)) (Finset (Fin W)) (MvPowerSeries (Fin (W - 1)) K) :=
  cubAU_f (MvPowerSeries (Fin (W - 1)) K) W i +
    ∑ j, cubAU_Xi K W c i j • cubAU_d (MvPowerSeries (Fin (W - 1)) K) W j

/-- The orthogonal matrix `Γ = (I - Ξ)⁻¹ (I + Ξ)` (eq. sec:eq:Gamma-Cayley). -/
def cubAU_Gamma (c : K) : Matrix (Fin W) (Fin W) (MvPowerSeries (Fin (W - 1)) K) :=
  cubAU_GammaOf (cubAU_Xi K W c)

end Graph

/-! ### Functional calculus: `exp` and `log` of matrices of positive order -/

section Calculus

variable {σ K n : Type*} [CommRing K] [Algebra ℚ K] [Fintype n] [DecidableEq n]

/-- The value `f(A)` of a power series `f ∈ ℚ⟦x⟧` at a square matrix `A` over `MvPowerSeries σ K`
whose entries have positive order: the coefficient of total degree `m` is that of the polynomial
`Σ_{k ≤ m} f_k A^k` (the higher powers of `A` have order `> m`); the series is coefficientwise
finite (tex 4304-4306). -/
def cubAU_eval (f : ℚ⟦X⟧) (A : Matrix n n (MvPowerSeries σ K)) : Matrix n n (MvPowerSeries σ K) :=
  Matrix.of fun i j ↦ fun d ↦ MvPowerSeries.coeff d
    ((Polynomial.aeval A (PowerSeries.trunc (Finsupp.degree d + 1) f)) i j)

/-- The exponential `exp A = Σ_k A^k / k!` of a matrix of positive order. -/
def cubAU_mexp (A : Matrix n n (MvPowerSeries σ K)) : Matrix n n (MvPowerSeries σ K) :=
  cubAU_eval (PowerSeries.exp ℚ) A

/-- The logarithm `log G = Σ_{k ≥ 1} (-1)^{k+1} (G - I)^k / k`, expanded at the identity, of a
matrix `G` with `G - I` of positive order (tex 4300). -/
def cubAU_mlog (G : Matrix n n (MvPowerSeries σ K)) : Matrix n n (MvPowerSeries σ K) :=
  cubAU_eval (PowerSeries.log ℚ) (G - 1)

end Calculus

/-! ### The spin lift `U` -/

section Spin

variable {σ K : Type*} [CommRing K] [Algebra ℚ K] {W : ℕ}

/-- The quadratic operator `A = ¼ Σ_{i,j} L_{ij} χ_i χ_j` (tex 4301-4303, 4319-4320). -/
def cubAU_A0Of (L : Matrix (Fin W) (Fin W) (MvPowerSeries σ K)) :
    Matrix (Finset (Fin W)) (Finset (Fin W)) (MvPowerSeries σ K) :=
  (4⁻¹ : ℚ) • ∑ i, ∑ j, L i j • (cubAU_chi (MvPowerSeries σ K) W i *
    cubAU_chi (MvPowerSeries σ K) W j)

/-- The spin lift `U = exp(-¼ Σ_{i,j} L_{ij} χ_i χ_j)`, `L = log Γ` (eq. sec:eq:spin-lift), of an
orthogonal matrix `Γ` with constant term `I`. -/
def cubAU_UOf (Γ : Matrix (Fin W) (Fin W) (MvPowerSeries σ K)) :
    Matrix (Finset (Fin W)) (Finset (Fin W)) (MvPowerSeries σ K) :=
  cubAU_mexp (-cubAU_A0Of (cubAU_mlog Γ))

end Spin

section Lift

variable (K : Type*) [CommRing K] [Algebra ℚ K] (W : ℕ)

/-- `L = log Γ`, expanded at the identity (tex 4300). -/
def cubAU_L (c : K) : Matrix (Fin W) (Fin W) (MvPowerSeries (Fin (W - 1)) K) :=
  cubAU_mlog (cubAU_Gamma K W c)

/-- The operator `A = ¼ Σ_{i,j} L_{ij} χ_i χ_j` of the proof of Lemma sec:lem:exterior. -/
def cubAU_A0 (c : K) :
    Matrix (Finset (Fin W)) (Finset (Fin W)) (MvPowerSeries (Fin (W - 1)) K) :=
  cubAU_A0Of (cubAU_L K W c)

/-- The spin lift `U = exp(-¼ Σ_{i,j} L_{ij} χ_i χ_j)` (eq. sec:eq:spin-lift). -/
def cubAU_U (c : K) :
    Matrix (Finset (Fin W)) (Finset (Fin W)) (MvPowerSeries (Fin (W - 1)) K) :=
  cubAU_UOf (cubAU_Gamma K W c)

/-- The conjugated transfer matrix `T̃ = U⁻¹ T_W U` (tex 4351). -/
def cubAU_Ttil (c : K) :
    Matrix (Finset (Fin W)) (Finset (Fin W)) (MvPowerSeries (Fin (W - 1)) K) :=
  (cubAU_U K W c)⁻¹ * cubAU_T K W c * cubAU_U K W c

/-- The eigenvalue `λ_W` with edge activities: the vacuum matrix entry `⟨∅| T̃ |∅⟩`
(tex 4381-4382). -/
def cubAU_lam (c : K) : MvPowerSeries (Fin (W - 1)) K :=
  cubAU_Ttil K W c ∅ ∅

/-- The matrix `Q_W`: the one-particle block of `U⁻¹ (T_W/λ_W) U`,
`(Q_W)_{kj} = λ_W⁻¹ ⟨{k}| T̃ |{j}⟩` (tex 4356-4359; `T̃ d_j T̃⁻¹ = Σ_k (Q_W)_{kj} d_k` is
`cubAU_Ttil_d`). -/
def cubAU_Q (c : K) : Matrix (Fin W) (Fin W) (MvPowerSeries (Fin (W - 1)) K) :=
  Matrix.of fun k j ↦ Ring.inverse (cubAU_lam K W c) * cubAU_Ttil K W c {k} {j}

end Lift

/-- The direct sum of exterior powers `⊕_{r=0}^{W} ∧^r Q` in the basis `|S⟩`
(`|S⟩ ↔ e_{s_1} ∧ ⋯ ∧ e_{s_r}` for `s_1 < ⋯ < s_r`): the `(S', S)` entry is the minor of `Q` with
rows `S'` and columns `S` (both in increasing order) when `|S'| = |S|`, and `0` otherwise
(eq. sec:eq:exterior-decomposition). -/
def cubAU_compound {R : Type*} [CommRing R] {W : ℕ} (Q : Matrix (Fin W) (Fin W) R) :
    Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  Matrix.of fun S' S ↦ if h : S.card = S'.card then
    (Matrix.of fun a b : Fin S'.card ↦ Q (S'.orderEmbOfFin rfl a) (S.orderEmbOfFin h b)).det
  else 0

/-! ### The edge factor `(I + b X_i X_{i+1})^{1/2} = (1 - b²)^{1/4} exp(κ/2 X_i X_{i+1})` -/

section Arctanh

variable (K : Type*) [CommRing K] [Algebra ℚ K]

/-- The formal odd power series `κ = arctanh b = Σ_{k ≥ 0} b^{2k+1}/(2k+1)` (tex 4219-4221). -/
def cubAU_arctanh : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Odd n then algebraMap ℚ K (n : ℚ)⁻¹ else 0

/-- The formal power series `(1 - b²)^{1/4}` (the binomial series of exponent `1/4` at `-b²`). -/
def cubAU_quarter : K⟦X⟧ :=
  PowerSeries.subst (-(PowerSeries.X ^ 2) : K⟦X⟧) (PowerSeries.binomialSeries K (1 / 4 : ℚ))

end Arctanh

end

end Ising3D
