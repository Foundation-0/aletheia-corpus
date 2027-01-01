import Ising.PaperI.Anisotropic.Transfer.Transfer
import Ising.PaperI.Anisotropic.Transfer.Degree

/-!
# The vacuum eigenvalue equation of the normal form (audit entries RFp1, RFp2)

`manuscript/ising_obstructions_combined.tex`, l.752-778 (proof of Lemma
`aniso:residue-formula`). Let `(𝒜, 𝒜⁻¹, W')` be a resonant normal form of the strip `(Ω, 𝔅)`,
so that `𝒜 T 𝒜⁻¹ ≡ N := C_G D exp W'` modulo degree `> 2m`, `m = 2r - 1`
(`combQA_normal_form_T`; `combQA_normalN`). The resonant states are
`𝓡 = {S : k(S) ∈ rℤ}`; `N` has no entries between `𝓡` and the other states. With
`𝓡' = 𝓡 ∖ {∅}` (`combQA_ResSt`), put `α = N_{∅∅}`, `b = N_{∅,𝓡'}`, `c = N_{𝓡',∅}` and
`M = N_{𝓡'𝓡'}`. For every formal vacuum eigenpair `(λ, ψ)` of the transfer matrix `T` (variables
`c_b = artanh w_b`; it exists, `combQA_exists_eigenpair_c`):

* `combQA_vacuum_equation` (RFp1): `λ ≡ α + b (λ I - M)⁻¹ c` modulo degree `> 2m`, where
  `λ I - M` is invertible; the coefficients of `α, b, c, M` are regular at `ζ`, and the two
  vacuum ends `b, c` vanish below degree `m`.
* `combQA_resolvent_expansion` (RFp2): with `M = D_{𝓡'} + M₁`, `Δ = I - D_{𝓡'}` and
  `E = M₁ - (λ - 1) I`, `(λ I - M)⁻¹ = Σ_ℓ (Δ⁻¹ E)^ℓ Δ⁻¹` modulo every degree.
* `combQA_vacuum_equation_resonant` (RFp2): through degree `2m`,
  `λ = α + Σ_{S ∈ 𝓡'} b_S c_S / (1 - q^{k(S)})`.

The degree count does not presuppose that the coefficients of `λ` are regular, and none of the
three statements uses that `ζ` is a primitive `r`-th root of unity: `ζ` only enters through the
given normal form (`combA_IsNormalForm ζ r Ω 𝔅 A B W`).

Organisation of the proofs (auxiliary declarations `combQA_res_*`):

* the eigenpair of `T` is the image of the formal eigenpair of the library (`bondLam`,
  `bondXi`, variables `w`) under the substitution `w_b ↦ tanh c_b`
  (`combQA_res_hasSubst_tanh`);
* orders of series and of matrices of series (`combQA_res_ordS`, `combQA_res_ord`) and the
  Neumann series of `λ I - M` for a matrix `M` on any finite index set
  (`combQA_res_isUnit_det`, `combQA_res_neumann`);
* the elimination of the components of the eigenvector on `𝓡'` modulo a ring homomorphism
  (`combQA_res_schur`), applied to the quotient modulo degree `> 2m`.
-/

set_option autoImplicit false

open Finset
open scoped Matrix

namespace Ising3D

/-- The normal form `N = C_G D exp W'` of the transfer matrix (truncated at degree `2m`,
`m = 2r - 1`), in the variables `c`. -/
noncomputable def combQA_normalN (r : ℕ) {Ω : Finset Site} (𝔅 : Finset Bond)
    (W : combA_Mat Ω) : combA_Mat Ω :=
  combQA_CGc 𝔅 • (combA_diagD Ω * combA_expTrunc W (2 * (2 * r - 1)))

/-- A state of `𝓡' = 𝓡 ∖ {∅}`: non-empty and resonant with the empty state (`r ∣ k(S)`). -/
def combQA_isRes (r : ℕ) (Ω : Finset Site) (S : combA_State Ω) : Prop :=
  S ≠ combA_vac Ω ∧ combAN_Res r S (combA_vac Ω)

/-- The type of the states of `𝓡'`. -/
abbrev combQA_ResSt (r : ℕ) (Ω : Finset Site) : Type := {S : combA_State Ω // combQA_isRes r Ω S}

open Classical in
/-- The block `M = N_{𝓡'𝓡'}` of a matrix `N`. -/
noncomputable def combQA_blockM (r : ℕ) {Ω : Finset Site} (N : combA_Mat Ω) :
    Matrix (combQA_ResSt r Ω) (combQA_ResSt r Ω) BondSeries := fun S S' ↦ N S.1 S'.1

/-! ### Existence of the vacuum eigenpair -/

/-- The family `b ↦ tanh(c_b)` can be substituted: no constant terms, and every monomial occurs
in finitely many members. -/
theorem combQA_res_hasSubst_tanh :
    MvPowerSeries.HasSubst (fun b : Bond ↦ combQA_tanh b) := by
  refine ⟨fun b ↦ ?_, fun d ↦ ?_⟩
  · rw [(combQA_coeff_tanh b).1]
    exact IsNilpotent.zero
  · refine (d.support.finite_toSet).subset fun b hb ↦ ?_
    have hb' : MvPowerSeries.coeff d (combQA_tanh b) ≠ 0 := hb
    refine Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr fun h0 ↦ hb' ?_)
    have hs0 : PowerSeries.coeff 0 combQA_sinhS = 0 := by
      rw [combQA_sinhS, PowerSeries.coeff_mk]
      simp
    rw [combQA_tanh, combQA_coeff_subst_X, h0]
    split_ifs
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, combQA_tanhS, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hs0, zero_mul]
    · rfl

/-- A formal vacuum eigenpair of the transfer matrix `T` in the variables `c` exists:
`T ψ = λ ψ` with `λ = 1 + O(c)` and `ψ_∅ = 1 + O(c)`. -/
theorem combQA_exists_eigenpair_c (Ω : Finset Site) (𝔅 : Finset Bond) :
    ∃ (lam : BondSeries) (ψ : combA_State Ω → BondSeries),
      MvPowerSeries.constantCoeff lam = 1 ∧
      MvPowerSeries.constantCoeff (ψ (combA_vac Ω)) = 1 ∧
      combQA_Tc Ω 𝔅 *ᵥ ψ = lam • ψ := by
  classical
  have ha := combQA_res_hasSubst_tanh
  have h := isBondEigenpair_bond Ω 𝔅
  obtain ⟨F, hF⟩ : ∃ F : BondSeries →ₐ[RatFunc ℚ] BondSeries,
      F = MvPowerSeries.substAlgHom (R := RatFunc ℚ) ha := ⟨_, rfl⟩
  have hFX : ∀ b : Bond, F (MvPowerSeries.X b) = combQA_tanh b := fun b ↦ by
    rw [hF, MvPowerSeries.substAlgHom_X]
  have hFC : ∀ c : RatFunc ℚ, F (MvPowerSeries.C c) = MvPowerSeries.C c := fun c ↦ by
    rw [hF, MvPowerSeries.coe_substAlgHom]
    exact MvPowerSeries.subst_C c
  have hK : ∀ S' S : combA_State Ω, F (bondKernel 𝔅 S' S) =
      combQA_kernel combQA_tanh Ω 𝔅 S' S *
        MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((S : Finset Site).card / 2)) := by
    intro S' S
    rw [bondKernel, map_mul, hFC]
    congr 1
    simp only [bondSource, bondMonomial, map_sum, map_prod, hFX, combQA_kernel]
  refine ⟨F (bondLam Ω 𝔅), fun S ↦ MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^
    ((S : Finset Site).card / 2)) * F (bondXi Ω 𝔅 S), ?_, ?_, ?_⟩
  · have h1 : bondLam Ω 𝔅 = (bondLam Ω 𝔅 - 1) + 1 := by ring
    rw [h1, map_add, map_one, map_add, map_one, hF, MvPowerSeries.coe_substAlgHom,
      MvPowerSeries.constantCoeff_subst_eq_zero ha (fun b ↦ (combQA_coeff_tanh b).1)
        (by rw [map_sub, h.constantCoeff_lam, map_one, sub_self]), zero_add]
  · show MvPowerSeries.constantCoeff (MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^
      ((∅ : Finset Site).card / 2)) * F (bondXi Ω 𝔅 ∅)) = 1
    rw [h.xi_empty, map_one]
    simp
  · funext S'
    have e := congrArg F (h.eigen S'.1 S'.2)
    rw [map_mul, map_sum] at e
    rw [Pi.smul_apply, smul_eq_mul]
    calc (combQA_Tc Ω 𝔅 *ᵥ fun S ↦ MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^
          ((S : Finset Site).card / 2)) * F (bondXi Ω 𝔅 S)) S'
        = MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((S' : Finset Site).card / 2)) *
          ∑ S : combA_State Ω, F (bondKernel 𝔅 S' S * bondXi Ω 𝔅 S) := by
          show ∑ S : combA_State Ω, combQA_Tc Ω 𝔅 S' S * (MvPowerSeries.C
            ((RatFunc.X : RatFunc ℚ) ^ ((S : Finset Site).card / 2)) * F (bondXi Ω 𝔅 S)) = _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [map_mul, hK, combQA_Tc, combA_diagD, Matrix.diagonal_mul, combQA_PiC]
          ring
      _ = MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((S' : Finset Site).card / 2)) *
          ∑ S ∈ evenStates Ω, F (bondKernel 𝔅 S' S * bondXi Ω 𝔅 S) := by
          rw [Finset.sum_coe_sort (evenStates Ω)
            (fun S ↦ F (bondKernel 𝔅 S' S * bondXi Ω 𝔅 S))]
      _ = _ := by
          rw [← e]
          ring

/-! ### Orders of series and of matrices of series -/

/-- All coefficients of degree `< j` of the series `f` vanish. -/
def combQA_res_ordS (j : ℕ) (f : BondSeries) : Prop :=
  ∀ μ : Bond →₀ ℕ, μ.degree < j → MvPowerSeries.coeff μ f = 0

/-- Orders add under products of series. -/
theorem combQA_res_ordS_mul {i j : ℕ} {f g : BondSeries} (hf : combQA_res_ordS i f)
    (hg : combQA_res_ordS j g) : combQA_res_ordS (i + j) (f * g) := by
  classical
  intro μ hμ
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hd : p.1.degree + p.2.degree = μ.degree := by rw [← map_add, hp]
  by_cases h1 : p.1.degree < i
  · rw [hf p.1 h1, zero_mul]
  · rw [hg p.2 (by omega), mul_zero]

/-- Multiplication on the left by any series does not lower the order. -/
theorem combQA_res_ordS_mul_left (f : BondSeries) {j : ℕ} {g : BondSeries}
    (hg : combQA_res_ordS j g) : combQA_res_ordS j (f * g) := by
  have h := combQA_res_ordS_mul (i := 0) (f := f) (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hg
  rwa [zero_add] at h

/-- Multiplication on the right by any series does not lower the order. -/
theorem combQA_res_ordS_mul_right {j : ℕ} {f : BondSeries} (hf : combQA_res_ordS j f)
    (g : BondSeries) : combQA_res_ordS j (f * g) := by
  rw [mul_comm]
  exact combQA_res_ordS_mul_left g hf

/-- Orders of finite sums of series. -/
theorem combQA_res_ordS_sum {ι : Type*} (s : Finset ι) {j : ℕ} {f : ι → BondSeries}
    (h : ∀ i ∈ s, combQA_res_ordS j (f i)) : combQA_res_ordS j (∑ i ∈ s, f i) := by
  intro μ hμ
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi ↦ h i hi μ hμ

/-- A series without constant term has order `1`. -/
theorem combQA_res_ordS_one {f : BondSeries} (h : MvPowerSeries.constantCoeff f = 0) :
    combQA_res_ordS 1 f := by
  intro μ hμ
  have h0 : μ = 0 := (Finsupp.degree_eq_zero_iff μ).mp (by omega)
  rw [h0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h]

/-- All coefficients of degree `< j` of the entries of the matrix `P` vanish (matrices on
arbitrary index types). -/
def combQA_res_ord {ι κ : Type*} (j : ℕ) (P : Matrix ι κ BondSeries) : Prop :=
  ∀ i k, combQA_res_ordS j (P i k)

/-- Orders add under products of matrices. -/
theorem combQA_res_ord_mul {ι κ τ : Type*} [Fintype κ] {a b : ℕ} {P : Matrix ι κ BondSeries}
    {Q : Matrix κ τ BondSeries} (hP : combQA_res_ord a P) (hQ : combQA_res_ord b Q) :
    combQA_res_ord (a + b) (P * Q) := fun i k ↦ by
  rw [Matrix.mul_apply]
  exact combQA_res_ordS_sum _ fun t _ ↦ combQA_res_ordS_mul (hP i t) (hQ t k)

/-- Multiplication on the left by any matrix does not lower the order. -/
theorem combQA_res_ord_mul_left {ι κ τ : Type*} [Fintype κ] (P : Matrix ι κ BondSeries) {j : ℕ}
    {Q : Matrix κ τ BondSeries} (hQ : combQA_res_ord j Q) : combQA_res_ord j (P * Q) :=
  fun i k ↦ by
  rw [Matrix.mul_apply]
  exact combQA_res_ordS_sum _ fun t _ ↦ combQA_res_ordS_mul_left _ (hQ t k)

/-- Multiplication on the right by any matrix does not lower the order. -/
theorem combQA_res_ord_mul_right {ι κ τ : Type*} [Fintype κ] {j : ℕ}
    {P : Matrix ι κ BondSeries} (hP : combQA_res_ord j P) (Q : Matrix κ τ BondSeries) :
    combQA_res_ord j (P * Q) := fun i k ↦ by
  rw [Matrix.mul_apply]
  exact combQA_res_ordS_sum _ fun t _ ↦ combQA_res_ordS_mul_right (hP i t) _

/-- The `k`-th power of a matrix of order `1` has order `k`. -/
theorem combQA_res_ord_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι BondSeries}
    (h : combQA_res_ord 1 P) (k : ℕ) : combQA_res_ord k (P ^ k) := by
  induction k with
  | zero => exact fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    rw [pow_succ]
    exact combQA_res_ord_mul ih h

/-- The order of `b Q c` for a row `b`, a matrix `Q` and a column `c` is at least the sum of
the three orders. -/
theorem combQA_res_ordS_sandwich {ι : Type*} [Fintype ι] {i j l : ℕ} {b c : ι → BondSeries}
    {Q : Matrix ι ι BondSeries} (hb : ∀ k, combQA_res_ordS i (b k)) (hQ : combQA_res_ord j Q)
    (hc : ∀ k, combQA_res_ordS l (c k)) : combQA_res_ordS (i + j + l) (b ⬝ᵥ (Q *ᵥ c)) := by
  rw [add_assoc]
  exact combQA_res_ordS_sum _ fun k _ ↦ combQA_res_ordS_mul (hb k)
    (combQA_res_ordS_sum _ fun t _ ↦ combQA_res_ordS_mul (hQ k t) (hc t))

/-! ### The Neumann series of `λ I - M` -/

/-- If `M` equals `diag(δ)` at zero activity with `1 - δ_i ≠ 0`, and `λ = 1 + O(c)`, then
`λ I - M` is invertible. -/
theorem combQA_res_isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι BondSeries) (δ : ι → RatFunc ℚ) (hδ : ∀ i, 1 - δ i ≠ 0) {lam : BondSeries}
    (hlam : MvPowerSeries.constantCoeff lam = 1)
    (hMd : ∀ i, MvPowerSeries.constantCoeff (M i i) = δ i)
    (hMo : ∀ i k, i ≠ k → MvPowerSeries.constantCoeff (M i k) = 0) :
    IsUnit (lam • (1 : Matrix ι ι BondSeries) - M).det := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
  have h1 : (MvPowerSeries.constantCoeff).mapMatrix (lam • (1 : Matrix ι ι BondSeries) - M) =
      Matrix.diagonal fun i ↦ 1 - δ i := by
    ext i k
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      map_sub, smul_eq_mul, map_mul, hlam, one_mul]
    by_cases hik : i = k
    · subst hik
      rw [hMd, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, map_one]
    · rw [hMo i k hik, Matrix.one_apply_ne hik, Matrix.diagonal_apply_ne _ hik, map_zero,
        sub_zero]
  rw [h1, Matrix.det_diagonal]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hδ i)

/-- With `Δ = I - diag(δ)` and `E = (M - diag(δ)) - (λ - 1) I`, the matrix `Δ⁻¹ E` has no
constant term. -/
theorem combQA_res_ord_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι BondSeries) (δ : ι → RatFunc ℚ) {lam : BondSeries}
    (hlam : MvPowerSeries.constantCoeff lam = 1)
    (hMd : ∀ i, MvPowerSeries.constantCoeff (M i i) = δ i)
    (hMo : ∀ i k, i ≠ k → MvPowerSeries.constantCoeff (M i k) = 0) :
    combQA_res_ord 1 (Matrix.diagonal (fun i ↦ (MvPowerSeries.C ((1 - δ i)⁻¹) : BondSeries)) *
      (M - Matrix.diagonal (fun i ↦ (MvPowerSeries.C (δ i) : BondSeries)) -
        (lam - 1) • (1 : Matrix ι ι BondSeries))) := by
  intro i k
  rw [Matrix.diagonal_mul]
  refine combQA_res_ordS_mul_left _ (combQA_res_ordS_one ?_)
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, map_sub, map_sub, smul_eq_mul,
    map_mul, map_sub, hlam, map_one, sub_self, zero_mul, sub_zero]
  by_cases hik : i = k
  · subst hik
    rw [hMd, Matrix.diagonal_apply_eq, MvPowerSeries.constantCoeff_C, sub_self]
  · rw [hMo i k hik, Matrix.diagonal_apply_ne _ hik, map_zero, sub_zero]

/-- The Neumann series: with `Δ = I - diag(δ)` and `E = (M - diag(δ)) - (λ - 1) I`, the inverse
of `λ I - M = Δ - E` agrees with `Σ_{ℓ ≤ d} (Δ⁻¹ E)^ℓ Δ⁻¹` modulo degree `> d`. -/
theorem combQA_res_neumann {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι BondSeries) (δ : ι → RatFunc ℚ) (hδ : ∀ i, 1 - δ i ≠ 0) {lam : BondSeries}
    (hlam : MvPowerSeries.constantCoeff lam = 1)
    (hMd : ∀ i, MvPowerSeries.constantCoeff (M i i) = δ i)
    (hMo : ∀ i k, i ≠ k → MvPowerSeries.constantCoeff (M i k) = 0) (d : ℕ) :
    combQA_res_ord (d + 1) ((lam • (1 : Matrix ι ι BondSeries) - M)⁻¹ -
      ∑ ℓ ∈ Finset.range (d + 1),
        (Matrix.diagonal (fun i ↦ (MvPowerSeries.C ((1 - δ i)⁻¹) : BondSeries)) *
          (M - Matrix.diagonal (fun i ↦ (MvPowerSeries.C (δ i) : BondSeries)) -
            (lam - 1) • (1 : Matrix ι ι BondSeries))) ^ ℓ *
        Matrix.diagonal (fun i ↦ (MvPowerSeries.C ((1 - δ i)⁻¹) : BondSeries))) := by
  have hdet := combQA_res_isUnit_det M δ hδ hlam hMd hMo
  have hX := combQA_res_ord_gen M δ hlam hMd hMo
  obtain ⟨Di, hDi⟩ : ∃ Di : Matrix ι ι BondSeries,
      Di = Matrix.diagonal (fun i ↦ (MvPowerSeries.C ((1 - δ i)⁻¹) : BondSeries)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Matrix ι ι BondSeries,
      E = M - Matrix.diagonal (fun i ↦ (MvPowerSeries.C (δ i) : BondSeries)) -
        (lam - 1) • (1 : Matrix ι ι BondSeries) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix ι ι BondSeries,
      P = lam • (1 : Matrix ι ι BondSeries) - M := ⟨_, rfl⟩
  obtain ⟨Dl, hDl⟩ : ∃ Dl : Matrix ι ι BondSeries,
      Dl = Matrix.diagonal (fun i ↦ (MvPowerSeries.C (1 - δ i) : BondSeries)) := ⟨_, rfl⟩
  rw [← hDi, ← hE] at hX
  rw [← hP] at hdet
  rw [← hDi, ← hE, ← hP]
  have hDD : Dl * Di = 1 := by
    rw [hDl, hDi, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [← map_mul, mul_inv_cancel₀ (hδ i), map_one]
  have hPE : P = Dl * (1 - Di * E) := by
    rw [mul_sub, mul_one, ← mul_assoc, hDD, one_mul, hP, hE, hDl]
    refine Matrix.ext fun i k ↦ ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik
      simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, map_sub, map_one]
      ring
    · simp only [Matrix.one_apply_ne hik, Matrix.diagonal_apply_ne _ hik]
      ring
  have hPG : P * ∑ ℓ ∈ Finset.range (d + 1), (Di * E) ^ ℓ * Di =
      1 - Dl * (Di * E) ^ (d + 1) * Di := by
    rw [← Finset.sum_mul, hPE, mul_assoc, ← mul_assoc (1 - Di * E), mul_neg_geom_sum, sub_mul,
      one_mul, mul_sub, hDD, mul_assoc]
  have hdiff : P⁻¹ - ∑ ℓ ∈ Finset.range (d + 1), (Di * E) ^ ℓ * Di =
      P⁻¹ * (Dl * (Di * E) ^ (d + 1) * Di) := by
    have h1 : P⁻¹ * (P * ∑ ℓ ∈ Finset.range (d + 1), (Di * E) ^ ℓ * Di) =
        ∑ ℓ ∈ Finset.range (d + 1), (Di * E) ^ ℓ * Di := by
      rw [← mul_assoc, Matrix.nonsing_inv_mul P hdet, one_mul]
    rw [hPG, mul_sub, mul_one] at h1
    rw [← h1]
    abel
  rw [hdiff]
  exact combQA_res_ord_mul_left _ (combQA_res_ord_mul_right
    (combQA_res_ord_mul_left _ (combQA_res_ord_pow hX (d + 1))) _)

/-- The resonant sum: if the row `b` and the column `c` have order `m`, then through degree
`2m` only the term `ℓ = 0` of the Neumann series contributes to `b (λ I - M)⁻¹ c`, which is
`Σ_i b_i c_i / (1 - δ_i)`. -/
theorem combQA_res_resonant_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι BondSeries) (δ : ι → RatFunc ℚ) (hδ : ∀ i, 1 - δ i ≠ 0) {lam : BondSeries}
    (hlam : MvPowerSeries.constantCoeff lam = 1)
    (hMd : ∀ i, MvPowerSeries.constantCoeff (M i i) = δ i)
    (hMo : ∀ i k, i ≠ k → MvPowerSeries.constantCoeff (M i k) = 0) {m : ℕ}
    {b c : ι → BondSeries} (hb : ∀ i, combQA_res_ordS m (b i))
    (hc : ∀ i, combQA_res_ordS m (c i)) (μ : Bond →₀ ℕ) (hμ : μ.degree ≤ 2 * m) :
    MvPowerSeries.coeff μ (b ⬝ᵥ ((lam • (1 : Matrix ι ι BondSeries) - M)⁻¹ *ᵥ c)) =
      MvPowerSeries.coeff μ (∑ i, b i * c i * MvPowerSeries.C ((1 - δ i)⁻¹)) := by
  have hneu := combQA_res_neumann M δ hδ hlam hMd hMo (2 * m)
  have hX := combQA_res_ord_gen M δ hlam hMd hMo
  obtain ⟨Di, hDi⟩ : ∃ Di : Matrix ι ι BondSeries,
      Di = Matrix.diagonal (fun i ↦ (MvPowerSeries.C ((1 - δ i)⁻¹) : BondSeries)) := ⟨_, rfl⟩
  rw [← hDi] at hneu hX
  obtain ⟨X, hXd⟩ : ∃ X : Matrix ι ι BondSeries,
      X = Di * (M - Matrix.diagonal (fun i ↦ (MvPowerSeries.C (δ i) : BondSeries)) -
        (lam - 1) • (1 : Matrix ι ι BondSeries)) := ⟨_, rfl⟩
  rw [← hXd] at hneu hX
  obtain ⟨Pi, hPi⟩ : ∃ Pi : Matrix ι ι BondSeries,
      Pi = (lam • (1 : Matrix ι ι BondSeries) - M)⁻¹ := ⟨_, rfl⟩
  rw [← hPi] at hneu ⊢
  have h0 : ∀ f : BondSeries, combQA_res_ordS 0 f := fun _ _ h ↦ absurd h (Nat.not_lt_zero _)
  have hdec : b ⬝ᵥ (Pi *ᵥ c) =
      b ⬝ᵥ ((Pi - ∑ ℓ ∈ Finset.range (2 * m + 1), X ^ ℓ * Di) *ᵥ c) +
        ∑ ℓ ∈ Finset.range (2 * m + 1), b ⬝ᵥ ((X ^ ℓ * Di) *ᵥ c) := by
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, ← dotProduct_add, ← Matrix.add_mulVec,
      sub_add_cancel]
  have hfirst := combQA_res_ordS_sandwich (fun i ↦ h0 (b i)) hneu (fun i ↦ h0 (c i)) μ
    (by omega)
  rw [hdec, map_add, hfirst, zero_add, map_sum, Finset.sum_eq_single 0]
  · rw [pow_zero, one_mul, hDi]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Matrix.mulVec_diagonal]
    ring
  · intro ℓ _ hℓ
    exact combQA_res_ordS_sandwich hb (combQA_res_ord_mul_right (combQA_res_ord_pow hX ℓ) Di)
      hc μ (by omega)
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

/-! ### Elimination of the resonant components -/

/-- Schur elimination modulo a ring homomorphism `f`: if `(x₀, v)` satisfies the two rows
`α x₀ + b v ≡ λ x₀` and `c x₀ + M v ≡ λ v` of an eigenvalue equation after applying `f`, with
`λ I - M` invertible and `x₀` a unit, then `λ ≡ α + b (λ I - M)⁻¹ c`. -/
theorem combQA_res_schur {R Q : Type*} [CommRing R] [CommRing Q] (f : R →+* Q) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {α lam x0 : R} {b c v : ι → R} {M : Matrix ι ι R}
    (hdet : IsUnit (lam • (1 : Matrix ι ι R) - M).det) (hx0 : IsUnit x0)
    (h0 : f (α * x0 + b ⬝ᵥ v) = f (lam * x0))
    (h1 : ∀ i, f (c i * x0 + (M *ᵥ v) i) = f (lam * v i)) :
    f lam = f (α + b ⬝ᵥ ((lam • (1 : Matrix ι ι R) - M)⁻¹ *ᵥ c)) := by
  obtain ⟨P, hP⟩ : ∃ P : Matrix ι ι R, P = lam • (1 : Matrix ι ι R) - M := ⟨_, rfl⟩
  rw [← hP] at hdet ⊢
  have hPv : ∀ i, f ((P *ᵥ v) i) = f (c i * x0) := by
    intro i
    have e : (P *ᵥ v) i = lam * v i - (M *ᵥ v) i := by
      rw [hP, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
    rw [e, map_sub, ← h1 i, map_add, add_sub_cancel_right]
  have hv : ∀ i, f (v i) = f ((P⁻¹ *ᵥ c) i) * f x0 := by
    intro i
    have e : v i = (P⁻¹ *ᵥ (P *ᵥ v)) i := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]
    have e2 : (f ∘ (P *ᵥ v)) = fun k ↦ f (c k) * f x0 := funext fun k ↦ by
      rw [Function.comp_apply, hPv k, map_mul]
    rw [e, RingHom.map_mulVec, e2, RingHom.map_mulVec]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc, Function.comp_apply]
  have hbv : f (b ⬝ᵥ v) = f (b ⬝ᵥ (P⁻¹ *ᵥ c)) * f x0 := by
    simp only [dotProduct, map_sum, map_mul, hv, Finset.sum_mul, mul_assoc]
  rw [map_add, map_mul, hbv, ← add_mul, map_mul] at h0
  rw [map_add]
  exact ((hx0.map f).mul_left_inj.mp h0).symm

open Classical in
/-- A sum over all states of terms vanishing at the non-empty states that are not resonant with
the empty state: the term of the empty state plus the sum over `𝓡'`. -/
theorem combQA_res_sum_split {R : Type*} [AddCommMonoid R] (r : ℕ) {Ω : Finset Site}
    (f : combA_State Ω → R)
    (hf : ∀ S, S ≠ combA_vac Ω → ¬ combAN_Res r S (combA_vac Ω) → f S = 0) :
    ∑ S, f S = f (combA_vac Ω) + ∑ S : combQA_ResSt r Ω, f S.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (combA_vac Ω))]
  congr 1
  rw [← Finset.sum_subtype (Finset.univ.filter (combQA_isRes r Ω)) (fun S ↦ by simp) f]
  symm
  refine Finset.sum_subset (fun S hS ↦ ?_) fun S hS hS' ↦ ?_
  · exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hS).2.1, Finset.mem_univ _⟩
  · have hne := (Finset.mem_erase.mp hS).1
    exact hf S hne fun hres ↦ hS' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hres⟩)

/-! ### The entries of the normal form -/

/-- The entries of `N = C_G D exp W'`. -/
theorem combQA_res_normalN_apply (r : ℕ) {Ω : Finset Site} (𝔅 : Finset Bond) (W : combA_Mat Ω)
    (S' S : combA_State Ω) :
    combQA_normalN r 𝔅 W S' S = combQA_CGc 𝔅 *
      (MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((S' : Finset Site).card / 2)) *
        combA_expTrunc W (2 * (2 * r - 1)) S' S) := by
  rw [combQA_normalN, Matrix.smul_apply, smul_eq_mul, combA_diagD, Matrix.diagonal_mul]

/-- The normal form has only resonant entries. -/
theorem combQA_res_normalN_eq_zero {r : ℕ} {Ω : Finset Site} (𝔅 : Finset Bond)
    {W : combA_Mat Ω} (h : combAN_GRC r W) {S' S : combA_State Ω}
    (hn : ¬ combAN_Res r S' S) : combQA_normalN r 𝔅 W S' S = 0 := by
  rw [combQA_res_normalN_apply, combAN_expTrunc_eq_zero h _ hn, mul_zero, mul_zero]

/-- The constant coefficient of `C_G = ∏_b sech c_b` is `1`. -/
theorem combQA_res_constantCoeff_CGc (𝔅 : Finset Bond) :
    MvPowerSeries.constantCoeff (combQA_CGc 𝔅) = 1 := by
  rw [combQA_CGc, map_prod]
  exact Finset.prod_eq_one fun b _ ↦ combQA_constantCoeff_sech b

/-- At zero activity the normal form is `D = diag(q^{k(S)})`. -/
theorem combQA_res_constantCoeff_normalN (r : ℕ) {Ω : Finset Site} (𝔅 : Finset Bond)
    {W : combA_Mat Ω} (h0 : ∀ S' S, MvPowerSeries.constantCoeff (W S' S) = 0)
    (S' S : combA_State Ω) :
    MvPowerSeries.constantCoeff (combQA_normalN r 𝔅 W S' S) =
      if S' = S then (RatFunc.X : RatFunc ℚ) ^ ((S' : Finset Site).card / 2) else 0 := by
  rw [combQA_res_normalN_apply, map_mul, map_mul, combQA_res_constantCoeff_CGc, one_mul,
    MvPowerSeries.constantCoeff_C, combAN_constantCoeff_expTrunc h0]
  split_ifs <;> simp

/-- The coefficients of `sech c_b` are regular at every point (they are rational numbers). -/
theorem combQA_res_reg_sech (z : ℂ) (b : Bond) : seriesRegAt z (combQA_sech b) := by
  have ha : PowerSeries.HasSubst (MvPowerSeries.X b : BondSeries) := PowerSeries.HasSubst.X b
  have h1 : (1 : PowerSeries (RatFunc ℚ)).subst (MvPowerSeries.X b : BondSeries) = 1 := by
    rw [← PowerSeries.coe_substAlgHom ha, map_one]
  have hcs : combQA_sech b * combQA_coshS.subst (MvPowerSeries.X b : BondSeries) = 1 := by
    rw [combQA_sech, ← PowerSeries.subst_mul ha, mul_comm, combQA_cosh_mul_sech, h1]
  have hc0 : MvPowerSeries.constantCoeff
      (combQA_coshS.subst (MvPowerSeries.X b : BondSeries)) = 1 := by
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero (MvPowerSeries.constantCoeff_X b),
      combQA_constantCoeff_coshS, map_one]
  have hreg : seriesRegAt z (combQA_coshS.subst (MvPowerSeries.X b : BondSeries)) := by
    intro μ
    rw [combQA_coeff_subst_X]
    split_ifs
    · rw [combQA_coshS, PowerSeries.coeff_mk]
      split_ifs
      · have e : (((μ b).factorial : RatFunc ℚ))⁻¹ =
            algebraMap ℚ (RatFunc ℚ) (((μ b).factorial : ℚ)⁻¹) := by
          rw [map_inv₀, map_natCast]
        rw [e]
        exact algebraMap_rat_mem_regAt z _
      · exact Subring.zero_mem _
    · exact Subring.zero_mem _
  rw [seriesRegAt_iff_forall_seriesRegBelow] at hreg ⊢
  exact fun k ↦ seriesRegBelow_of_mul_eq hcs hc0 (hreg k) (seriesRegBelow_one z k)

/-- The coefficients of the normal form `N = C_G D exp W'` are regular at `ζ` when those of
`W'` are. -/
theorem combQA_res_reg_normalN {ζ : ℂ} (r : ℕ) {Ω : Finset Site} (𝔅 : Finset Bond)
    {W : combA_Mat Ω} (hW : ∀ S' S, seriesRegAt ζ (W S' S)) (S' S : combA_State Ω) :
    seriesRegAt ζ (combQA_normalN r 𝔅 W S' S) := by
  rw [combQA_res_normalN_apply, combQA_CGc, seriesRegAt_iff_forall_seriesRegBelow]
  intro k
  exact seriesRegBelow_mul (seriesRegBelow_prod _ _ fun b _ ↦
      seriesRegAt_iff_forall_seriesRegBelow.mp (combQA_res_reg_sech ζ b) k)
    (seriesRegBelow_mul (seriesRegBelow_C k (Subring.pow_mem _ (X_mem_regAt ζ) _))
      (seriesRegAt_iff_forall_seriesRegBelow.mp (combAN_reg_expTrunc hW _ S' S) k))

/-- The vacuum ends of the normal form: the entries between the empty state and a state of
`𝓡'` vanish below degree `m = 2r - 1`. -/
theorem combQA_res_ends {r : ℕ} (hr : 1 ≤ r) {Ω : Finset Site} (𝔅 : Finset Bond)
    {W : combA_Mat Ω} (h : combAN_GRC r W) (S : combQA_ResSt r Ω) :
    combQA_res_ordS (2 * r - 1) (combQA_normalN r 𝔅 W (combA_vac Ω) S.1) ∧
      combQA_res_ordS (2 * r - 1) (combQA_normalN r 𝔅 W S.1 (combA_vac Ω)) := by
  have hE : ∀ μ : Bond →₀ ℕ, μ.degree < 2 * r - 1 → _ := fun μ hμ ↦
    (combQA_endpoint_degree_two hr h (2 * (2 * r - 1)) S.2.1 S.2.2 (μ := μ)).1 hμ
  rw [combQA_res_normalN_apply, combQA_res_normalN_apply]
  exact ⟨combQA_res_ordS_mul_left _ (combQA_res_ordS_mul_left _ fun μ hμ ↦ (hE μ hμ).2),
    combQA_res_ordS_mul_left _ (combQA_res_ordS_mul_left _ fun μ hμ ↦ (hE μ hμ).1)⟩

open Classical in
/-- At zero activity the block `M = N_{𝓡'𝓡'}` of the normal form is `diag(q^{k(S)})`. -/
theorem combQA_res_constantCoeff_blockM (r : ℕ) {Ω : Finset Site} (𝔅 : Finset Bond)
    {W : combA_Mat Ω} (h0 : ∀ S' S, MvPowerSeries.constantCoeff (W S' S) = 0) :
    (∀ S : combQA_ResSt r Ω, MvPowerSeries.constantCoeff
        (combQA_blockM r (combQA_normalN r 𝔅 W) S S) =
          (RatFunc.X : RatFunc ℚ) ^ ((S.1 : Finset Site).card / 2)) ∧
      ∀ S S' : combQA_ResSt r Ω, S ≠ S' → MvPowerSeries.constantCoeff
        (combQA_blockM r (combQA_normalN r 𝔅 W) S S') = 0 := by
  constructor
  · intro S
    rw [combQA_blockM, combQA_res_constantCoeff_normalN r 𝔅 h0]
    simp
  · intro S S' hne
    have hne' : S.1 ≠ S'.1 := fun h ↦ hne (Subtype.ext h)
    rw [combQA_blockM, combQA_res_constantCoeff_normalN r 𝔅 h0]
    simp [hne']

/-! ### The main statements -/

open Classical in
/-- **RFp1** (l.752-761). For a resonant normal form `(A, B, W')` of the strip `(Ω, 𝔅)` and a
formal vacuum eigenpair `(λ, ψ)` of the transfer matrix `T`, with `N = C_G D exp W'`,
`α = N_{∅∅}`, `b = N_{∅,𝓡'}`, `c = N_{𝓡',∅}`, `M = N_{𝓡'𝓡'}`: the matrix `λ I - M` is
invertible, `λ ≡ α + b (λ I - M)⁻¹ c` modulo degree `> 2m`, all coefficients of `N` (hence of
`α, b, c, M`) are regular at `ζ`, and the vacuum ends `b_S`, `c_S` vanish below degree
`m = 2r - 1`. -/
theorem combQA_vacuum_equation {ζ : ℂ} {r : ℕ} (hr : 2 ≤ r)
    {Ω : Finset Site} {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) {A B W : combA_Mat Ω}
    (hW : combA_IsNormalForm ζ r Ω 𝔅 A B W) {lam : BondSeries}
    {ψ : combA_State Ω → BondSeries} (hlam : MvPowerSeries.constantCoeff lam = 1)
    (hψ : MvPowerSeries.constantCoeff (ψ (combA_vac Ω)) = 1)
    (heig : combQA_Tc Ω 𝔅 *ᵥ ψ = lam • ψ) :
    IsUnit (lam • (1 : Matrix (combQA_ResSt r Ω) (combQA_ResSt r Ω) BondSeries) -
        combQA_blockM r (combQA_normalN r 𝔅 W)).det ∧
      (∀ μ : Bond →₀ ℕ, μ.degree ≤ 2 * (2 * r - 1) →
        MvPowerSeries.coeff μ lam =
          MvPowerSeries.coeff μ (combQA_normalN r 𝔅 W (combA_vac Ω) (combA_vac Ω) +
            (fun S : combQA_ResSt r Ω ↦ combQA_normalN r 𝔅 W (combA_vac Ω) S.1) ⬝ᵥ
              ((lam • (1 : Matrix (combQA_ResSt r Ω) (combQA_ResSt r Ω) BondSeries) -
                  combQA_blockM r (combQA_normalN r 𝔅 W))⁻¹ *ᵥ
                fun S : combQA_ResSt r Ω ↦ combQA_normalN r 𝔅 W S.1 (combA_vac Ω)))) ∧
      (∀ S' S : combA_State Ω, seriesRegAt ζ (combQA_normalN r 𝔅 W S' S)) ∧
      ∀ S : combQA_ResSt r Ω, ∀ μ : Bond →₀ ℕ, μ.degree < 2 * r - 1 →
        MvPowerSeries.coeff μ (combQA_normalN r 𝔅 W (combA_vac Ω) S.1) = 0 ∧
          MvPowerSeries.coeff μ (combQA_normalN r 𝔅 W S.1 (combA_vac Ω)) = 0 := by
  have hWn : combA_IsResonantNormal ζ r W := hW.2.2.2.2.1
  have hgrc := combAN_grc_of_isResonantNormal hWn
  obtain ⟨hMd, hMo⟩ := combQA_res_constantCoeff_blockM r 𝔅 hWn.noConst
  have hdet := combQA_res_isUnit_det (combQA_blockM r (combQA_normalN r 𝔅 W))
    (fun S : combQA_ResSt r Ω ↦ (RatFunc.X : RatFunc ℚ) ^ ((S.1 : Finset Site).card / 2))
    (fun S ↦ combAN_one_sub_ne_zero S.2.1) hlam hMd hMo
  refine ⟨hdet, ?_, fun S' S ↦ combQA_res_reg_normalN r 𝔅 hWn.regular S' S, fun S μ hμ ↦
    ⟨(combQA_res_ends (by omega) 𝔅 hgrc S).1 μ hμ, (combQA_res_ends (by omega) 𝔅 hgrc S).2 μ hμ⟩⟩
  obtain ⟨N, hN⟩ : ∃ N : combA_Mat Ω, N = combQA_normalN r 𝔅 W := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : combA_State Ω → BondSeries, φ = A *ᵥ ψ := ⟨_, rfl⟩
  rw [← hN] at hdet ⊢
  have h1 : (A * combQA_Tc Ω 𝔅 * B).map (combAN_degMk (2 * (2 * r - 1))) =
      N.map (combAN_degMk (2 * (2 * r - 1))) := by
    rw [hN]
    exact combAN_eqModDeg_iff.mp (combQA_normal_form_T h𝔅 hW)
  have h2 : (N * A).map (combAN_degMk (2 * (2 * r - 1))) =
      (A * combQA_Tc Ω 𝔅).map (combAN_degMk (2 * (2 * r - 1))) := by
    rw [Matrix.map_mul, ← h1, ← Matrix.map_mul, Matrix.mul_assoc (A * combQA_Tc Ω 𝔅) B A,
      hW.2.1, Matrix.mul_one]
  have hrow : ∀ S, combAN_degMk (2 * (2 * r - 1)) ((N *ᵥ φ) S) =
      combAN_degMk (2 * (2 * r - 1)) (lam * φ S) := by
    intro S
    rw [hφ, Matrix.mulVec_mulVec, RingHom.map_mulVec, h2, ← RingHom.map_mulVec,
      ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hsplit : ∀ S' : combA_State Ω, (S' = combA_vac Ω ∨ combAN_Res r S' (combA_vac Ω)) →
      (N *ᵥ φ) S' = N S' (combA_vac Ω) * φ (combA_vac Ω) +
        ∑ S : combQA_ResSt r Ω, N S' S.1 * φ S.1 := by
    intro S' hS'
    refine combQA_res_sum_split r (fun S ↦ N S' S * φ S) fun S hS hres ↦ ?_
    have hn : ¬ combAN_Res r S' S := by
      intro h
      apply hres
      rcases hS' with rfl | hS'
      · exact combAN_res_symm h
      · exact combAN_res_trans (combAN_res_symm h) hS'
    show N S' S * φ S = 0
    rw [hN, combQA_res_normalN_eq_zero 𝔅 hgrc hn, zero_mul]
  have hx0 : IsUnit (φ (combA_vac Ω)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hφ, combAN_constantCoeff_mulVec hW.2.2.1, hψ]
    exact isUnit_one
  refine combAN_degMk_eq_iff.mp (combQA_res_schur (combAN_degMk (2 * (2 * r - 1)))
    (x0 := φ (combA_vac Ω)) (v := fun S : combQA_ResSt r Ω ↦ φ S.1) hdet hx0 ?_ fun S' ↦ ?_)
  · rw [← hrow, hsplit _ (Or.inl rfl)]
    rfl
  · rw [← hrow, hsplit _ (Or.inr S'.2.2)]
    rfl

open Classical in
/-- **RFp2** (l.762-772), the formal resolvent expansion. For a matrix `M` on `𝓡'` equal to
`D_{𝓡'} = diag(q^{k(S)})` at zero activity and a series `λ = 1 + O(c)`, put `Δ = I - D_{𝓡'}` and
`E = (M - D_{𝓡'}) - (λ - 1) I`; then `(λ I - M)⁻¹ = Σ_{ℓ ≥ 0} (Δ⁻¹ E)^ℓ Δ⁻¹`: the coefficients of
degree `≤ d` are those of the partial sum over `ℓ ≤ d` (the term `ℓ` has order at least `ℓ`). -/
theorem combQA_resolvent_expansion (r : ℕ) {Ω : Finset Site}
    (M : Matrix (combQA_ResSt r Ω) (combQA_ResSt r Ω) BondSeries) {lam : BondSeries}
    (hlam : MvPowerSeries.constantCoeff lam = 1)
    (hM : ∀ S S' : combQA_ResSt r Ω, MvPowerSeries.constantCoeff (M S S') =
      if S = S' then (RatFunc.X : RatFunc ℚ) ^ ((S.1 : Finset Site).card / 2) else 0)
    (d : ℕ) (S S' : combQA_ResSt r Ω) (μ : Bond →₀ ℕ) (hμ : μ.degree ≤ d) :
    MvPowerSeries.coeff μ
        ((lam • (1 : Matrix (combQA_ResSt r Ω) (combQA_ResSt r Ω) BondSeries) - M)⁻¹ S S') =
      MvPowerSeries.coeff μ ((∑ ℓ ∈ Finset.range (d + 1),
        (Matrix.diagonal (fun T : combQA_ResSt r Ω ↦ (MvPowerSeries.C
            ((1 - (RatFunc.X : RatFunc ℚ) ^ ((T.1 : Finset Site).card / 2))⁻¹) : BondSeries)) *
          (M - Matrix.diagonal (fun T : combQA_ResSt r Ω ↦ (MvPowerSeries.C
              ((RatFunc.X : RatFunc ℚ) ^ ((T.1 : Finset Site).card / 2)) : BondSeries)) -
            (lam - 1) • (1 : Matrix (combQA_ResSt r Ω) (combQA_ResSt r Ω) BondSeries))) ^ ℓ *
        Matrix.diagonal (fun T : combQA_ResSt r Ω ↦ (MvPowerSeries.C
            ((1 - (RatFunc.X : RatFunc ℚ) ^ ((T.1 : Finset Site).card / 2))⁻¹) : BondSeries)))
        S S') := by
  have h := combQA_res_neumann M
    (fun T : combQA_ResSt r Ω ↦ (RatFunc.X : RatFunc ℚ) ^ ((T.1 : Finset Site).card / 2))
    (fun T ↦ combAN_one_sub_ne_zero T.2.1) hlam (fun T ↦ by simpa using hM T T)
    (fun T T' hne ↦ by simpa [hne] using hM T T') d S S' μ (by omega)
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h
  exact h

open Classical in
/-- **RFp2** (l.773-778). Through degree `2m`, `m = 2r - 1`, the vacuum eigenvalue is
`λ = α + Σ_{S ∈ 𝓡'} b_S c_S / (1 - q^{k(S)})`: in the resolvent expansion every term with
`ℓ ≥ 1` has degree at least `2m + ℓ` once the two ends are included. -/
theorem combQA_vacuum_equation_resonant {ζ : ℂ} {r : ℕ} (hr : 2 ≤ r)
    {Ω : Finset Site} {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω)
    {A B W : combA_Mat Ω} (hW : combA_IsNormalForm ζ r Ω 𝔅 A B W) {lam : BondSeries}
    {ψ : combA_State Ω → BondSeries} (hlam : MvPowerSeries.constantCoeff lam = 1)
    (hψ : MvPowerSeries.constantCoeff (ψ (combA_vac Ω)) = 1)
    (heig : combQA_Tc Ω 𝔅 *ᵥ ψ = lam • ψ) (μ : Bond →₀ ℕ)
    (hμ : μ.degree ≤ 2 * (2 * r - 1)) :
    MvPowerSeries.coeff μ lam =
      MvPowerSeries.coeff μ (combQA_normalN r 𝔅 W (combA_vac Ω) (combA_vac Ω) +
        ∑ S : combQA_ResSt r Ω,
          combQA_normalN r 𝔅 W (combA_vac Ω) S.1 * combQA_normalN r 𝔅 W S.1 (combA_vac Ω) *
            MvPowerSeries.C
              ((1 - (RatFunc.X : RatFunc ℚ) ^ ((S.1 : Finset Site).card / 2))⁻¹)) := by
  have hWn : combA_IsResonantNormal ζ r W := hW.2.2.2.2.1
  have hgrc := combAN_grc_of_isResonantNormal hWn
  obtain ⟨hMd, hMo⟩ := combQA_res_constantCoeff_blockM r 𝔅 hWn.noConst
  have h1 := (combQA_vacuum_equation hr h𝔅 hW hlam hψ heig).2.1 μ hμ
  have h2 := combQA_res_resonant_sum (combQA_blockM r (combQA_normalN r 𝔅 W))
    (fun S : combQA_ResSt r Ω ↦ (RatFunc.X : RatFunc ℚ) ^ ((S.1 : Finset Site).card / 2))
    (fun S ↦ combAN_one_sub_ne_zero S.2.1) hlam hMd hMo
    (fun S ↦ (combQA_res_ends (by omega) 𝔅 hgrc S).1)
    (fun S ↦ (combQA_res_ends (by omega) 𝔅 hgrc S).2) μ hμ
  rw [h1, map_add, map_add, h2]

end Ising3D
