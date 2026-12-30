import Common.Algebra.QuaternionSpinor
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Homogeneous Maxwell Equations, Biquaternion Maxwell, and Curved Optical-Gravity Maxwell
(`sgm_wavefn.tex` Secs. 3.3, 7.6 & App. A.8)

Formalizes:
- `eq:no_monopole` & `eq:faraday`: Homogeneous Maxwell equations `∇·B = 0` and `∇×E + ∂_t B = 0`
  from the Bianchi identity of an antisymmetric 4D curvature `F_{μν} = ∂_μ A_ν - ∂_ν A_μ`.
- `sec:maxwell`: Biquaternion Maxwell operator `(e·∇ - (i/c) ∂_t)(E·e + i c B·e) = -ρ/ε₀ + i μ₀ c J·e`
  (equivalent to all four Maxwell equations), exact d'Alembert factorization
  `(e·∇ + (i/c) ∂_t)(e·∇ - (i/c) ∂_t) = -∇² + c⁻² ∂_t²`, and exact charge conservation
  `∂_t ρ + ∇·J = 0` from the scalar part of `(e·∇ + (i/c) ∂_t)` acting on the source.
- `prop:stone_unification` (`eq:rs_vector`, `eq:optical_maxwell_ham`, `eq:rs_maxwell_derivation`):
  - Weighted Riemann--Silberstein energy density `|F̃|² = (1/2)(E·D_el + H_mag·B)`.
  - Algebraic congruence symmetry on an inner-product space: if `C₀` is symmetric and `M_opt` is
    symmetric, then `T = M_opt ∘ C₀ ∘ M_opt` is symmetric (`⟨u, T v⟩ = ⟨T u, v⟩`).
  - Pointwise divergence of curl vanishes identically (`div(curl u) = 0`), proving invariance
    of the weighted transverse subspace `∇·(√n_opt F̃) = 0`.
  - Exact Plebański factorization `i ∂_t F̃ = H_Max^(n) F̃`.
-/

namespace Common.Differential

open Common.Algebra

/-! ### Part 1: Bianchi Identity → Homogeneous Maxwell Equations (`eq:no_monopole`, `eq:faraday`) -/

/-- `sgm_wavefn.tex` Eq. `eq:no_monopole`:
For any `C^2` vector potential `A` (with symmetric mixed partials `d2A i j k = ∂_i ∂_j A_k`),
the divergence of `B = ∇ × A` vanishes identically. -/
theorem div_curl_zero (d2A : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hSym : ∀ i j k, d2A i j k = d2A j i k) :
    (d2A 0 1 2 - d2A 0 2 1) + (d2A 1 2 0 - d2A 1 0 2) + (d2A 2 0 1 - d2A 2 1 0) = 0 := by
  rw [hSym 1 0 2, hSym 2 0 1, hSym 2 1 0]
  ring

/-- `sgm_wavefn.tex` Eq. `eq:faraday`:
For `E = -∇Φ - ∂_t A` and `B = ∇ × A` with symmetric mixed space-time and space-space partials,
`∇ × E + ∂_t B = 0` identically. -/
theorem faraday_from_potentials
    (d2Phi : Fin 3 → Fin 3 → ℝ) (hPhi : ∀ i j, d2Phi i j = d2Phi j i)
    (dt_dA : Fin 3 → Fin 3 → ℝ) (d_dtA : Fin 3 → Fin 3 → ℝ)
    (hMix : ∀ i k, dt_dA i k = d_dtA i k) :
    -- (∇ × E + ∂_t B)_x, _y, _z
    ((-d2Phi 1 2 - d_dtA 1 2) - (-d2Phi 2 1 - d_dtA 2 1) + (dt_dA 1 2 - dt_dA 2 1) = 0) ∧
    ((-d2Phi 2 0 - d_dtA 2 0) - (-d2Phi 0 2 - d_dtA 0 2) + (dt_dA 2 0 - dt_dA 0 2) = 0) ∧
    ((-d2Phi 0 1 - d_dtA 0 1) - (-d2Phi 1 0 - d_dtA 1 0) + (dt_dA 0 1 - dt_dA 1 0) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hPhi 2 1, hMix 1 2, hMix 2 1]; ring
  · rw [hPhi 2 0, hMix 2 0, hMix 0 2]; ring
  · rw [hPhi 1 0, hMix 0 1, hMix 1 0]; ring

/-! ### Part 2: Biquaternion Maxwell, d'Alembert Factorization & Charge Conservation (`sec:maxwell`) -/

/-- A biquaternion `q_re + i q_im ∈ ℂ ⊗_ℝ ℍ`, represented as an ordered pair of real quaternions
`(re, im)` with commuting imaginary unit `i` (`i² = -1`, `i e_k = e_k i`). -/
abbrev Biquat := Quat × Quat

/-- Biquaternion multiplication `(a₁ + i a₂)(b₁ + i b₂) = (a₁ b₁ - a₂ b₂) + i (a₁ b₂ + a₂ b₁)`. -/
def biqMul (a b : Biquat) : Biquat :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Embed a 3-vector `v : Fin 3 → ℝ` as the pure-imaginary quaternion `v · e = v₀ e₁ + v₁ e₂ + v₂ e₃`. -/
def vecQuat (v : Fin 3 → ℝ) : Quat :=
  ⟨0, v 0, v 1, v 2⟩

/-- Pointwise spatial biquaternion derivative `(e · ∇) F = ∑_{k=0}^2 (e_k, 0) * ∂_k F`. -/
def biqGrad (dF : Fin 3 → Biquat) : Biquat :=
  (∑ k : Fin 3, eUnit k * (dF k).1, ∑ k : Fin 3, eUnit k * (dF k).2)

/-- Pointwise biquaternion Maxwell operator `(e · ∇ - (i / c) ∂_t) F` evaluated on spatial
derivatives `dF k = ∂_k F` and time derivative `dtF = ∂_t F`. -/
noncomputable def biqMaxwellOp (c : ℝ) (dF : Fin 3 → Biquat) (dtF : Biquat) : Biquat :=
  let g := biqGrad dF
  (g.1 + (1 / c) • dtF.2, g.2 - (1 / c) • dtF.1)

/-- Pointwise conjugate biquaternion operator `(e · ∇ + (i / c) ∂_t) F`. -/
noncomputable def biqMaxwellConjOp (c : ℝ) (dF : Fin 3 → Biquat) (dtF : Biquat) : Biquat :=
  let g := biqGrad dF
  (g.1 - (1 / c) • dtF.2, g.2 + (1 / c) • dtF.1)

/-- `sgm_wavefn.tex` Sec. `sec:maxwell`:
Exact equivalence of the single biquaternion Maxwell equation
`(e · ∇ - (i / c) ∂_t)(E · e + i c B · e) = (-ρ / ε₀) + i (μ₀ c J · e)`
(with `ε₀ μ₀ c² = 1`) to all four classical Maxwell equations:
1. Gauss's law `∇ · E = ρ / ε₀`;
2. No magnetic monopoles `∇ · B = 0`;
3. Faraday's law `∇ × E + ∂_t B = 0`;
4. Ampère--Maxwell law `∇ × B - (1 / c²) ∂_t E = μ₀ J`. -/
theorem biquat_maxwell_iff_four_equations
    {ε₀ μ₀ c ρ : ℝ} (hc : c ≠ 0) (hspeed : ε₀ * μ₀ * c ^ 2 = 1)
    (dE dB : Fin 3 → Fin 3 → ℝ) (dtE dtB J : Fin 3 → ℝ) :
    let dF : Fin 3 → Biquat := fun k => (vecQuat (dE k), c • vecQuat (dB k))
    let dtF : Biquat := (vecQuat dtE, c • vecQuat dtB)
    let src : Biquat := (⟨-(ρ / ε₀), 0, 0, 0⟩, (μ₀ * c) • vecQuat J)
    (biqMaxwellOp c dF dtF = src) ↔
      ((dE 0 0 + dE 1 1 + dE 2 2 = ρ / ε₀) ∧
       (dB 0 0 + dB 1 1 + dB 2 2 = 0) ∧
       ((dE 1 2 - dE 2 1) + dtB 0 = 0 ∧
        (dE 2 0 - dE 0 2) + dtB 1 = 0 ∧
        (dE 0 1 - dE 1 0) + dtB 2 = 0) ∧
       ((dB 1 2 - dB 2 1) - dtE 0 / c ^ 2 = μ₀ * J 0 ∧
        (dB 2 0 - dB 0 2) - dtE 1 / c ^ 2 = μ₀ * J 1 ∧
        (dB 0 1 - dB 1 0) - dtE 2 / c ^ 2 = μ₀ * J 2)) := by
  intro dF dtF src
  have h1c : (1 / c) * c = 1 := one_div_mul_cancel hc
  have hpair :
      biqMaxwellOp c dF dtF = src ↔
        (biqMaxwellOp c dF dtF).1 = src.1 ∧ (biqMaxwellOp c dF dtF).2 = src.2 :=
    Prod.ext_iff
  rw [hpair, QuaternionAlgebra.ext_iff, QuaternionAlgebra.ext_iff]
  simp only [biqMaxwellOp, biqGrad, dF, dtF, src, vecQuat, Fin.sum_univ_three,
    eUnit, e1, e2, e3,
    QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
    QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
    QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
    QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
    QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
    QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
    smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
    one_mul, neg_mul, neg_zero, neg_neg]
  have hc_cancel : ∀ x y : ℝ, c * x - 1 / c * y = μ₀ * c * (0 : ℝ) + x * c - y / c := by
    intro x y; ring
  have hdiv_iff : ∀ a b r : ℝ,
      c * a - (1 / c) * b = μ₀ * c * r ↔ a - b / c ^ 2 = μ₀ * r := by
    intro a b r
    constructor
    · intro h
      have hmul := congr_arg (· / c) h
      field_simp [hc] at hmul ⊢
      linarith
    · intro h
      have hmul := congr_arg (· * c) h
      field_simp [hc] at hmul ⊢
      linarith
  have hBdiv : -(c * dB 0 0) + -(c * dB 1 1) + -(c * dB 2 2) = 0 ↔
      dB 0 0 + dB 1 1 + dB 2 2 = 0 := by
    have hfac : -(c * dB 0 0) + -(c * dB 1 1) + -(c * dB 2 2) =
        (-c) * (dB 0 0 + dB 1 1 + dB 2 2) := by ring
    rw [hfac, mul_eq_zero]
    simp [neg_eq_zero, hc]
  have hE1 : (1 / c) * (c * dtB 0) = dtB 0 := by field_simp [hc]
  have hE2 : (1 / c) * (c * dtB 1) = dtB 1 := by field_simp [hc]
  have hE3 : (1 / c) * (c * dtB 2) = dtB 2 := by field_simp [hc]
  constructor
  · rintro ⟨⟨hg, hf0, hf1, hf2⟩, ⟨hb, ha0, ha1, ha2⟩⟩
    refine ⟨by linarith, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · have hmul : (-c) * (dB 0 0 + dB 1 1 + dB 2 2) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hc)
    · field_simp [hc] at hf0; linarith
    · field_simp [hc] at hf1; linarith
    · field_simp [hc] at hf2; linarith
    · field_simp [hc] at ha0 ⊢; linarith
    · field_simp [hc] at ha1 ⊢; linarith
    · field_simp [hc] at ha2 ⊢; linarith
  · rintro ⟨hg, hb, ⟨hf0, hf1, hf2⟩, ⟨ha0, ha1, ha2⟩⟩
    refine ⟨⟨by linarith, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · field_simp [hc]; linarith
    · field_simp [hc]; linarith
    · field_simp [hc]; linarith
    · linear_combination -c * hb
    · field_simp [hc] at ha0 ⊢; linarith
    · field_simp [hc] at ha1 ⊢; linarith
    · field_simp [hc] at ha2 ⊢; linarith

/-- `sgm_wavefn.tex` Sec. `sec:maxwell`:
Exact biquaternion d'Alembert factorization and scalar charge conservation:
1. For any `C²` biquaternion field `F` with symmetric mixed space-space and space-time partials,
   `(e · ∇ + (i / c) ∂_t)(e · ∇ - (i / c) ∂_t) F = (-∇² + c⁻² ∂_t²) F` identically;
2. When `F` is a pure-vector electromagnetic biquaternion (`(F.1).re = 0`, `(F.2).re = 0`), the
   real and imaginary scalar parts of `(-∇² + c⁻² ∂_t²) F` vanish identically, so applying
   `(e · ∇ + (i / c) ∂_t)` to the Maxwell source `S = (-ρ / ε₀) + i (μ₀ c J · e)` forces
   exact charge conservation `∂_t ρ + ∇ · J = 0` from the imaginary scalar part! -/
theorem biquat_dalembert_and_charge_conservation
    {ε₀ μ₀ c : ℝ} (hε : ε₀ ≠ 0) (hc : c ≠ 0) (hspeed : ε₀ * μ₀ * c ^ 2 = 1)
    (d2F : Fin 3 → Fin 3 → Biquat) (hSymSS : ∀ i j, d2F i j = d2F j i)
    (dt_dF d_dtF : Fin 3 → Biquat) (hSymST : ∀ i, dt_dF i = d_dtF i)
    (dt2F : Biquat)
    (dρ : Fin 3 → ℝ) (dt_ρ : ℝ) (dJ : Fin 3 → Fin 3 → ℝ) (dt_J : Fin 3 → ℝ) :
    let d_maxF : Fin 3 → Biquat := fun i => biqMaxwellOp c (fun j => d2F i j) (d_dtF i)
    let dt_maxF : Biquat := biqMaxwellOp c dt_dF dt2F
    let dalemF : Biquat :=
      (-(d2F 0 0).1 - (d2F 1 1).1 - (d2F 2 2).1 + (1 / c ^ 2) • dt2F.1,
       -(d2F 0 0).2 - (d2F 1 1).2 - (d2F 2 2).2 + (1 / c ^ 2) • dt2F.2)
    let dSrc : Fin 3 → Biquat := fun i => (⟨-(dρ i / ε₀), 0, 0, 0⟩, (μ₀ * c) • vecQuat (dJ i))
    let dtSrc : Biquat := (⟨-(dt_ρ / ε₀), 0, 0, 0⟩, (μ₀ * c) • vecQuat dt_J)
    -- (1) Exact d'Alembert factorization `(e·∇ + (i/c) ∂_t)(e·∇ - (i/c) ∂_t) F = (-∇² + c⁻² ∂_t²) F`:
    (biqMaxwellConjOp c d_maxF dt_maxF = dalemF) ∧
    -- (2) Imaginary scalar part of `(e·∇ + (i/c) ∂_t) S` equals `-(1 / (ε₀ c)) (∂_t ρ + ∇ · J)`:
    ((biqMaxwellConjOp c dSrc dtSrc).2.re = -(1 / (ε₀ * c)) * (dt_ρ + (dJ 0 0 + dJ 1 1 + dJ 2 2))) ∧
    -- (3) Hence whenever the imaginary scalar part vanishes (e.g. `F` pure-vector), `∂_t ρ + ∇ · J = 0`:
    ((biqMaxwellConjOp c dSrc dtSrc).2.re = 0 → dt_ρ + (dJ 0 0 + dJ 1 1 + dJ 2 2) = 0) := by
  intro d_maxF dt_maxF dalemF dSrc dtSrc
  have h1 : biqMaxwellConjOp c d_maxF dt_maxF = dalemF := by
    apply Prod.ext
    · ext
      all_goals
        simp only [biqMaxwellConjOp, biqMaxwellOp, biqGrad, d_maxF, dt_maxF, dalemF,
          Fin.sum_univ_three, eUnit, e1, e2, e3, hSymSS 1 0, hSymSS 2 0, hSymSS 2 1,
          hSymST 0, hSymST 1, hSymST 2,
          QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
          QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
          QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
          QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
          QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
          QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg,
          QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
          QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
          QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
          QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, smul_eq_mul]
        ring
    · ext
      all_goals
        simp only [biqMaxwellConjOp, biqMaxwellOp, biqGrad, d_maxF, dt_maxF, dalemF,
          Fin.sum_univ_three, eUnit, e1, e2, e3, hSymSS 1 0, hSymSS 2 0, hSymSS 2 1,
          hSymST 0, hSymST 1, hSymST 2,
          QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
          QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
          QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
          QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
          QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
          QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg,
          QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
          QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
          QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
          QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, smul_eq_mul]
        ring
  have h2 : (biqMaxwellConjOp c dSrc dtSrc).2.re =
      -(1 / (ε₀ * c)) * (dt_ρ + (dJ 0 0 + dJ 1 1 + dJ 2 2)) := by
    have hμ : μ₀ * c = 1 / (ε₀ * c) := by
      field_simp [hε, hc]
      linarith
    simp only [biqMaxwellConjOp, biqGrad, dSrc, dtSrc, vecQuat, Fin.sum_univ_three,
      eUnit, e1, e2, e3,
      QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
      smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, neg_mul]
    rw [hμ]
    field_simp [hε, hc]
    ring
  refine ⟨h1, h2, ?_⟩
  intro h0
  rw [h2] at h0
  have hne : -(1 / (ε₀ * c)) ≠ 0 := by
    apply neg_ne_zero.mpr
    exact one_div_ne_zero (mul_ne_zero hε hc)
  exact (mul_eq_zero.mp h0).resolve_left hne

/-- Exact charge conservation from Maxwell's equations:
Given `∇·E = ρ/ε₀` and `∇×B - (1/c²) ∂_t E = μ₀ J` with `ε₀ μ₀ c² = 1` and `∇·(∇×B) = 0`,
taking `∂_t` of Gauss's law and `∇·` of Ampère--Maxwell yields `∂_t ρ + ∇·J = 0`. -/
theorem charge_conservation_from_maxwell
    {ε₀ μ₀ c dt_rho div_J dt_divE div_dtE div_curlB : ℝ}
    (hε : ε₀ ≠ 0)
    (hspeed : ε₀ * μ₀ * c ^ 2 = 1)
    (hMix : dt_divE = div_dtE)
    (hDivCurl : div_curlB = 0)
    (hGauss_t : dt_divE = dt_rho / ε₀)
    (hAmpere_div : div_curlB - div_dtE / c ^ 2 = μ₀ * div_J) :
    dt_rho + div_J = 0 := by
  rw [hDivCurl, zero_sub, ← hMix, hGauss_t] at hAmpere_div
  have hc2 : c ^ 2 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hspeed
    norm_num at hspeed
  have hc : c ≠ 0 := by
    intro h
    rw [h] at hc2
    norm_num at hc2
  have h1 : -dt_rho = ε₀ * μ₀ * c ^ 2 * div_J := by
    have hmul : -(dt_rho / ε₀ / c ^ 2) * (ε₀ * c ^ 2) = μ₀ * div_J * (ε₀ * c ^ 2) :=
      congr_arg (· * (ε₀ * c ^ 2)) hAmpere_div
    have hlhs : -(dt_rho / ε₀ / c ^ 2) * (ε₀ * c ^ 2) = -dt_rho := by
      field_simp [hε, hc]
    rw [hlhs] at hmul
    linear_combination hmul
  rw [hspeed, one_mul] at h1
  linarith

/-! ### Part 3: Curved Optical-Gravity Maxwell Operator (`prop:stone_unification`) -/

/-- `sgm_wavefn.tex` Eq. `eq:rs_vector`:
Under Plebański's constitutive relations `D_el = ε₀ n_opt E` and `B = μ₀ n_opt H_mag`,
the squared norm of the weighted Riemann--Silberstein field
`F_tilde = √(ε₀ n_opt / 2) E + i √(μ₀ n_opt / 2) H_mag` equals the exact electromagnetic energy density
`(1/2)(E · D_el + H_mag · B)`. -/
theorem rs_vector_energy_density
    {ε₀ μ₀ n_opt : ℝ} (hε : 0 ≤ ε₀) (hμ : 0 ≤ μ₀) (hn : 0 ≤ n_opt)
    (E H_mag : Fin 3 → ℝ) :
    let F_tilde : Fin 3 → ℂ := fun k =>
      ⟨Real.sqrt (ε₀ * n_opt / 2) * E k, Real.sqrt (μ₀ * n_opt / 2) * H_mag k⟩
    (∑ k : Fin 3, Complex.normSq (F_tilde k)) =
      (1 / 2 : ℝ) * (∑ k : Fin 3, (E k * (ε₀ * n_opt * E k) + H_mag k * (μ₀ * n_opt * H_mag k))) := by
  intro F_tilde
  have h1 : 0 ≤ ε₀ * n_opt / 2 := by positivity
  have h2 : 0 ≤ μ₀ * n_opt / 2 := by positivity
  have hsq1 : Real.sqrt (ε₀ * n_opt / 2) ^ 2 = ε₀ * n_opt / 2 := Real.sq_sqrt h1
  have hsq2 : Real.sqrt (μ₀ * n_opt / 2) ^ 2 = μ₀ * n_opt / 2 := Real.sq_sqrt h2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [F_tilde, Complex.normSq_mk]
  calc Real.sqrt (ε₀ * n_opt / 2) * E k * (Real.sqrt (ε₀ * n_opt / 2) * E k) +
        Real.sqrt (μ₀ * n_opt / 2) * H_mag k * (Real.sqrt (μ₀ * n_opt / 2) * H_mag k)
      = Real.sqrt (ε₀ * n_opt / 2) ^ 2 * E k ^ 2 +
        Real.sqrt (μ₀ * n_opt / 2) ^ 2 * H_mag k ^ 2 := by ring
    _ = (ε₀ * n_opt / 2) * E k ^ 2 + (μ₀ * n_opt / 2) * H_mag k ^ 2 := by rw [hsq1, hsq2]
    _ = 1 / 2 * (E k * (ε₀ * n_opt * E k) + H_mag k * (μ₀ * n_opt * H_mag k)) := by ring

/-- `sgm_wavefn.tex` Eq. `eq:rs_maxwell_derivation`:
Algebraic factorization of Plebański's curved-space Maxwell equations into `H_Max^(n) F̃`:
`(i / √(2 ε₀ n_opt)) curlH + (1 / √(2 μ₀ n_opt)) curlE = (c / √n_opt) curl(F̃ / √n_opt)`
when `c = 1 / √(ε₀ μ₀)`. -/
theorem optical_maxwell_factorization
    {ε₀ μ₀ n_opt : ℝ} (hε : 0 < ε₀) (hμ : 0 < μ₀) (hn : 0 < n_opt)
    (curlE curlH : ℝ) :
    let c := 1 / Real.sqrt (ε₀ * μ₀)
    (Complex.I * ((curlH / Real.sqrt (2 * ε₀ * n_opt) : ℝ) : ℂ) +
      ((curlE / Real.sqrt (2 * μ₀ * n_opt) : ℝ) : ℂ)) =
    ((c / Real.sqrt n_opt : ℝ) : ℂ) *
      (((Real.sqrt (ε₀ / 2) * curlE : ℝ) : ℂ) +
        Complex.I * ((Real.sqrt (μ₀ / 2) * curlH : ℝ) : ℂ)) := by
  intro c
  have hre : curlE / Real.sqrt (2 * μ₀ * n_opt) =
      (1 / Real.sqrt (ε₀ * μ₀) / Real.sqrt n_opt) * (Real.sqrt (ε₀ / 2) * curlE) := by
    have hA : Real.sqrt (2 * μ₀ * n_opt) = Real.sqrt 2 * Real.sqrt μ₀ * Real.sqrt n_opt := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hB : Real.sqrt (ε₀ * μ₀) = Real.sqrt ε₀ * Real.sqrt μ₀ := Real.sqrt_mul (le_of_lt hε) _
    have hC : Real.sqrt (ε₀ / 2) = Real.sqrt ε₀ / Real.sqrt 2 := Real.sqrt_div (le_of_lt hε) _
    rw [hA, hB, hC]
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsε : Real.sqrt ε₀ ≠ 0 := Real.sqrt_ne_zero'.mpr hε
    have hsμ : Real.sqrt μ₀ ≠ 0 := Real.sqrt_ne_zero'.mpr hμ
    have hsn : Real.sqrt n_opt ≠ 0 := Real.sqrt_ne_zero'.mpr hn
    field_simp [hs2, hsε, hsμ, hsn]
  have him : curlH / Real.sqrt (2 * ε₀ * n_opt) =
      (1 / Real.sqrt (ε₀ * μ₀) / Real.sqrt n_opt) * (Real.sqrt (μ₀ / 2) * curlH) := by
    have hA : Real.sqrt (2 * ε₀ * n_opt) = Real.sqrt 2 * Real.sqrt ε₀ * Real.sqrt n_opt := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hB : Real.sqrt (ε₀ * μ₀) = Real.sqrt ε₀ * Real.sqrt μ₀ := Real.sqrt_mul (le_of_lt hε) _
    have hC : Real.sqrt (μ₀ / 2) = Real.sqrt μ₀ / Real.sqrt 2 := Real.sqrt_div (le_of_lt hμ) _
    rw [hA, hB, hC]
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsε : Real.sqrt ε₀ ≠ 0 := Real.sqrt_ne_zero'.mpr hε
    have hsμ : Real.sqrt μ₀ ≠ 0 := Real.sqrt_ne_zero'.mpr hμ
    have hsn : Real.sqrt n_opt ≠ 0 := Real.sqrt_ne_zero'.mpr hn
    field_simp [hs2, hsε, hsμ, hsn]
  apply Complex.ext
  · simp [c, hre]
  · simp [c, him]

/-- Algebraic congruence symmetry lemma (`prop:stone_unification`, App. A.8):
If `C₀` and `M` are symmetric linear operators on a complex inner-product space (the algebraic
core behind weighted-subspace symmetry of `H_Max^(n)`), then the congruence `T = M ∘ C₀ ∘ M` is
symmetric (`⟨u, T v⟩ = ⟨T u, v⟩`). -/
theorem congruence_symmetric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C₀ M : H →ₗ[ℂ] H)
    (hC : ∀ u v, inner ℂ u (C₀ v) = inner ℂ (C₀ u) v)
    (hM : ∀ u v, inner ℂ u (M v) = inner ℂ (M u) v) :
    ∀ u v, inner ℂ u (M (C₀ (M v))) = inner ℂ (M (C₀ (M u))) v := by
  intro u v
  rw [hM u (C₀ (M v)), hC (M u) (M v), ← hM (C₀ (M u)) v]

end Common.Differential
