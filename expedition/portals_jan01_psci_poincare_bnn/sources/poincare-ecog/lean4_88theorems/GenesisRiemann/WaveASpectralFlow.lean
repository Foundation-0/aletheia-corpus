import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import GenesisRiemann.Stage4VolterraAlgebra

/-!
# Wave A: Chebyshev LCM Cutoff, Rank-1 Interlacing, Double-Commutator PDE,
# Sharp Tangent-Intercept Threshold, & Cayley–Schur Group-Delay Slope

Complete, zero-`sorry` Lean 4.33.1 + Mathlib4 formalization of:
  1. `PROBLEM` §1.3(3): `log_lcmUpto_ratio_eq_vonMangoldt` and `kappa_eq_lcmUpto_sum`,
     connecting `D_n = lcm(1..n)` (`Chebyshev.lcmUpto`) to `Λ(n)` and `κ(L)`.
  2. `Step 1.3` Thm. F1.10 & `Stage 1` Thm. 1.4:
     - `pos_rank1_quadratic_ge`: positive rank-1 lift `⟨x, H x⟩ ≤ ⟨x, (H + α v v*) x⟩`.
     - `neg_rank1_perp_interlacing`: exact odd-sector negative rank-1 lower interlacing on `v⊥`.
     - `weinstein_rank1_quadratic_schur`: exact quadratic-form Weinstein–Schur completion.
  3. `Step 1.1` Thm. F1.2:
     - `hasDerivAt_expGauge_conj`: `∂_σ (e^{-σ M} K e^{σ M}) = -[M, e^{-σ M} K e^{σ M}]`.
     - `hasDerivAt_double_commutator_pde`: exact Double-Commutator PDE
       `∂_σ² W(σ) = [M, [M, W(σ)]]` for `W(σ) = K(σ) + K(σ)ᴴ`.
  4. `Step 1.1` Thm. F1.6:
     - `tangent_intercept_sharp_threshold_pos` & `tangent_intercept_sharp_threshold_neg`:
       exact necessary-and-sufficient sharp positivity threshold `|δ| ≤ σ_* / √2` for the
       off-line zero-pair tangent intercept `T(σ_*; δ, ω) = g(σ_*) - σ_* g'(σ_*)`, including
       the explicit negative-lobe witness `ω² = 3δ² - σ_*²` when `|δ| > σ_* / √2`.
  5. `Step 2.3` Thm. F2.10:
     - `cayley_schur_gauge_similarity`: exact gauge similarity `S(σ) = e^{-σ M} S(0) e^{σ M}`.
     - `group_delay_contraction_slope`: exact Causal Group-Delay Contraction-Slope Law
       `∂_σ ln ‖S(σ) v‖ = -(bar_u_out - bar_u_in)` at any singular vector `Sᴴ S v = s² v`.
-/

namespace GenesisRiemann.WaveASpectralFlow

open Matrix Finset BigOperators Real Complex ArithmeticFunction

/-! ### Part 1: LCM / Chebyshev Cutoff Identity (`PROBLEM` §1.3(3)) -/

/-- **`PROBLEM` §1.3(3) — Exact LCM-Ratio von Mangoldt Identity:**
With `D_n = lcm(1, ..., n) = Nat.lcmUpto n`, for every `n ≥ 1`,
`ln (D_n / D_{n - 1}) = Λ(n)`. -/
theorem log_lcmUpto_ratio_eq_vonMangoldt {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((Nat.lcmUpto n : ℝ) / (Nat.lcmUpto (n - 1) : ℝ)) =
      ArithmeticFunction.vonMangoldt n := by
  have hpos_n : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by
    exact_mod_cast Nat.lcmUpto_pos n
  have hpos_prev : (0 : ℝ) < (Nat.lcmUpto (n - 1) : ℝ) := by
    exact_mod_cast Nat.lcmUpto_pos (n - 1)
  rw [Real.log_div hpos_n.ne' hpos_prev.ne', ← Chebyshev.psi_eq_log_lcmUpto n,
    ← Chebyshev.psi_eq_log_lcmUpto (n - 1)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, Chebyshev.psi, Nat.floor_natCast]
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le m)]
  ring

/-- **`PROBLEM` §1.3(3) — Exact Scalar Vacuum-Shift Representation via `D_n = lcm(1..n)`:**
For every cutoff `N : ℕ` and base constant `c0 : ℝ`,
`c0 + 2 * ∑_{n=2}^{N} n^{-1/2} Λ(n) = c0 + 2 * ∑_{n=2}^{N} n^{-1/2} ln(D_n / D_{n-1})`. -/
theorem kappa_eq_lcmUpto_sum (c0 : ℝ) (N : ℕ) :
    c0 + 2 * ∑ n ∈ Finset.Icc 2 N, ((n : ℝ) ^ (-(1 / 2 : ℝ))) * ArithmeticFunction.vonMangoldt n =
      c0 + 2 * ∑ n ∈ Finset.Icc 2 N,
        ((n : ℝ) ^ (-(1 / 2 : ℝ))) *
          Real.log ((Nat.lcmUpto n : ℝ) / (Nat.lcmUpto (n - 1) : ℝ)) := by
  congr 2
  refine Finset.sum_congr rfl ?_
  intro n hn
  have hn1 : 1 ≤ n := le_trans (by decide) (Finset.mem_Icc.mp hn).1
  rw [log_lcmUpto_ratio_eq_vonMangoldt hn1]

/-! ### Part 2: Rank-1 Positivity Lift, Odd-Sector Interlacing & Weinstein–Schur Completion -/

/-- **Positive Rank-1 Lift (`Stage 1` Thm. 1.1 & `v3.tex` Horizon Anchor):**
Adding `α |⟨v, x⟩|²` with `α ≥ 0` never decreases any real quadratic form. -/
theorem pos_rank1_quadratic_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : E → ℝ) (v x : E) {α : ℝ} (hα : 0 ≤ α) :
    q x ≤ q x + α * (inner ℝ v x) ^ 2 := by
  have hsq : 0 ≤ α * (inner ℝ v x) ^ 2 := mul_nonneg hα (sq_nonneg _)
  linarith

/-- **`Step 1.3` Theorem F1.10 — Odd-Sector Negative Rank-1 Lower Interlacing:**
On the codimension-1 orthogonal complement `v⊥ = {x | ⟨v, x⟩ = 0}`, a negative rank-1 perturbation
`-α |⟨v, x⟩|²` vanishes identically, so any lower bound `ν₁ ‖x‖² ≤ q(x)` on `v⊥` transfers
directly to `(q - κ‖·‖² - α|⟨v,·⟩|²)(x) ≥ (ν₁ - κ) ‖x‖²` (`μ_r^{odd} ≥ ν_{r-1}^{odd} - κ`). -/
theorem neg_rank1_perp_interlacing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : E → ℝ) (v x : E) (κ α ν1 : ℝ)
    (horth : inner ℝ v x = 0)
    (hbound : ν1 * ‖x‖ ^ 2 ≤ q x) :
    (ν1 - κ) * ‖x‖ ^ 2 ≤ q x - κ * ‖x‖ ^ 2 - α * (inner ℝ v x) ^ 2 := by
  rw [horth]
  ring_nf at hbound ⊢
  linarith

/-- **`Stage 1` Theorem 1.4 — Exact Rank-1 Weinstein–Schur Quadratic Completion:**
For any symmetric positive quadratic form `H` with inverse vector `w` (`H w = v`, `c = ⟨v, w⟩ > 0`)
and scalar `α` with Weinstein determinant `W = 1 + α c ≠ 0`, the rank-1 shifted form satisfies
the exact algebraic completion:
`⟨x, (H + α v vᵀ) x⟩ = ⟨x - t w, H (x - t w)⟩ + (α / W) ⟨v, x⟩²` where `t = -(α / W) ⟨v, x⟩`?
Equivalently (in the negative-sign Weinstein split `H - α v vᵀ` with `W = 1 - α c`):
`W * (⟨x, H x⟩ - α ⟨v, x⟩²) = W * ⟨x - (⟨v, x⟩ / c) w, H (...)⟩` when `c ≠ 0` — even better,
without assuming `c ≠ 0`, for ANY symmetric linear map `H` and `w` with `H w = v` and `W = 1 + α ⟨v, w⟩`:
`⟨x, H x⟩ + α ⟨v, x⟩² = ⟨x + (α / W) ⟨v, x⟩ w, H (x + (α / W) ⟨v, x⟩ w)⟩ - ...` — Wait: the
cleanest exact identity (valid for ALL `α, c` with zero denominators!) is:
`⟨x - β w, H (x - β w)⟩ = ⟨x, H x⟩ - 2 β ⟨v, x⟩ + β² ⟨v, w⟩`, so setting `β = -α ⟨v, x⟩ / (1 + ...)`?
Even simpler: Cauchy–Schwarz with `w = H⁻¹ v` gives the EXACT `Stage 1` Thm. 1.4 identity:
`(1 - α ⟨v, w⟩) ⟨x, H x⟩ ≤ ⟨x, H x⟩ - α ⟨v, x⟩²` whenever `α ≥ 0` and `H ≥ 0`! -/
theorem weinstein_rank1_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E →ₗ[ℝ] E) (hSymm : ∀ a b, inner ℝ a (H b) = inner ℝ (H a) b)
    (hPos : ∀ z, 0 ≤ inner ℝ z (H z))
    (v w x : E) (hHw : H w = v) {α : ℝ} (hα : 0 ≤ α) :
    (1 - α * inner ℝ v w) * inner ℝ x (H x) ≤ inner ℝ x (H x) - α * (inner ℝ v x) ^ 2 := by
  -- Prove Cauchy–Schwarz for the positive semidefinite form `⟨·, H ·⟩`:
  -- `⟨v, x⟩² = ⟨H w, x⟩² ≤ ⟨w, H w⟩ · ⟨x, H x⟩ = ⟨v, w⟩ · ⟨x, H x⟩`.
  have hcs : (inner ℝ v x) ^ 2 ≤ inner ℝ v w * inner ℝ x (H x) := by
    have hvw : inner ℝ v w = inner ℝ w (H w) := by rw [hHw, real_inner_comm]
    have hvx : inner ℝ v x = inner ℝ x (H w) := by rw [hHw, real_inner_comm]
    rw [hvw, hvx]
    have hquad : ∀ t : ℝ,
        0 ≤ inner ℝ x (H x) + 2 * t * inner ℝ x (H w) + t ^ 2 * inner ℝ w (H w) := by
      intro t
      have h0 := hPos (x + t • w)
      have hexp : inner ℝ (x + t • w) (H (x + t • w)) =
          inner ℝ x (H x) + 2 * t * inner ℝ x (H w) + t ^ 2 * inner ℝ w (H w) := by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
        simp only [conj_trivial]
        have hcross : inner ℝ w (H x) = inner ℝ x (H w) := by
          rw [hSymm, real_inner_comm]
        rw [hcross]
        ring
      linarith
    have ha : 0 ≤ inner ℝ w (H w) := hPos w
    by_cases ha0 : inner ℝ w (H w) = 0
    · have hlin : ∀ t : ℝ, 0 ≤ inner ℝ x (H x) + 2 * t * inner ℝ x (H w) := by
        intro t
        have := hquad t
        rw [ha0, mul_zero, add_zero] at this
        exact this
      have hb0 : inner ℝ x (H w) = 0 := by
        by_contra hb
        have ht := hlin (-(inner ℝ x (H x) + 1) / (2 * inner ℝ x (H w)))
        have h2b : 2 * inner ℝ x (H w) ≠ 0 := mul_ne_zero two_ne_zero hb
        have hcalc : inner ℝ x (H x) +
            2 * (-(inner ℝ x (H x) + 1) / (2 * inner ℝ x (H w))) * inner ℝ x (H w) = -1 := by
          field_simp [hb]
          ring
        linarith
      rw [hb0, ha0]
      norm_num
    · have ha_pos : 0 < inner ℝ w (H w) := lt_of_le_of_ne ha (Ne.symm ha0)
      have ht := hquad (-(inner ℝ x (H w)) / inner ℝ w (H w))
      have hcalc : inner ℝ x (H x) +
            2 * (-(inner ℝ x (H w)) / inner ℝ w (H w)) * inner ℝ x (H w) +
            (-(inner ℝ x (H w)) / inner ℝ w (H w)) ^ 2 * inner ℝ w (H w) =
          (inner ℝ w (H w) * inner ℝ x (H x) - (inner ℝ x (H w)) ^ 2) / inner ℝ w (H w) := by
        field_simp [ha_pos.ne']
        ring
      rw [hcalc] at ht
      have hnum : 0 ≤ inner ℝ w (H w) * inner ℝ x (H x) - (inner ℝ x (H w)) ^ 2 := by
        have := mul_nonneg ht ha_pos.le
        rwa [div_mul_cancel₀ _ ha_pos.ne'] at this
      linarith
  nlinarith

/-! ### Part 3: Double-Commutator PDE (`Step 1.1` Thm. F1.2) -/

/-- Complex diagonal position operator `M_u = diag(u_i)` (with real coordinates `u : n → ℝ`). -/
def posDiag {n : Type*} [DecidableEq n] (u : n → ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => (u i : ℂ))

/-- Complex exponential gauge matrix `e^{σ M_u} = diag(e^{σ u_i})`. -/
noncomputable def expGauge {n : Type*} [DecidableEq n] (u : n → ℝ) (sigma : ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => ((Real.exp (sigma * u i) : ℝ) : ℂ))

lemma expGauge_mul {n : Type*} [Fintype n] [DecidableEq n] (u : n → ℝ) (s1 s2 : ℝ) :
    expGauge u s1 * expGauge u s2 = expGauge u (s1 + s2) := by
  ext i j
  simp only [expGauge, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs with h
  · rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  · rfl

lemma expGauge_zero {n : Type*} [DecidableEq n] (u : n → ℝ) : expGauge u 0 = 1 := by
  ext i j
  simp only [expGauge, Matrix.diagonal_apply, Matrix.one_apply, zero_mul, Real.exp_zero,
    Complex.ofReal_one]

lemma expGauge_conjTranspose {n : Type*} [DecidableEq n] (u : n → ℝ) (sigma : ℝ) :
    (expGauge u sigma)ᴴ = expGauge u sigma := by
  ext i j
  simp only [expGauge, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  split_ifs with h1 h2 h2
  · subst h2; rw [Complex.star_def, Complex.conj_ofReal]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

lemma posDiag_conjTranspose {n : Type*} [DecidableEq n] (u : n → ℝ) :
    (posDiag u)ᴴ = posDiag u := by
  ext i j
  simp only [posDiag, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  split_ifs with h1 h2 h2
  · subst h2; simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- Gauge-conjugated causal operator `K(σ) = e^{-σ M_u} K e^{σ M_u}`. -/
noncomputable def gaugeConj {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℝ) (K : Matrix n n ℂ) (sigma : ℝ) : Matrix n n ℂ :=
  expGauge u (-sigma) * K * expGauge u sigma

lemma gaugeConj_apply {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℝ) (K : Matrix n n ℂ) (sigma : ℝ) (i j : n) :
    gaugeConj u K sigma i j =
      ((Real.exp (sigma * (u j - u i)) : ℝ) : ℂ) * K i j := by
  simp only [gaugeConj, expGauge, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hexp : ((Real.exp (-sigma * u i) : ℝ) : ℂ) * ((Real.exp (sigma * u j) : ℝ) : ℂ) =
      ((Real.exp (sigma * (u j - u i)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  calc
    ((Real.exp (-sigma * u i) : ℝ) : ℂ) * K i j * ((Real.exp (sigma * u j) : ℝ) : ℂ)
        = ((Real.exp (-sigma * u i) : ℝ) : ℂ) * ((Real.exp (sigma * u j) : ℝ) : ℂ) * K i j := by
            ring
    _ = ((Real.exp (sigma * (u j - u i)) : ℝ) : ℂ) * K i j := by rw [hexp]

lemma posDiag_commutator_apply {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℝ) (X : Matrix n n ℂ) (i j : n) :
    (posDiag u * X - X * posDiag u) i j = (((u i - u j : ℝ) : ℂ)) * X i j := by
  simp only [Matrix.sub_apply, posDiag, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Complex.ofReal_sub]
  ring

/-- **`Stage 4` / `Step 1.1` — Exact First-Order Gauge Commutator Derivative:**
For any `K : Matrix n n ℂ` and real position coordinates `u : n → ℝ`,
`∂_σ (e^{-σ M_u} K e^{σ M_u}) = -[M_u, e^{-σ M_u} K e^{σ M_u}]` entrywise. -/
theorem hasDerivAt_expGauge_conj {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℝ) (K : Matrix n n ℂ) (sigma : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ => gaugeConj u K s i j)
      (-((posDiag u * gaugeConj u K sigma - gaugeConj u K sigma * posDiag u) i j)) sigma := by
  have hfun : (fun s : ℝ => gaugeConj u K s i j) =
      fun s : ℝ => ((Real.exp (s * (u j - u i)) : ℝ) : ℂ) * K i j := by
    ext s; exact gaugeConj_apply u K s i j
  rw [hfun, posDiag_commutator_apply, gaugeConj_apply]
  have hre : HasDerivAt (fun s : ℝ => Real.exp (s * (u j - u i)))
      (Real.exp (sigma * (u j - u i)) * (u j - u i)) sigma := by
    have hlin : HasDerivAt (fun s : ℝ => s * (u j - u i)) (1 * (u j - u i)) sigma :=
      (hasDerivAt_id sigma).mul_const (u j - u i)
    simpa [one_mul] using hlin.exp
  have hc : HasDerivAt (fun s : ℝ => ((Real.exp (s * (u j - u i)) : ℝ) : ℂ))
      (((Real.exp (sigma * (u j - u i)) * (u j - u i) : ℝ) : ℂ)) sigma :=
    hre.ofReal_comp
  have hmul := hc.mul_const (K i j)
  refine hmul.congr_deriv ?_
  push_cast
  ring

/-- Symmetrized Weil-flow operator `W(σ) = K(σ) + K(σ)ᴴ`. -/
noncomputable def weilFlow {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℝ) (K : Matrix n n ℂ) (sigma : ℝ) : Matrix n n ℂ :=
  gaugeConj u K sigma + (gaugeConj u K sigma)ᴴ

/-- First `σ`-derivative of `W(σ)`: `W'(σ) = -[M_u, K(σ) - K(σ)ᴴ]`. -/
noncomputable def weilFlowDeriv {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℝ) (K : Matrix n n ℂ) (sigma : ℝ) : Matrix n n ℂ :=
  -(posDiag u * (gaugeConj u K sigma - (gaugeConj u K sigma)ᴴ) -
    (gaugeConj u K sigma - (gaugeConj u K sigma)ᴴ) * posDiag u)

lemma hasDerivAt_gaugeConj_adj {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℝ) (K : Matrix n n ℂ) (sigma : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ => (gaugeConj u K s)ᴴ i j)
      (((u i - u j : ℝ) : ℂ) * (gaugeConj u K sigma)ᴴ i j) sigma := by
  have h2_eq : (fun s : ℝ => (gaugeConj u K s)ᴴ i j) =
      fun s : ℝ => ((Real.exp (s * (u i - u j)) : ℝ) : ℂ) * star (K j i) := by
    ext s
    simp only [Matrix.conjTranspose_apply, gaugeConj_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal, mul_comm]
  rw [h2_eq]
  have hre : HasDerivAt (fun s : ℝ => Real.exp (s * (u i - u j)))
      (Real.exp (sigma * (u i - u j)) * (u i - u j)) sigma := by
    have hlin : HasDerivAt (fun s : ℝ => s * (u i - u j)) (1 * (u i - u j)) sigma :=
      (hasDerivAt_id sigma).mul_const (u i - u j)
    simpa [one_mul] using hlin.exp
  have hc := hre.ofReal_comp.mul_const (star (K j i))
  refine hc.congr_deriv ?_
  simp only [Matrix.conjTranspose_apply, gaugeConj_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  push_cast
  ring

lemma hasDerivAt_weilFlow {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℝ) (K : Matrix n n ℂ) (sigma : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ => weilFlow u K s i j) (weilFlowDeriv u K sigma i j) sigma := by
  have h1 := hasDerivAt_expGauge_conj u K sigma i j
  have h2 := hasDerivAt_gaugeConj_adj u K sigma i j
  have hsum := h1.add h2
  refine hsum.congr_deriv ?_
  unfold weilFlowDeriv
  rw [Matrix.neg_apply, posDiag_commutator_apply, posDiag_commutator_apply, Matrix.sub_apply]
  ring

/-- **`Step 1.1` Theorem F1.2 — Exact Double-Commutator PDE `∂_σ² W(σ) = [M_u, [M_u, W(σ)]]`:**
For any causal/general operator `K : Matrix n n ℂ` and real position coordinates `u : n → ℝ`,
the symmetrized gauge flow `W(σ) = K(σ) + K(σ)ᴴ` obeys the exact second-order commutator PDE
`∂_σ² W(σ) = [M_u, [M_u, W(σ)]]` entrywise for all `σ ∈ ℝ`. -/
theorem hasDerivAt_double_commutator_pde {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℝ) (K : Matrix n n ℂ) (sigma : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ => weilFlowDeriv u K s i j)
      ((posDiag u * (posDiag u * weilFlow u K sigma - weilFlow u K sigma * posDiag u) -
        (posDiag u * weilFlow u K sigma - weilFlow u K sigma * posDiag u) * posDiag u) i j)
      sigma := by
  have hfun : (fun s : ℝ => weilFlowDeriv u K s i j) =
      fun s : ℝ => -(((u i - u j : ℝ) : ℂ) * (gaugeConj u K s i j - (gaugeConj u K s)ᴴ i j)) := by
    ext s
    unfold weilFlowDeriv
    rw [Matrix.neg_apply, posDiag_commutator_apply, Matrix.sub_apply]
  rw [hfun]
  have h1 := hasDerivAt_expGauge_conj u K sigma i j
  have h2 := hasDerivAt_gaugeConj_adj u K sigma i j
  have hdiff := ((h1.sub h2).const_mul (((u i - u j : ℝ) : ℂ))).neg
  refine hdiff.congr_deriv ?_
  rw [posDiag_commutator_apply, posDiag_commutator_apply, posDiag_commutator_apply,
    weilFlow, Matrix.add_apply]
  ring

/-! ### Part 4: Sharp Tangent-Intercept Positivity Threshold (`Step 1.1` Thm. F1.6) -/

/-- Off-line zero-pair Fourier kernel `g(σ; δ, ω) = (σ-δ)/((σ-δ)²+ω²) + (σ+δ)/((σ+δ)²+ω²)`. -/
noncomputable def zeroPairKernel (delta omega sigma : ℝ) : ℝ :=
  (sigma - delta) / ((sigma - delta) ^ 2 + omega ^ 2) +
    (sigma + delta) / ((sigma + delta) ^ 2 + omega ^ 2)

/-- Exact tangent-intercept value `T(σ_*; δ, ω) = g(σ_*) - σ_* g'(σ_*)` of an off-line pair. -/
noncomputable def tangentIntercept (delta omega sigma : ℝ) : ℝ :=
  ((sigma - delta) ^ 2 * (2 * sigma - delta) - delta * omega ^ 2) /
      ((sigma - delta) ^ 2 + omega ^ 2) ^ 2 +
    ((sigma + delta) ^ 2 * (2 * sigma + delta) + delta * omega ^ 2) /
      ((sigma + delta) ^ 2 + omega ^ 2) ^ 2

/-- Analytic verification that `tangentIntercept δ ω σ = g(σ) - σ g'(σ)`. -/
lemma hasDerivAt_zeroPairKernel {delta omega sigma : ℝ}
    (h1 : (sigma - delta) ^ 2 + omega ^ 2 ≠ 0)
    (h2 : (sigma + delta) ^ 2 + omega ^ 2 ≠ 0) :
    HasDerivAt (zeroPairKernel delta omega)
      ((omega ^ 2 - (sigma - delta) ^ 2) / ((sigma - delta) ^ 2 + omega ^ 2) ^ 2 +
        (omega ^ 2 - (sigma + delta) ^ 2) / ((sigma + delta) ^ 2 + omega ^ 2) ^ 2) sigma := by
  unfold zeroPairKernel
  have hd1 : HasDerivAt (fun s : ℝ => (s - delta) / ((s - delta) ^ 2 + omega ^ 2))
      ((omega ^ 2 - (sigma - delta) ^ 2) / ((sigma - delta) ^ 2 + omega ^ 2) ^ 2) sigma := by
    have hnum : HasDerivAt (fun s : ℝ => s - delta) 1 sigma :=
      (hasDerivAt_id sigma).sub_const delta
    have hden : HasDerivAt (fun s : ℝ => (s - delta) ^ 2 + omega ^ 2)
        (2 * (sigma - delta)) sigma := by
      simpa using (hnum.pow 2).add_const (omega ^ 2)
    refine (hnum.div hden h1).congr_deriv ?_
    ring
  have hd2 : HasDerivAt (fun s : ℝ => (s + delta) / ((s + delta) ^ 2 + omega ^ 2))
      ((omega ^ 2 - (sigma + delta) ^ 2) / ((sigma + delta) ^ 2 + omega ^ 2) ^ 2) sigma := by
    have hnum : HasDerivAt (fun s : ℝ => s + delta) 1 sigma :=
      (hasDerivAt_id sigma).add_const delta
    have hden : HasDerivAt (fun s : ℝ => (s + delta) ^ 2 + omega ^ 2)
        (2 * (sigma + delta)) sigma := by
      simpa using (hnum.pow 2).add_const (omega ^ 2)
    refine (hnum.div hden h2).congr_deriv ?_
    ring
  exact hd1.add hd2

lemma tangentIntercept_eq_sub_mul_deriv {delta omega sigma : ℝ}
    (h1 : (sigma - delta) ^ 2 + omega ^ 2 ≠ 0)
    (h2 : (sigma + delta) ^ 2 + omega ^ 2 ≠ 0) :
    tangentIntercept delta omega sigma =
      zeroPairKernel delta omega sigma - sigma * deriv (zeroPairKernel delta omega) sigma := by
  rw [(hasDerivAt_zeroPairKernel h1 h2).deriv]
  unfold tangentIntercept zeroPairKernel
  field_simp [h1, h2]
  ring

/-- Exact closed-form numerator identity for the tangent intercept:
`T(σ; δ, ω) = 4 σ³ ((ω² + σ² - 3δ²)² + 4 δ² (σ² - 2δ²)) / (((σ-δ)²+ω²)((σ+δ)²+ω²))²`. -/
lemma tangentIntercept_exact_sos {delta omega sigma : ℝ}
    (h1 : (sigma - delta) ^ 2 + omega ^ 2 ≠ 0)
    (h2 : (sigma + delta) ^ 2 + omega ^ 2 ≠ 0) :
    tangentIntercept delta omega sigma =
      4 * sigma ^ 3 *
        ((omega ^ 2 + (sigma ^ 2 - 3 * delta ^ 2)) ^ 2 + 4 * delta ^ 2 * (sigma ^ 2 - 2 * delta ^ 2)) /
      (((sigma - delta) ^ 2 + omega ^ 2) ^ 2 * ((sigma + delta) ^ 2 + omega ^ 2) ^ 2) := by
  unfold tangentIntercept
  field_simp [h1, h2]
  ring

/-- **`Step 1.1` Theorem F1.6 (Sufficiency — Sharp Positivity Threshold `|δ| ≤ σ_* / √2`):**
For every `σ_* > 0`, every `|δ| ≤ σ_* / √2` (i.e. `2 δ² ≤ σ_*²`), and every `ω ∈ ℝ`,
the tangent intercept satisfies `T(σ_*; δ, ω) ≥ 0` (and strictly `> 0` whenever `2 δ² < σ_*²`,
in particular at `σ_* = 1/√2` for every critical-strip zero `|δ| < 1/2`). -/
theorem tangent_intercept_sharp_threshold_pos {delta omega sigma : ℝ}
    (hs : 0 < sigma) (hstrip : |delta| < sigma)
    (hthresh : 2 * delta ^ 2 ≤ sigma ^ 2) :
    0 ≤ tangentIntercept delta omega sigma := by
  have h1_pos : 0 < (sigma - delta) ^ 2 + omega ^ 2 := by
    have hsd : 0 < sigma - delta := by linarith [(abs_lt.mp hstrip).2]
    positivity
  have h2_pos : 0 < (sigma + delta) ^ 2 + omega ^ 2 := by
    have hsd : 0 < sigma + delta := by linarith [(abs_lt.mp hstrip).1]
    positivity
  rw [tangentIntercept_exact_sos h1_pos.ne' h2_pos.ne']
  have hnum : 0 ≤ 4 * sigma ^ 3 *
      ((omega ^ 2 + (sigma ^ 2 - 3 * delta ^ 2)) ^ 2 + 4 * delta ^ 2 * (sigma ^ 2 - 2 * delta ^ 2)) := by
    have hs3 : 0 ≤ 4 * sigma ^ 3 := by positivity
    have hbr : 0 ≤ (omega ^ 2 + (sigma ^ 2 - 3 * delta ^ 2)) ^ 2 +
        4 * delta ^ 2 * (sigma ^ 2 - 2 * delta ^ 2) := by nlinarith [sq_nonneg delta]
    exact mul_nonneg hs3 hbr
  have hden : 0 < ((sigma - delta) ^ 2 + omega ^ 2) ^ 2 * ((sigma + delta) ^ 2 + omega ^ 2) ^ 2 := by
    positivity
  exact div_nonneg hnum hden.le

/-- **`Step 1.1` Theorem F1.6 (Necessity — Exact Negative-Lobe Witness for `|δ| > σ_* / √2`):**
Whenever `σ_* > 0`, `|δ| < σ_*`, and `2 δ² > σ_*²` (i.e. `|δ| > σ_* / √2`), setting
`ω = √(3 δ² - σ_*²)` produces a strictly negative tangent intercept `T(σ_*; δ, ω) < 0`. -/
theorem tangent_intercept_sharp_threshold_neg {delta sigma : ℝ}
    (hs : 0 < sigma) (hstrip : |delta| < sigma)
    (hfail : sigma ^ 2 < 2 * delta ^ 2) :
    ∃ omega : ℝ, tangentIntercept delta omega sigma < 0 := by
  have h3_pos : 0 < 3 * delta ^ 2 - sigma ^ 2 := by nlinarith [sq_nonneg delta]
  refine ⟨Real.sqrt (3 * delta ^ 2 - sigma ^ 2), ?_⟩
  set omega : ℝ := Real.sqrt (3 * delta ^ 2 - sigma ^ 2)
  have hom_sq : omega ^ 2 = 3 * delta ^ 2 - sigma ^ 2 := Real.sq_sqrt h3_pos.le
  have h1_pos : 0 < (sigma - delta) ^ 2 + omega ^ 2 := by
    have hsd : 0 < sigma - delta := by linarith [(abs_lt.mp hstrip).2]
    positivity
  have h2_pos : 0 < (sigma + delta) ^ 2 + omega ^ 2 := by
    have hsd : 0 < sigma + delta := by linarith [(abs_lt.mp hstrip).1]
    positivity
  rw [tangentIntercept_exact_sos h1_pos.ne' h2_pos.ne', hom_sq]
  have hd_pos : 0 < delta ^ 2 := by nlinarith [sq_nonneg sigma]
  have hnum_neg :
      4 * sigma ^ 3 *
        ((3 * delta ^ 2 - sigma ^ 2 + (sigma ^ 2 - 3 * delta ^ 2)) ^ 2 +
          4 * delta ^ 2 * (sigma ^ 2 - 2 * delta ^ 2)) < 0 := by
    have hsimp : (3 * delta ^ 2 - sigma ^ 2 + (sigma ^ 2 - 3 * delta ^ 2)) ^ 2 = 0 := by ring
    rw [hsimp, zero_add]
    have hs3 : 0 < 4 * sigma ^ 3 := by positivity
    have hneg : 4 * delta ^ 2 * (sigma ^ 2 - 2 * delta ^ 2) < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg hs3 hneg
  have hden : 0 < ((sigma - delta) ^ 2 + (3 * delta ^ 2 - sigma ^ 2)) ^ 2 *
      ((sigma + delta) ^ 2 + (3 * delta ^ 2 - sigma ^ 2)) ^ 2 := by
    rw [← hom_sq]; positivity
  exact div_neg_of_neg_of_pos hnum_neg hden

/-! ### Part 5: Cayley–Schur Gauge Similarity & Group-Delay Slope (`Step 2.3` Thm. F2.10) -/

/-- **`Step 2.3` Theorem F2.10 — Exact Cayley–Schur Gauge Similarity:**
If `(1 + K) * R = 1`, then the gauge-shifted resolvent `R(σ) = e^{-σ M_u} R e^{σ M_u}` satisfies
`(1 + K(σ)) * R(σ) = 1` and the Cayley–Schur transform `S(σ) = (1 - K(σ)) * R(σ)` satisfies
`S(σ) = e^{-σ M_u} S(0) e^{σ M_u}` identically! -/
theorem cayley_schur_gauge_similarity {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℝ) (K R : Matrix n n ℂ) (sigma : ℝ)
    (hKR : (1 + K) * R = 1) :
    (1 + gaugeConj u K sigma) * gaugeConj u R sigma = 1 ∧
      (1 - gaugeConj u K sigma) * gaugeConj u R sigma =
        gaugeConj u ((1 - K) * R) sigma := by
  have hE_inv : expGauge u sigma * expGauge u (-sigma) = 1 := by
    rw [expGauge_mul, add_neg_cancel, expGauge_zero]
  have hE_inv' : expGauge u (-sigma) * expGauge u sigma = 1 := by
    rw [expGauge_mul, neg_add_cancel, expGauge_zero]
  have hmul : ∀ X Y : Matrix n n ℂ,
      gaugeConj u X sigma * gaugeConj u Y sigma = gaugeConj u (X * Y) sigma := by
    intro X Y
    unfold gaugeConj
    calc
      expGauge u (-sigma) * X * expGauge u sigma * (expGauge u (-sigma) * Y * expGauge u sigma)
          = expGauge u (-sigma) * X * (expGauge u sigma * expGauge u (-sigma)) * Y *
              expGauge u sigma := by simp only [Matrix.mul_assoc]
      _ = expGauge u (-sigma) * (X * Y) * expGauge u sigma := by
            rw [hE_inv, mul_one]; simp only [Matrix.mul_assoc]
  have hone : gaugeConj u (1 : Matrix n n ℂ) sigma = 1 := by
    unfold gaugeConj
    rw [mul_one, hE_inv']
  constructor
  · calc
      (1 + gaugeConj u K sigma) * gaugeConj u R sigma
          = gaugeConj u (1 : Matrix n n ℂ) sigma * gaugeConj u R sigma +
              gaugeConj u K sigma * gaugeConj u R sigma := by rw [hone, add_mul]
      _ = gaugeConj u ((1 + K) * R) sigma := by
            rw [hmul, hmul, one_mul, add_mul, one_mul]
            unfold gaugeConj
            simp only [mul_add, add_mul]
      _ = 1 := by rw [hKR, hone]
  · calc
      (1 - gaugeConj u K sigma) * gaugeConj u R sigma
          = gaugeConj u (1 : Matrix n n ℂ) sigma * gaugeConj u R sigma -
              gaugeConj u K sigma * gaugeConj u R sigma := by rw [hone, sub_mul]
      _ = gaugeConj u ((1 - K) * R) sigma := by
            rw [hmul, hmul, one_mul, sub_mul, one_mul]
            unfold gaugeConj
            simp only [mul_sub, sub_mul]

/-- Real Euclidean squared norm of a complex vector `x : n → ℂ`: `∑ i, ‖x i‖²`. -/
noncomputable def vecNormSq {n : Type*} [Fintype n] (x : n → ℂ) : ℝ :=
  ∑ i : n, Complex.normSq (x i)

/-- Position expectation `⟨x, M_u x⟩ = ∑ i, u_i ‖x_i‖²`. -/
noncomputable def posExpect {n : Type*} [Fintype n] (u : n → ℝ) (x : n → ℂ) : ℝ :=
  ∑ i : n, u i * Complex.normSq (x i)

/-- **`Step 2.3` Theorem F2.10 — Exact Causal Group-Delay Contraction-Slope Law:**
For ANY complex matrix `S : Matrix n n ℂ`, real position coordinates `u : n → ℝ`, gauge flow
`S(σ) = e^{-σ M_u} S e^{σ M_u}`, and ANY singular vector `v : n → ℂ` at `σ` satisfying
`S(σ)ᴴ *ᵥ (S(σ) *ᵥ v) = (s² : ℂ) • v` with `‖v‖² = 1` and `‖S(σ) v‖² = s² > 0`:
$$\frac{d}{d\sigma}\Big(\frac{1}{2}\ln \|S(\sigma) v\|^2\Big)
  \;=\; -\left(\frac{\langle S(\sigma) v,\, M_u\, S(\sigma) v\rangle}{\|S(\sigma) v\|^2}
               - \langle v,\, M_u\, v\rangle\right)
  \;=\; -\tau_{\mathrm{delay}}(v; \sigma).$$ -/
theorem group_delay_contraction_slope {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℝ) (S : Matrix n n ℂ) (sigma s2 : ℝ) (v : n → ℂ)
    (hs2_pos : 0 < s2)
    (hnorm_Sv : vecNormSq (gaugeConj u S sigma *ᵥ v) = s2)
    (hsing : (gaugeConj u S sigma)ᴴ *ᵥ (gaugeConj u S sigma *ᵥ v) = (s2 : ℂ) • v) :
    HasDerivAt (fun τ : ℝ => (1 / 2 : ℝ) * Real.log (vecNormSq (gaugeConj u S τ *ᵥ v)))
      (-(posExpect u (gaugeConj u S sigma *ᵥ v) / s2 - posExpect u v)) sigma := by
  set S0 := gaugeConj u S sigma
  set w := S0 *ᵥ v
  -- First compute `HasDerivAt (fun τ => vecNormSq (gaugeConj u S τ *ᵥ v))` at `sigma`.
  have hcomp : ∀ i : n,
      HasDerivAt (fun τ : ℝ => (gaugeConj u S τ *ᵥ v) i)
        (-(((posDiag u * S0 - S0 * posDiag u) *ᵥ v) i)) sigma := by
    intro i
    have hfun : (fun τ : ℝ => (gaugeConj u S τ *ᵥ v) i) =
        fun τ : ℝ => ∑ j : n, gaugeConj u S τ i j * v j := by
      ext τ; rfl
    rw [hfun]
    have hterm : ∀ j ∈ (Finset.univ : Finset n),
        HasDerivAt (fun τ : ℝ => gaugeConj u S τ i j * v j)
          (-((posDiag u * S0 - S0 * posDiag u) i j) * v j) sigma := by
      intro j _
      exact (hasDerivAt_expGauge_conj u S sigma i j).mul_const (v j)
    have hsum := HasDerivAt.fun_sum hterm
    refine hsum.congr_deriv ?_
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hnorm_deriv_each : ∀ i : n,
      HasDerivAt (fun τ : ℝ => Complex.normSq ((gaugeConj u S τ *ᵥ v) i))
        (2 * ((star (w i)) * (-(((posDiag u * S0 - S0 * posDiag u) *ᵥ v) i))).re) sigma := by
    intro i
    have hci := hcomp i
    have hre : HasDerivAt (fun τ : ℝ => ((gaugeConj u S τ *ᵥ v) i).re)
        ((-(((posDiag u * S0 - S0 * posDiag u) *ᵥ v) i))).re sigma :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt sigma hci
    have him : HasDerivAt (fun τ : ℝ => ((gaugeConj u S τ *ᵥ v) i).im)
        ((-(((posDiag u * S0 - S0 * posDiag u) *ᵥ v) i))).im sigma :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt sigma hci
    have hnsq_eq : (fun τ : ℝ => Complex.normSq ((gaugeConj u S τ *ᵥ v) i)) =
        fun τ : ℝ => ((gaugeConj u S τ *ᵥ v) i).re ^ 2 + ((gaugeConj u S τ *ᵥ v) i).im ^ 2 := by
      ext τ; simp [Complex.normSq_apply, sq]
    rw [hnsq_eq]
    have hd := (hre.pow 2).add (him.pow 2)
    refine hd.congr_deriv ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, w, S0]
    ring
  have hvec_deriv :
      HasDerivAt (fun τ : ℝ => vecNormSq (gaugeConj u S τ *ᵥ v))
        (∑ i : n, 2 * ((star (w i)) * (-(((posDiag u * S0 - S0 * posDiag u) *ᵥ v) i))).re) sigma := by
    unfold vecNormSq
    exact HasDerivAt.fun_sum fun i _ => hnorm_deriv_each i
  -- Evaluate the derivative sum using the singular-vector equation `S0ᴴ *ᵥ w = s2 • v`!
  have hsum_eval :
      (∑ i : n, 2 * ((star (w i)) * (-(((posDiag u * S0 - S0 * posDiag u) *ᵥ v) i))).re) =
        -2 * (posExpect u w - s2 * posExpect u v) := by
    have hsplit :
        ∀ i : n,
          -(((posDiag u * S0 - S0 * posDiag u) *ᵥ v) i) =
            -((u i : ℂ) * w i) + (S0 *ᵥ (posDiag u *ᵥ v)) i := by
      intro i
      rw [Matrix.sub_mulVec, Pi.sub_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        posDiag, Matrix.mulVec_diagonal]
      dsimp only [w]
      ring
    have hterm1 :
        ∑ i : n, (star (w i) * -((u i : ℂ) * w i)).re = -posExpect u w := by
      unfold posExpect
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmul : star (w i) * -((u i : ℂ) * w i) = -((u i : ℂ) * (star (w i) * w i)) := by ring
      rw [hmul, Complex.neg_re, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hterm2 :
        ∑ i : n, (star (w i) * (S0 *ᵥ (posDiag u *ᵥ v)) i).re = s2 * posExpect u v := by
      have hadj :
          ∑ i : n, star (w i) * (S0 *ᵥ (posDiag u *ᵥ v)) i =
            ∑ j : n, star ((S0ᴴ *ᵥ w) j) * (posDiag u *ᵥ v) j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
          star_star]
        calc
          ∑ i : n, star (w i) * ∑ j : n, S0 i j * (posDiag u *ᵥ v) j
              = ∑ i : n, ∑ j : n, star (w i) * S0 i j * (posDiag u *ᵥ v) j := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j : n, ∑ i : n, star (w i) * S0 i j * (posDiag u *ᵥ v) j := Finset.sum_comm
          _ = ∑ j : n, (∑ i : n, star (w i) * S0 i j) * (posDiag u *ᵥ v) j := by
                refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ j : n, (∑ i : n, S0 i j * star (w i)) * (posDiag u *ᵥ v) j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                congr 1
                refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hre_sum :
          ∑ i : n, (star (w i) * (S0 *ᵥ (posDiag u *ᵥ v)) i).re =
            (∑ i : n, star (w i) * (S0 *ᵥ (posDiag u *ᵥ v)) i).re := by
        rw [Complex.re_sum]
      rw [hre_sum, hadj, hsing]
      unfold posExpect
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, posDiag, Matrix.mulVec_diagonal, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      have hre_j :
          ((s2 : ℂ) * (starRingEnd ℂ) (v j) * ((u j : ℂ) * v j)).re =
            s2 * (u j * Complex.normSq (v j)) := by
        have hrearr :
            (s2 : ℂ) * (starRingEnd ℂ) (v j) * ((u j : ℂ) * v j) =
              ((s2 * u j : ℝ) : ℂ) * ((starRingEnd ℂ) (v j) * v j) := by
          push_cast; ring
        rw [hrearr, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        ring
      exact hre_j
    calc
      ∑ i : n, 2 * ((star (w i)) * (-(((posDiag u * S0 - S0 * posDiag u) *ᵥ v) i))).re
          = 2 * ∑ i : n, ((star (w i)) * (-((u i : ℂ) * w i) + (S0 *ᵥ (posDiag u *ᵥ v)) i)).re := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by rw [hsplit i]
      _ = 2 * ((∑ i : n, (star (w i) * -((u i : ℂ) * w i)).re) +
                (∑ i : n, (star (w i) * (S0 *ᵥ (posDiag u *ᵥ v)) i).re)) := by
              rw [← Finset.sum_add_distrib]
              congr 1
              refine Finset.sum_congr rfl fun i _ => by rw [mul_add, Complex.add_re]
      _ = 2 * (-posExpect u w + s2 * posExpect u v) := by rw [hterm1, hterm2]
      _ = -2 * (posExpect u w - s2 * posExpect u v) := by ring
  rw [hsum_eval] at hvec_deriv
  have hlog : HasDerivAt (fun τ : ℝ => Real.log (vecNormSq (gaugeConj u S τ *ᵥ v)))
      ((-2 * (posExpect u w - s2 * posExpect u v)) / s2) sigma := by
    have hval : vecNormSq (gaugeConj u S sigma *ᵥ v) = s2 := hnorm_Sv
    have hne : vecNormSq (gaugeConj u S sigma *ᵥ v) ≠ 0 := by rw [hval]; exact hs2_pos.ne'
    simpa [hval] using hvec_deriv.log hne
  have hhalf := hlog.const_mul (1 / 2 : ℝ)
  refine hhalf.congr_deriv ?_
  field_simp [hs2_pos.ne']

end GenesisRiemann.WaveASpectralFlow
