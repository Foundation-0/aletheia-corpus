import Ising.PaperI.Anisotropic.Resolvent.Spectrum
import Ising.PaperI.Anisotropic.Resolvent.Block
import Ising.PaperI.Anisotropic.Resolvent.Split
import Ising.PaperI.Anisotropic.Resolvent.Riesz
import Ising.PaperI.Anisotropic.Resolvent.Second

/-!
# Perturbation of a rank-one projection: spectrum, Riesz projection, logarithm identity

Combined manuscript, proof of Lemma `aniso:rationality`, the resolvent paragraph, for a generic
square complex matrix `T` with `‖T - |e⟩⟨e|‖ ≤ 1/64` in the `ℓ∞` operator norm
(`combRZ_opNorm`). This file is glue: every proof here is complete relative to the locked
statements of `CombRZSpectrum`, `CombRZBlock`, `CombRZSplit`, `CombRZRiesz` and `CombRZSecond`.

* `combRZ_perturbation` (R1): `ξ - T` is invertible with `‖(ξ - T)⁻¹‖ ≤ 16` outside the discs
  `|ξ - 1| < 1/8`, `|ξ| < 1/8`; the spectrum lies in the two discs; the characteristic
  polynomial has exactly one root in the first disc, namely `combRZ_eig T`, and it is simple.
* `combRZ_riesz_projection` (R2): the contour integral `Π = combRZ_riesz T` satisfies `Π² = Π`,
  `Π T = T Π = λ Π`, `tr Π = 1`, `|⟨e|Π|e⟩ - 1| < 1/2` and `‖T^N (1 - Π)‖ ≤ 2 · 4^{-N}`;
  `combRZ_second_resolvent_integral`: `T^N (1 - Π) = (2πi)⁻¹ ∮_{|ξ| = 1/4} ξ^N (ξ - T)⁻¹ dξ`.
* `combRZ_log_identity` (R3): `|λ| ≥ 7/8`, `Z_N = a λ^N (1 + ρ_N)` with
  `|ρ_N| ≤ (1/2)(2/7)^N`, hence `Z_N ≠ 0`, `exp (N Log λ + Log a + E_N) = Z_N` and
  `|E_N| ≤ (2/7)^N` for `E_N = Log (1 + ρ_N)`.

Constants: the paper's `C` is `2` and `C'` is `1`. The principal logarithms are the branches
that are continuous on the polydisc and vanish at the origin, because `|λ - 1| ≤ 1/32`,
`|a - 1| ≤ 1/16` and `|ρ_N| ≤ 1/2` there.
-/

set_option autoImplicit false

open scoped Matrix.Norms.Operator

namespace Ising3D

/-! ### Rank-one projections -/

/-- `v wᵀ` is idempotent when `wᵀ v = 1`. -/
theorem combRZ_vecMulVec_mul_self {ι : Type*} [Fintype ι] (v w : ι → ℂ) (hwv : w ⬝ᵥ v = 1) :
    Matrix.vecMulVec v w * Matrix.vecMulVec v w = Matrix.vecMulVec v w := by
  rw [Matrix.vecMulVec_mul_vecMulVec, hwv, one_smul]

/-- `T (v wᵀ) = λ v wᵀ` for a right eigenvector `v`. -/
theorem combRZ_mul_vecMulVec_eq {ι : Type*} [Fintype ι] (T : Matrix ι ι ℂ) (lam : ℂ)
    (v w : ι → ℂ) (hv : T.mulVec v = lam • v) :
    T * Matrix.vecMulVec v w = lam • Matrix.vecMulVec v w := by
  rw [Matrix.mul_vecMulVec, hv, Matrix.smul_vecMulVec]

/-- `(v wᵀ) T = λ v wᵀ` for a left eigenvector `w`. -/
theorem combRZ_vecMulVec_mul_eq {ι : Type*} [Fintype ι] (T : Matrix ι ι ℂ) (lam : ℂ)
    (v w : ι → ℂ) (hw : Matrix.vecMul w T = lam • w) :
    Matrix.vecMulVec v w * T = lam • Matrix.vecMulVec v w := by
  rw [Matrix.vecMulVec_mul, hw, Matrix.vecMulVec_smul]

/-! ### The splitting and the identification of the contour integral -/

/-- **The rank-one splitting** (from `combRZ_exists_eigen` and `combRZ_split_of_eigen`). If
`‖T - |e⟩⟨e|‖ ≤ 1/64`, there are `λ` with `|λ - 1| ≤ 1/32` and vectors `v`, `w` with
`T v = λ v`, `wᵀ T = λ wᵀ`, `wᵀ v = 1`, `‖v wᵀ - |e⟩⟨e|‖ ≤ 1/16` and `‖T - λ v wᵀ‖ ≤ 1/8`. -/
theorem combRZ_split {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) (T : Matrix ι ι ℂ)
    (hT : combRZ_opNorm (T - Matrix.single e e 1) ≤ 1 / 64) :
    ∃ (lam : ℂ) (v w : ι → ℂ), ‖lam - 1‖ ≤ 1 / 32 ∧ T.mulVec v = lam • v ∧
      Matrix.vecMul w T = lam • w ∧ w ⬝ᵥ v = 1 ∧
      combRZ_opNorm (Matrix.vecMulVec v w - Matrix.single e e 1) ≤ 1 / 16 ∧
      combRZ_opNorm (T - lam • Matrix.vecMulVec v w) ≤ 1 / 8 := by
  obtain ⟨lam, v, u, hlam, hv, hu, hve, hue, hvb, hub⟩ := combRZ_exists_eigen e T hT
  obtain ⟨w, hw, hwv, hP, hQ⟩ :=
    combRZ_split_of_eigen e T hT lam v u hlam hu hve hue hvb hub
  exact ⟨lam, v, w, hlam, hv, hw, hwv, hP, hQ⟩

/-- **The Riesz projection and the eigenvalue, identified.** If `‖T - |e⟩⟨e|‖ ≤ 1/64`, the
contour integral `combRZ_riesz T` is the rank-one projection `v wᵀ` of the splitting, and
`combRZ_eig T = tr (T Π)` is its eigenvalue. -/
theorem combRZ_riesz_spec {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) (T : Matrix ι ι ℂ)
    (hT : combRZ_opNorm (T - Matrix.single e e 1) ≤ 1 / 64) :
    ∃ v w : ι → ℂ, combRZ_riesz T = Matrix.vecMulVec v w ∧ ‖combRZ_eig T - 1‖ ≤ 1 / 32 ∧
      T.mulVec v = combRZ_eig T • v ∧ Matrix.vecMul w T = combRZ_eig T • w ∧ w ⬝ᵥ v = 1 ∧
      combRZ_opNorm (combRZ_riesz T - Matrix.single e e 1) ≤ 1 / 16 ∧
      combRZ_opNorm (T - combRZ_eig T • combRZ_riesz T) ≤ 1 / 8 := by
  obtain ⟨lam, v, w, hlam, hv, hw, hwv, hP, hQ⟩ := combRZ_split e T hT
  have hriesz : combRZ_riesz T = Matrix.vecMulVec v w :=
    combRZ_riesz_eq_of_split T _ lam (lt_of_le_of_lt hlam (by norm_num))
      (combRZ_vecMulVec_mul_self v w hwv) (combRZ_mul_vecMulVec_eq T lam v w hv)
      (combRZ_vecMulVec_mul_eq T lam v w hw) (hQ.trans (by norm_num))
  have heig : combRZ_eig T = lam := by
    rw [combRZ_eig, hriesz, combRZ_mul_vecMulVec_eq T lam v w hv, Matrix.trace_smul,
      Matrix.trace_vecMulVec, dotProduct_comm, hwv, smul_eq_mul, mul_one]
  rw [heig, hriesz]
  exact ⟨v, w, rfl, hlam, hv, hw, hwv, hP, hQ⟩

/-- **Algebra of the Riesz projection.** If `‖T - |e⟩⟨e|‖ ≤ 1/64`, then `Π = combRZ_riesz T`
and `λ = combRZ_eig T` satisfy `Π² = Π`, `T Π = λ Π`, `Π T = λ Π` and `tr Π = 1`. -/
theorem combRZ_riesz_algebra {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) (T : Matrix ι ι ℂ)
    (hT : combRZ_opNorm (T - Matrix.single e e 1) ≤ 1 / 64) :
    combRZ_riesz T * combRZ_riesz T = combRZ_riesz T ∧
      T * combRZ_riesz T = combRZ_eig T • combRZ_riesz T ∧
      combRZ_riesz T * T = combRZ_eig T • combRZ_riesz T ∧
      Matrix.trace (combRZ_riesz T) = 1 := by
  obtain ⟨v, w, hr, -, hv, hw, hwv, -, -⟩ := combRZ_riesz_spec e T hT
  rw [hr]
  exact ⟨combRZ_vecMulVec_mul_self v w hwv, combRZ_mul_vecMulVec_eq T _ v w hv,
    combRZ_vecMulVec_mul_eq T _ v w hw, by rw [Matrix.trace_vecMulVec, dotProduct_comm, hwv]⟩

/-! ### R1: the spectrum -/

/-- **Perturbation of a rank-one projection (R1).** Let `‖T - |e⟩⟨e|‖ ≤ 1/64` in the `ℓ∞`
operator norm. Then:

* for every `ξ` with `|ξ - 1| ≥ 1/8` and `|ξ| ≥ 1/8`, `ξ - T` is invertible and
  `‖(ξ - T)⁻¹‖ ≤ 16` (so the resolvent is uniformly bounded on the circles `|ξ - 1| = 1/4` and
  `|ξ| = 1/4`);
* the spectrum of `T` lies in the union of the open discs `|ξ - 1| < 1/8` and `|ξ| < 1/8`;
* the characteristic polynomial of `T` has exactly one root in the disc `|ξ - 1| < 1/8`;
* that root is `combRZ_eig T`, and it is a simple root. -/
theorem combRZ_perturbation {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) (T : Matrix ι ι ℂ)
    (hT : combRZ_opNorm (T - Matrix.single e e 1) ≤ 1 / 64) :
    (∀ ξ : ℂ, 1 / 8 ≤ ‖ξ - 1‖ → 1 / 8 ≤ ‖ξ‖ →
        IsUnit (ξ • (1 : Matrix ι ι ℂ) - T) ∧ combRZ_opNorm (combRZ_res T ξ) ≤ 16) ∧
      spectrum ℂ T ⊆ Metric.ball 1 (1 / 8) ∪ Metric.ball 0 (1 / 8) ∧
      (∃! lam : ℂ, ‖lam - 1‖ < 1 / 8 ∧ T.charpoly.IsRoot lam) ∧
      ∀ lam : ℂ, ‖lam - 1‖ < 1 / 8 → T.charpoly.IsRoot lam →
        lam = combRZ_eig T ∧ T.charpoly.rootMultiplicity lam = 1 := by
  obtain ⟨v, w, hr, hlam, hv, hw, hwv, -, hQ⟩ := combRZ_riesz_spec e T hT
  rw [hr] at hQ
  obtain ⟨hroot, hmult, hother⟩ :=
    combRZ_charpoly_of_split T (combRZ_eig T) v w hlam hv hw hwv hQ
  have huniq : ∀ lam : ℂ, ‖lam - 1‖ < 1 / 8 → T.charpoly.IsRoot lam → lam = combRZ_eig T := by
    intro lam hl hroot'
    rcases hother lam hroot' with h | h
    · exact h
    · exfalso
      have h1 := norm_sub_norm_le (1 : ℂ) lam
      rw [norm_one, norm_sub_rev] at h1
      linarith
  refine ⟨fun ξ h1 h0 ↦ combRZ_resolvent_bound e T hT ξ h1 h0, ?_, ?_, ?_⟩
  · intro ξ hξ
    by_contra hnot
    rw [Set.mem_union, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, sub_zero,
      not_or, not_lt, not_lt] at hnot
    have hunit := (combRZ_resolvent_bound e T hT ξ hnot.1 hnot.2).1
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hξ
    exact hξ hunit
  · exact ⟨combRZ_eig T, ⟨lt_of_le_of_lt hlam (by norm_num), hroot⟩,
      fun lam h ↦ huniq lam h.1 h.2⟩
  · intro lam hl hroot'
    have h := huniq lam hl hroot'
    subst h
    exact ⟨rfl, hmult⟩

/-! ### R2: the Riesz projection -/

/-- The amplitude is close to `1`: `|⟨e|Π|e⟩ - 1| ≤ 1/16`. -/
theorem combRZ_norm_amp_sub_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι)
    (T : Matrix ι ι ℂ) (hT : combRZ_opNorm (T - Matrix.single e e 1) ≤ 1 / 64) :
    ‖combRZ_amp T e - 1‖ ≤ 1 / 16 := by
  obtain ⟨v, w, -, -, -, -, -, hP, -⟩ := combRZ_riesz_spec e T hT
  have h := combRZ_norm_apply_le_opNorm (combRZ_riesz T - Matrix.single e e 1) e e
  rw [Matrix.sub_apply, Matrix.single_apply_same] at h
  exact h.trans hP

/-- **Decay of the complement of the Riesz projection**, sharp form:
`‖T^N (1 - Π)‖ ≤ 2 · 8^{-N}` and `|(T^N (1 - Π)) e e| ≤ (1/16) · 8^{-N}`. -/
theorem combRZ_pow_mul_compl_riesz_le {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι)
    (T : Matrix ι ι ℂ) (hT : combRZ_opNorm (T - Matrix.single e e 1) ≤ 1 / 64) (N : ℕ) :
    combRZ_opNorm (T ^ N * (1 - combRZ_riesz T)) ≤ 2 * (1 / 8) ^ N ∧
      ‖(T ^ N * (1 - combRZ_riesz T)) e e‖ ≤ 1 / 16 * (1 / 8) ^ N := by
  obtain ⟨hPP, hTP, hPT, -⟩ := combRZ_riesz_algebra e T hT
  obtain ⟨v, w, -, -, -, -, -, hP, hQ⟩ := combRZ_riesz_spec e T hT
  exact combRZ_pow_mul_compl_le e T _ _ hPP hTP hPT hP hQ N

/-- **The Riesz projection (R2).** Let `‖T - |e⟩⟨e|‖ ≤ 1/64` in the `ℓ∞` operator norm, let
`Π = (2πi)⁻¹ ∮_{|ξ - 1| = 1/4} (ξ - T)⁻¹ dξ` (`combRZ_riesz T`) and `λ = combRZ_eig T`. Then
`Π² = Π`, `Π T = λ Π`, `T Π = λ Π`, `tr Π = 1`, `|λ - 1| < 1/8`, `λ` is a root of the
characteristic polynomial, `|⟨e|Π|e⟩ - 1| < 1/2`, and `‖T^N (1 - Π)‖ ≤ 2 · 4^{-N}` for all `N`
(the paper's constant `C` is `2`). -/
theorem combRZ_riesz_projection {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι)
    (T : Matrix ι ι ℂ) (hT : combRZ_opNorm (T - Matrix.single e e 1) ≤ 1 / 64) :
    combRZ_riesz T * combRZ_riesz T = combRZ_riesz T ∧
      combRZ_riesz T * T = combRZ_eig T • combRZ_riesz T ∧
      T * combRZ_riesz T = combRZ_eig T • combRZ_riesz T ∧
      Matrix.trace (combRZ_riesz T) = 1 ∧ ‖combRZ_eig T - 1‖ < 1 / 8 ∧
      T.charpoly.IsRoot (combRZ_eig T) ∧ ‖combRZ_amp T e - 1‖ < 1 / 2 ∧
      ∀ N : ℕ, combRZ_opNorm (T ^ N * (1 - combRZ_riesz T)) ≤ 2 * (1 / 4) ^ N := by
  obtain ⟨hPP, hTP, hPT, htr⟩ := combRZ_riesz_algebra e T hT
  obtain ⟨-, -, ⟨lam, ⟨hl, hroot⟩, -⟩, hsimple⟩ := combRZ_perturbation e T hT
  obtain ⟨rfl, -⟩ := hsimple lam hl hroot
  refine ⟨hPP, hPT, hTP, htr, hl, hroot,
    lt_of_le_of_lt (combRZ_norm_amp_sub_one_le e T hT) (by norm_num), fun N ↦ ?_⟩
  refine (combRZ_pow_mul_compl_riesz_le e T hT N).1.trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) N) (by norm_num)

/-- **The second resolvent integral.** If `‖T - |e⟩⟨e|‖ ≤ 1/64`, then for all `N`
`T^N (1 - Π) = (2πi)⁻¹ ∮_{|ξ| = 1/4} ξ^N (ξ - T)⁻¹ dξ`, entry by entry. With
`combRZ_perturbation` (`‖(ξ - T)⁻¹‖ ≤ 16` on that circle) this is the paper's route to
`‖T^N (1 - Π)‖ ≤ C 4^{-N}`. -/
theorem combRZ_second_resolvent_integral {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι)
    (T : Matrix ι ι ℂ) (hT : combRZ_opNorm (T - Matrix.single e e 1) ≤ 1 / 64) (N : ℕ)
    (i j : ι) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ ξ in C((0 : ℂ), 1 / 4), ξ ^ N * combRZ_res T ξ i j =
      (T ^ N * (1 - combRZ_riesz T)) i j := by
  obtain ⟨hPP, hTP, hPT, -⟩ := combRZ_riesz_algebra e T hT
  obtain ⟨v, w, -, hlam, -, -, -, -, hQ⟩ := combRZ_riesz_spec e T hT
  have hl : 1 / 2 ≤ ‖combRZ_eig T‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (combRZ_eig T)
    rw [norm_one, norm_sub_rev] at h1
    linarith
  exact combRZ_second_integral_of_split T _ _ hl hPP hTP hPT hQ N i j

/-! ### R3: the logarithm identity -/

/-- `|λ - 1| ≤ 1/32` for the eigenvalue `λ = combRZ_eig T`. -/
theorem combRZ_norm_eig_sub_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι)
    (T : Matrix ι ι ℂ) (hT : combRZ_opNorm (T - Matrix.single e e 1) ≤ 1 / 64) :
    ‖combRZ_eig T - 1‖ ≤ 1 / 32 := by
  obtain ⟨v, w, -, hlam, -, -, -, -, -⟩ := combRZ_riesz_spec e T hT
  exact hlam

/-- `|λ| ≥ 31/32` for the eigenvalue `λ = combRZ_eig T`. -/
theorem combRZ_norm_eig_ge {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) (T : Matrix ι ι ℂ)
    (hT : combRZ_opNorm (T - Matrix.single e e 1) ≤ 1 / 64) : 31 / 32 ≤ ‖combRZ_eig T‖ := by
  obtain ⟨v, w, -, hlam, -, -, -, -, -⟩ := combRZ_riesz_spec e T hT
  have h1 := norm_sub_norm_le (1 : ℂ) (combRZ_eig T)
  rw [norm_one, norm_sub_rev] at h1
  linarith

/-- `|a| ≥ 15/16` for the amplitude `a = ⟨e|Π|e⟩`. -/
theorem combRZ_norm_amp_ge {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) (T : Matrix ι ι ℂ)
    (hT : combRZ_opNorm (T - Matrix.single e e 1) ≤ 1 / 64) : 15 / 16 ≤ ‖combRZ_amp T e‖ := by
  have h := combRZ_norm_amp_sub_one_le e T hT
  have h1 := norm_sub_norm_le (1 : ℂ) (combRZ_amp T e)
  rw [norm_one, norm_sub_rev] at h1
  linarith

/-- `Z_N = a λ^N + (T^N (1 - Π)) e e`: the splitting of `Z_N = ⟨e|T^N|e⟩`. -/
theorem combRZ_pow_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) (T : Matrix ι ι ℂ)
    (hT : combRZ_opNorm (T - Matrix.single e e 1) ≤ 1 / 64) (N : ℕ) :
    (T ^ N) e e =
      combRZ_amp T e * combRZ_eig T ^ N + (T ^ N * (1 - combRZ_riesz T)) e e := by
  obtain ⟨-, hTP, -, -⟩ := combRZ_riesz_algebra e T hT
  have h1 : T ^ N = T ^ N * combRZ_riesz T + T ^ N * (1 - combRZ_riesz T) := by
    rw [mul_sub, mul_one, add_sub_cancel]
  have h2 := combRZ_pow_mul_proj T _ _ hTP N
  conv_lhs => rw [h1, h2]
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, combRZ_amp, mul_comm]

/-- The relative remainder: `|ρ_N| ≤ (1/15) · 7^{-N}`, and `ρ_N` times `a λ^N` is the entry
`(T^N (1 - Π)) e e`. -/
theorem combRZ_norm_rho_le {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) (T : Matrix ι ι ℂ)
    (hT : combRZ_opNorm (T - Matrix.single e e 1) ≤ 1 / 64) (N : ℕ) :
    ‖combRZ_rho T e N‖ ≤ 1 / 15 * (1 / 7) ^ N := by
  have ha := combRZ_norm_amp_ge e T hT
  have hl := combRZ_norm_eig_ge e T hT
  have hr := (combRZ_pow_mul_compl_riesz_le e T hT N).2
  have ha0 : combRZ_amp T e ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha
    linarith
  have hl0 : combRZ_eig T ≠ 0 := by
    intro h
    rw [h, norm_zero] at hl
    linarith
  have hrho : combRZ_rho T e N =
      (T ^ N * (1 - combRZ_riesz T)) e e / (combRZ_amp T e * combRZ_eig T ^ N) := by
    rw [combRZ_rho, combRZ_pow_apply_eq e T hT N]
    field_simp
    ring
  have hden : 15 / 16 * (7 / 8 : ℝ) ^ N ≤ ‖combRZ_amp T e‖ * ‖combRZ_eig T‖ ^ N :=
    mul_le_mul ha (pow_le_pow_left₀ (by norm_num) (by linarith) N) (by positivity)
      (norm_nonneg _)
  rw [hrho, norm_div, norm_mul, norm_pow]
  calc ‖(T ^ N * (1 - combRZ_riesz T)) e e‖ / (‖combRZ_amp T e‖ * ‖combRZ_eig T‖ ^ N)
      ≤ (1 / 16 * (1 / 8) ^ N) / (15 / 16 * (7 / 8 : ℝ) ^ N) :=
        div_le_div₀ (by positivity) hr (by positivity) hden
    _ = 1 / 15 * (1 / 7) ^ N := by
        have h7 : ((1 : ℝ) / 8) ^ N = (1 / 7) ^ N * (7 / 8) ^ N := by
          rw [← mul_pow]
          norm_num
        rw [h7]
        have hpos : (0 : ℝ) < (7 / 8) ^ N := by positivity
        field_simp

/-- **The logarithm identity (R3).** Let `‖T - |e⟩⟨e|‖ ≤ 1/64`, `λ = combRZ_eig T`,
`a = ⟨e|Π|e⟩`, `Z_N = ⟨e|T^N|e⟩`, `ρ_N = Z_N / (a λ^N) - 1` and `E_N = Log (1 + ρ_N)`. Then
`|λ| ≥ 7/8`, `Z_N = a λ^N (1 + ρ_N)`, `|ρ_N| ≤ (1/2)(2/7)^N`, `Z_N ≠ 0`,
`exp (N Log λ + Log a + E_N) = Z_N` and `|E_N| ≤ (2/7)^N` (the paper's
`log Z_N = N Λ + log a + E_N`, `|E_N| ≤ C' (2/7)^N`, with `C' = 1`). The principal logarithms
are the branches continuous on the polydisc and vanishing at the origin, since
`|λ - 1| ≤ 1/32`, `|a - 1| ≤ 1/16` and `|ρ_N| ≤ 1/2`. -/
theorem combRZ_log_identity {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) (T : Matrix ι ι ℂ)
    (hT : combRZ_opNorm (T - Matrix.single e e 1) ≤ 1 / 64) (N : ℕ) :
    7 / 8 ≤ ‖combRZ_eig T‖ ∧
      (T ^ N) e e = combRZ_amp T e * combRZ_eig T ^ N * (1 + combRZ_rho T e N) ∧
      ‖combRZ_rho T e N‖ ≤ 1 / 2 * (2 / 7) ^ N ∧ (T ^ N) e e ≠ 0 ∧
      Complex.exp (N * Complex.log (combRZ_eig T) + Complex.log (combRZ_amp T e) +
        combRZ_err T e N) = (T ^ N) e e ∧
      ‖combRZ_err T e N‖ ≤ (2 / 7) ^ N := by
  have ha := combRZ_norm_amp_ge e T hT
  have hl := combRZ_norm_eig_ge e T hT
  have ha0 : combRZ_amp T e ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha
    linarith
  have hl0 : combRZ_eig T ≠ 0 := by
    intro h
    rw [h, norm_zero] at hl
    linarith
  have hZ : (T ^ N) e e = combRZ_amp T e * combRZ_eig T ^ N * (1 + combRZ_rho T e N) := by
    rw [combRZ_rho]
    field_simp
    ring
  have hrho : ‖combRZ_rho T e N‖ ≤ 1 / 2 * (2 / 7) ^ N := by
    refine (combRZ_norm_rho_le e T hT N).trans ?_
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) N)
      (by positivity) (by norm_num)
  have hpow : ((2 : ℝ) / 7) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hhalf : ‖combRZ_rho T e N‖ ≤ 1 / 2 := by linarith
  have h1 : 1 + combRZ_rho T e N ≠ 0 := by
    intro h
    have h' : combRZ_rho T e N = -1 := by linear_combination h
    rw [h', norm_neg, norm_one] at hhalf
    linarith
  refine ⟨by linarith, hZ, hrho, ?_, ?_, ?_⟩
  · rw [hZ]
    exact mul_ne_zero (mul_ne_zero ha0 (pow_ne_zero N hl0)) h1
  · rw [combRZ_err, Complex.exp_add, Complex.exp_add, Complex.exp_natCast_mul,
      Complex.exp_log hl0, Complex.exp_log ha0, Complex.exp_log h1]
    conv_rhs => rw [hZ]
    ring
  · rw [combRZ_err]
    refine (Complex.norm_log_one_add_half_le_self hhalf).trans ?_
    have hpos : (0 : ℝ) ≤ (2 / 7) ^ N := by positivity
    linarith

/-! ### The base point `T = |e⟩⟨e|` -/

/-- At `T = |e⟩⟨e|` the Riesz projection is `|e⟩⟨e|`. -/
theorem combRZ_riesz_single {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) :
    combRZ_riesz (Matrix.single e e (1 : ℂ)) = Matrix.single e e 1 := by
  have hEE : Matrix.single e e (1 : ℂ) * Matrix.single e e 1 = Matrix.single e e 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  refine combRZ_riesz_eq_of_split _ _ 1 (by norm_num) hEE (by rw [hEE, one_smul])
    (by rw [hEE, one_smul]) ?_
  rw [one_smul, sub_self, combRZ_opNorm, norm_zero]
  norm_num

/-- At `T = |e⟩⟨e|` the eigenvalue is `1`. -/
theorem combRZ_eig_single {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) :
    combRZ_eig (Matrix.single e e (1 : ℂ)) = 1 := by
  rw [combRZ_eig, combRZ_riesz_single, Matrix.single_mul_single_same, mul_one,
    Matrix.trace_single_eq_same]

/-- At `T = |e⟩⟨e|` the amplitude is `1`. -/
theorem combRZ_amp_single {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) :
    combRZ_amp (Matrix.single e e (1 : ℂ)) e = 1 := by
  rw [combRZ_amp, combRZ_riesz_single, Matrix.single_apply_same]

/-- At `T = |e⟩⟨e|` the error term vanishes. -/
theorem combRZ_err_single {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) (N : ℕ) :
    combRZ_err (Matrix.single e e (1 : ℂ)) e N = 0 := by
  have hEE : IsIdempotentElem (Matrix.single e e (1 : ℂ)) := by
    rw [IsIdempotentElem, Matrix.single_mul_single_same, mul_one]
  have hZ : (Matrix.single e e (1 : ℂ) ^ N) e e = 1 := by
    cases N with
    | zero => rw [pow_zero, Matrix.one_apply_eq]
    | succ n => rw [hEE.pow_succ_eq, Matrix.single_apply_same]
  rw [combRZ_err, combRZ_rho, hZ, combRZ_amp_single, combRZ_eig_single, one_pow, mul_one,
    div_one, sub_self, add_zero, Complex.log_one]

end Ising3D
