import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open scoped Matrix ComplexOrder
namespace AvianSync

theorem exists_complex_sqrt (D : ℂ) : ∃ w : ℂ, w ^ 2 = D := by
  refine ⟨(√‖D‖ : ℝ) * Complex.exp ((D.arg / 2 : ℝ) * Complex.I), ?_⟩
  rw [mul_pow, ← Complex.exp_nat_mul]
  have h1 : ((√‖D‖ : ℝ) : ℂ) ^ 2 = (‖D‖ : ℂ) := by
    exact_mod_cast Real.sq_sqrt (norm_nonneg D)
  have h2 : ((2 : ℕ) : ℂ) * (((D.arg / 2 : ℝ) : ℂ) * Complex.I) = D.arg * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.norm_mul_exp_arg_mul_I]

/-- Off the closed negative axis there is exactly one decaying square root. -/
theorem decaying_root_exists_unique {D : ℂ} (hD : 0 < D.re ∨ D.im ≠ 0) :
    ∃! g : ℂ, g ^ 2 = D ∧ 0 < g.re := by
  obtain ⟨w, hw⟩ := exists_complex_sqrt D
  have hr : w.re ≠ 0 := by
    intro h0
    have r1 := congrArg Complex.re hw
    have r2 := congrArg Complex.im hw
    simp [pow_two, h0] at r1 r2
    rcases hD with h | h
    · nlinarith [mul_self_nonneg w.im]
    · exact h r2.symm
  have huniq : ∀ g g' : ℂ, g ^ 2 = D → g' ^ 2 = D → 0 < g.re → 0 < g'.re → g = g' := by
    intro g g' h h' hp hp'
    have : (g - g') * (g + g') = 0 := by linear_combination h - h'
    rcases mul_eq_zero.1 this with h1 | h1
    · exact sub_eq_zero.1 h1
    · have := congrArg Complex.re h1
      simp at this; linarith
  rcases lt_or_gt_of_ne hr with h | h
  · exact ⟨-w, ⟨by rw [neg_sq, hw], by simpa using h⟩,
      fun g hg => huniq _ _ hg.1 (by rw [neg_sq, hw]) hg.2 (by simpa using h)⟩
  · exact ⟨w, ⟨hw, h⟩, fun g hg => huniq _ _ hg.1 hw hg.2 h⟩

theorem re_im_ext {a b c d : ℝ} (h : (a : ℂ) + b * Complex.I = c + d * Complex.I) :
    a = c ∧ b = d := by
  have r1 := congrArg Complex.re h
  have r2 := congrArg Complex.im h
  simp at r1 r2
  exact ⟨r1, r2⟩

/-- `gamma = kappa - i k` solves the telegrapher symbol iff these two real equations hold. -/
theorem telegrapher_symbol_iff {χ η J ω κ k : ℝ} (hJ : J ≠ 0) :
    ((κ : ℂ) - Complex.I * k) ^ 2 = (-(χ * ω ^ 2) - Complex.I * (η * ω)) / J
      ↔ κ ^ 2 - k ^ 2 = -(χ * ω ^ 2 / J) ∧ 2 * κ * k = η * ω / J := by
  have hJ' : (J : ℂ) ≠ 0 := by exact_mod_cast hJ
  have e1 : ((κ : ℂ) - Complex.I * k) ^ 2
      = ((κ ^ 2 - k ^ 2 : ℝ) : ℂ) + ((-(2 * κ * k) : ℝ) : ℂ) * Complex.I := by
    push_cast; linear_combination ((k : ℂ) ^ 2) * Complex.I_sq
  have e2 : (-(χ * ω ^ 2 : ℂ) - Complex.I * (η * ω)) / J
      = ((-(χ * ω ^ 2 / J) : ℝ) : ℂ) + ((-(η * ω / J) : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp; ring
  rw [e1, e2]
  constructor
  · intro h
    obtain ⟨r1, r2⟩ := re_im_ext h
    exact ⟨r1, by linarith⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

/-- Spatial attenuation never exceeds the square root of the critical eigenvalue. -/
theorem attenuation_bound {χ η J ω κ k : ℝ} (hχ : 0 < χ) (hJ : 0 < J) (hω : ω ≠ 0)
    (hκ : 0 < κ) (h1 : κ ^ 2 - k ^ 2 = -(χ * ω ^ 2 / J)) (h2 : 2 * κ * k = η * ω / J) :
    κ ^ 2 < η ^ 2 / (4 * J * χ) := by
  have hω2 : 0 < ω ^ 2 := by positivity
  have hk : k ^ 2 = κ ^ 2 + χ * ω ^ 2 / J := by linarith
  have h3 : 4 * κ ^ 2 * k ^ 2 = η ^ 2 * ω ^ 2 / J ^ 2 := by
    calc _ = (2 * κ * k) ^ 2 := by ring
      _ = _ := by rw [h2]; ring
  rw [hk] at h3
  rw [lt_div_iff₀ (by positivity)]
  have hκ4 : 0 < κ ^ 4 := by positivity
  field_simp at h3
  have h4 : ω ^ 2 * (κ ^ 2 * (4 * J * χ)) < ω ^ 2 * η ^ 2 := by
    have : 0 < 4 * κ ^ 4 * J ^ 2 := by positivity
    nlinarith
  exact lt_of_mul_lt_mul_left h4 hω2.le

/-! One-dimensional kernel -/
/-- Normalised transfer factor. -/
noncomputable def transfer (g : ℂ) (x : ℝ) : ℂ := Complex.exp (-(g * x))

/-- Free-space kernel of `-G'' + g^2 G = delta`. -/
noncomputable def green1 (g : ℂ) (x : ℝ) : ℂ := 1 / (2 * g) * transfer g |x|

theorem transfer_deriv (g : ℂ) (x : ℝ) :
    HasDerivAt (transfer g) (-g * transfer g x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(g * (x : ℂ))) (-(g * 1)) x :=
    ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul g).neg
  refine h1.cexp.congr_deriv ?_
  simp [transfer]; ring

theorem green1_ratio {g : ℂ} (hg : g ≠ 0) (x : ℝ) :
    green1 g x / green1 g 0 = transfer g |x| := by
  simp only [green1, abs_zero]
  have : transfer g 0 = 1 := by simp [transfer]
  rw [this]; field_simp

theorem transfer_add (g : ℂ) (x y : ℝ) : transfer g (x + y) = transfer g x * transfer g y := by
  simp only [transfer]; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Exact factorisation through an intermediate point of an ordered triple. -/
theorem green1_factor {g : ℂ} (hg : g ≠ 0) {x y z : ℝ} (hxy : y ≤ x) (hyz : z ≤ y) :
    green1 g (x - z) / green1 g 0
      = green1 g (x - y) / green1 g 0 * (green1 g (y - z) / green1 g 0) := by
  rw [green1_ratio hg, green1_ratio hg, green1_ratio hg, abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), ← transfer_add]
  congr 1; ring

/-- Off the ordered triple the defect is `exp(-2 g min(p,q))`, never one. -/
theorem green1_backtrack_defect {g : ℂ} (hg : 0 < g.re) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    transfer g |p| * transfer g |-q| = transfer g |p - q| * transfer g (2 * min p q) ∧
      transfer g |p| * transfer g |-q| ≠ transfer g |p - q| := by
  have hmin : 0 < min p q := lt_min hp hq
  have e : |p| + |-q| = |p - q| + 2 * min p q := by
    rw [abs_neg, abs_of_pos hp, abs_of_pos hq]
    rcases le_total p q with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  have h1 : transfer g |p| * transfer g |-q| = transfer g |p - q| * transfer g (2 * min p q) := by
    rw [← transfer_add, ← transfer_add, e]
  refine ⟨h1, fun h2 => ?_⟩
  rw [h1] at h2
  have hne : transfer g |p - q| ≠ 0 := Complex.exp_ne_zero _
  have h3 : transfer g (2 * min p q) = 1 := mul_left_cancel₀ hne (by rw [h2, mul_one])
  have h4 := congrArg norm h3
  rw [transfer, Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at h4
  simp at h4
  rcases h4 with h | h
  · linarith
  · linarith

/-- Weak form: `integral G (-phi'' + g^2 phi) = phi 0` for `phi` flat at both ends. -/
theorem green1_weak {g : ℂ} (hg : g ≠ 0) {R : ℝ} (hR : 0 < R) {φ φ' φ'' : ℝ → ℂ}
    (h1 : ∀ x, HasDerivAt φ (φ' x) x) (h2 : ∀ x, HasDerivAt φ' (φ'' x) x)
    (hc : Continuous φ'') (e1 : φ R = 0) (e2 : φ' R = 0) (e3 : φ (-R) = 0) (e4 : φ' (-R) = 0) :
    ∫ x in (-R)..R, green1 g x * (-φ'' x + g ^ 2 * φ x) = φ 0 := by
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have ct : Continuous (transfer g) :=
    continuous_iff_continuousAt.2 fun x => (transfer_deriv g x).continuousAt
  have cG : Continuous (green1 g) := by
    unfold green1; exact continuous_const.mul (ct.comp continuous_abs)
  have cI : Continuous fun x => green1 g x * (-φ'' x + g ^ 2 * φ x) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (cI.intervalIntegrable _ _) (cI.intervalIntegrable _ _)]
  have right : ∫ x in (0 : ℝ)..R, green1 g x * (-φ'' x + g ^ 2 * φ x)
      = 1 / (2 * g) * φ' 0 + 1 / 2 * φ 0 := by
    have hd : ∀ x, HasDerivAt
        (fun x => 1 / (2 * g) * (-(transfer g x * φ' x) - g * (transfer g x * φ x)))
        (1 / (2 * g) * transfer g x * (-φ'' x + g ^ 2 * φ x)) x := by
      intro x
      have a := (transfer_deriv g x).fun_mul (h2 x)
      have b := (transfer_deriv g x).fun_mul (h1 x)
      refine ((a.fun_neg.fun_sub (b.const_mul g)).const_mul (1 / (2 * g))).congr_deriv ?_
      ring
    have hcongr : ∫ x in (0 : ℝ)..R, green1 g x * (-φ'' x + g ^ 2 * φ x)
        = ∫ x in (0 : ℝ)..R, 1 / (2 * g) * transfer g x * (-φ'' x + g ^ 2 * φ x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hR.le] at hx
      simp only [green1, abs_of_nonneg hx.1]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _), e1, e2]
    have : transfer g 0 = 1 := by simp [transfer]
    rw [this]; field_simp; ring
  have left : ∫ x in (-R)..0, green1 g x * (-φ'' x + g ^ 2 * φ x)
      = -(1 / (2 * g) * φ' 0) + 1 / 2 * φ 0 := by
    have hd : ∀ x, HasDerivAt
        (fun x => 1 / (2 * g) * (-(transfer (-g) x * φ' x) + g * (transfer (-g) x * φ x)))
        (1 / (2 * g) * transfer (-g) x * (-φ'' x + g ^ 2 * φ x)) x := by
      intro x
      have a := (transfer_deriv (-g) x).fun_mul (h2 x)
      have b := (transfer_deriv (-g) x).fun_mul (h1 x)
      refine ((a.fun_neg.fun_add (b.const_mul g)).const_mul (1 / (2 * g))).congr_deriv ?_
      ring
    have hcongr : ∫ x in (-R)..0, green1 g x * (-φ'' x + g ^ 2 * φ x)
        = ∫ x in (-R)..0, 1 / (2 * g) * transfer (-g) x * (-φ'' x + g ^ 2 * φ x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      simp only [green1, abs_of_nonpos hx.2, transfer]
      congr 3; push_cast; ring
    have ct' : Continuous (transfer (-g)) :=
      continuous_iff_continuousAt.2 fun x => (transfer_deriv (-g) x).continuousAt
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _), e3, e4]
    have : transfer (-g) 0 = 1 := by simp [transfer]
    rw [this]; field_simp; ring
  rw [left, right]; ring

/-! Loxodromic subgroup -/
/-- Diagonal lift with multiplier `exp z`. -/
noncomputable def loxo (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (z / 2), 0; 0, Complex.exp (-(z / 2))]

theorem loxo_det (z : ℂ) : (loxo z).det = 1 := by
  rw [loxo, Matrix.det_fin_two_of, ← Complex.exp_add]; simp

theorem loxo_add (z w : ℂ) : loxo (z + w) = loxo z * loxo w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [loxo, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> ring_nf

/-- Moebius action of `loxo z` is multiplication by `exp z`. -/
theorem loxo_action (z m : ℂ) :
    (loxo z 0 0 * m + loxo z 0 1) / (loxo z 1 0 * m + loxo z 1 1) = Complex.exp z * m := by
  have h : Complex.exp z = Complex.exp (z / 2) * Complex.exp (z / 2) := by
    rw [← Complex.exp_add]; ring_nf
  simp [loxo, Complex.exp_neg, h]; ring

/-- The normalised one-dimensional kernel is the loxodromic multiplier with radial rate
`-kappa` and twist `k`. -/
theorem green1_is_loxodromic {κ k : ℝ} (hκ : κ ≠ 0) {x : ℝ} (hx : 0 ≤ x) (m : ℂ) :
    green1 (κ - Complex.I * k) x / green1 (κ - Complex.I * k) 0 * m
      = (loxo (x * (-κ + Complex.I * k)) 0 0 * m + loxo (x * (-κ + Complex.I * k)) 0 1)
        / (loxo (x * (-κ + Complex.I * k)) 1 0 * m + loxo (x * (-κ + Complex.I * k)) 1 1) := by
  have hg : (κ : ℂ) - Complex.I * k ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hκ this
  rw [loxo_action, green1_ratio hg, abs_of_nonneg hx, transfer]
  congr 2; ring

/-! Three dimensions -/
noncomputable def green3 (g : ℂ) (r : ℝ) : ℂ := Complex.exp (-(g * r)) / (4 * Real.pi * r)

/-- `r G` satisfies the one-dimensional equation, so `G'' + (2/r) G' = g^2 G`. -/
theorem green3_radial (g : ℂ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => transfer g r / (4 * Real.pi)) (-g * transfer g r / (4 * Real.pi)) r ∧
      HasDerivAt (fun r : ℝ => -g * transfer g r / (4 * Real.pi))
        (g ^ 2 * (transfer g r / (4 * Real.pi))) r := by
  refine ⟨(transfer_deriv g r).div_const _, ?_⟩
  refine (((transfer_deriv g r).const_mul (-g)).div_const _).congr_deriv ?_
  ring

theorem green3_defect (g : ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    green3 g (r + s) = (4 * Real.pi * (r * s / (r + s) : ℝ)) * (green3 g r * green3 g s) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h2 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h3 : (r : ℂ) + s ≠ 0 := by exact_mod_cast (add_pos hr hs).ne'
  have e : Complex.exp (-(g * ((r + s : ℝ) : ℂ)))
      = Complex.exp (-(g * r)) * Complex.exp (-(g * s)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [green3]
  rw [e]; push_cast; field_simp

/-- Cauchy kernel: no nontrivial finite combination vanishes at `N` further points. -/
theorem cauchy_kernel_injective {n : Type*} [Fintype n] [DecidableEq n] {r s : n → ℝ}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) (hri : Function.Injective r)
    (hsi : Function.Injective s) {c : n → ℂ}
    (h : ∀ i, ∑ j, c j / ((r i : ℂ) + s j) = 0) : c = 0 := by
  classical
  let P : Polynomial ℂ := ∑ j, Polynomial.C (c j) *
    ∏ l ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (s l : ℂ))
  have hdeg : P.degree < (Finset.univ : Finset n).card := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (by exact_mod_cast WithBot.bot_lt_coe _)]
    intro j _
    by_cases hcj : c j = 0
    · rw [hcj, Polynomial.C_0, zero_mul, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    rw [Polynomial.degree_C_mul hcj, Polynomial.degree_prod]
    simp only [Polynomial.degree_X_add_C, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_erase_lt_of_mem (Finset.mem_univ j)
  have hne : ∀ i j, (r i : ℂ) + s j ≠ 0 := fun i j => by
    exact_mod_cast (add_pos (hr i) (hs j)).ne'
  have hz : ∀ i, P.eval (r i : ℂ) = 0 := by
    intro i
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
    have : ∀ j, c j * ∏ l ∈ Finset.univ.erase j, ((r i : ℂ) + s l)
        = (∏ l, ((r i : ℂ) + s l)) * (c j / ((r i : ℂ) + s j)) := by
      intro j
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      field_simp [hne i j]
    simp only [this, ← Finset.mul_sum, h i, mul_zero]
  have hP : P = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s := Finset.univ)
      (v := fun i => (r i : ℂ)) ?_ hdeg fun i _ => hz i
    intro a _ b _ hab
    exact hri (Complex.ofReal_injective hab)
  funext j
  have h1 := congrArg (Polynomial.eval (-(s j : ℂ))) hP
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_zero] at h1
  rw [Finset.sum_eq_single j] at h1
  · refine (mul_eq_zero.1 h1).resolve_right ?_
    refine Finset.prod_ne_zero_iff.2 ?_
    intro l hl
    have : l ≠ j := (Finset.mem_erase.1 hl).1
    intro h2
    have h3 : (s l : ℂ) = s j := by linear_combination h2
    exact this (hsi (by exact_mod_cast h3))
  · intro b _ hb
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hb.symm, Finset.mem_univ j⟩) (by ring), mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- The spherical kernel has full rank on every pair of `N`-point sets, so no finite-state
transfer (rank one or otherwise) reproduces it. -/
theorem green3_full_rank {n : Type*} [Fintype n] [DecidableEq n] (g : ℂ) {r s : n → ℝ}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) (hri : Function.Injective r)
    (hsi : Function.Injective s) {c : n → ℂ}
    (h : ∀ i, ∑ j, green3 g (r i + s j) * c j = 0) : c = 0 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have key : (fun j => c j * Complex.exp (-(g * s j))) = 0 := by
    refine cauchy_kernel_injective hr hs hri hsi fun i => ?_
    have h1 : ∑ j, green3 g (r i + s j) * c j
        = Complex.exp (-(g * r i)) / (4 * Real.pi)
          * ∑ j, c j * Complex.exp (-(g * s j)) / ((r i : ℂ) + s j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h3 : (r i : ℂ) + s j ≠ 0 := by exact_mod_cast (add_pos (hr i) (hs j)).ne'
      have e : Complex.exp (-(g * ((r i + s j : ℝ) : ℂ)))
          = Complex.exp (-(g * r i)) * Complex.exp (-(g * s j)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      simp only [green3]; rw [e]; push_cast; field_simp
    rw [h i] at h1
    refine (mul_eq_zero.1 h1.symm).resolve_left ?_
    exact div_ne_zero (Complex.exp_ne_zero _) (by simp [hπ])
  funext j
  have := congrFun key j
  simpa [Complex.exp_ne_zero] using this

/-- In particular it is not a product of a function of `r` and a function of `s`. -/
theorem green3_not_separable (g : ℂ) (a b : ℝ → ℂ) :
    ¬ ∀ r s : ℝ, 0 < r → 0 < s → green3 g (r + s) = a r * b s := by
  intro h
  have := green3_full_rank (n := Fin 2) g (r := ![1, 2]) (s := ![1, 2])
    (c := ![b 2, -b 1])
    (by intro i; fin_cases i <;> simp) (by intro i; fin_cases i <;> simp)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    (by
      intro i
      have hi : 0 < (![1, 2] : Fin 2 → ℝ) i := by fin_cases i <;> simp
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h _ 1 hi one_pos, h _ 2 hi two_pos]; ring)
  have h0 : b 2 = 0 := by simpa using congrFun this 0
  have h1 := h 1 2 one_pos two_pos
  rw [h0, mul_zero] at h1
  refine absurd h1 ?_
  simp only [green3]
  refine div_ne_zero (Complex.exp_ne_zero _) ?_
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  refine mul_ne_zero (mul_ne_zero (by norm_num) hπ) (by norm_num)

/-! Inner-product obstruction -/
theorem unitary_obstruction {n : Type*} [Fintype n] {A P : Matrix n n ℂ} (hP : P.PosDef)
    (hA : Aᴴ * P * A = P) {z : ℂ} {x : n → ℂ} (hx : x ≠ 0) (hz : A *ᵥ x = z • x) : ‖z‖ = 1 := by
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.1 hP).2 hx
  set q := star x ⬝ᵥ (P *ᵥ x) with hq
  have e : star x ⬝ᵥ ((Aᴴ * P * A) *ᵥ x) = (star z * z) * q := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec, hz, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc]
  rw [hA, ← hq] at e
  have h1 : star z * z = 1 := by
    have : (star z * z - 1) * q = 0 := by linear_combination -e
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hpos.ne')
  have h2 : ((‖z‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl
  have h3 : ‖z‖ ^ 2 = 1 := by exact_mod_cast h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h3

theorem loxodromic_no_inner_product {z : ℂ} (hz : z.re ≠ 0) :
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.PosDef ∧ (loxo z)ᴴ * P * loxo z = P := by
  rintro ⟨P, hP, hA⟩
  have h := unitary_obstruction hP hA (x := ![1, 0]) (z := Complex.exp (z / 2))
    (by intro h; simpa using congrFun h 0)
    (by ext i; fin_cases i <;> simp [loxo, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  rw [Complex.norm_exp, Real.exp_eq_one_iff] at h
  simp at h; exact hz h

/-- Unit-modulus eigenvalues do not suffice: a parabolic element is also excluded. -/
theorem parabolic_no_inner_product :
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.PosDef ∧ !![1, 1; 0, 1]ᴴ * P * !![1, 1; 0, 1] = P := by
  rintro ⟨P, hP, hA⟩
  have h01 := congrFun (congrFun hA 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h01
  have := hP.diag_pos (i := 0)
  rw [h01] at this
  exact lt_irrefl _ this

/-- With twist, not even an indefinite sesquilinear form on the plane survives. -/
theorem twisted_loxodromic_no_form {z : ℂ} (hz : z.re ≠ 0)
    (ht : Complex.exp (Complex.I * z.im) ≠ 1) {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : (loxo z)ᴴ * P * loxo z = P) : P = 0 := by
  have key : ∀ (p w : ℂ), Complex.exp w ≠ 1 → Complex.exp w * p = p → p = 0 := by
    intro p w hw h
    have : (Complex.exp w - 1) * p = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hw)
  have hre : ∀ x : ℝ, x ≠ 0 → Complex.exp (x : ℂ) ≠ 1 := by
    intro x hx h
    rw [← Complex.ofReal_exp] at h
    exact hx ((Real.exp_eq_one_iff x).1 (by exact_mod_cast h))
  have a00 := congrFun (congrFun hA 0) 0
  have a01 := congrFun (congrFun hA 0) 1
  have a10 := congrFun (congrFun hA 1) 0
  have a11 := congrFun (congrFun hA 1) 1
  simp only [loxo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one,
    Complex.star_def, map_zero, zero_mul, mul_zero, add_zero, zero_add,
    ← Complex.exp_conj] at a00 a01 a10 a11
  have hc : (starRingEnd ℂ) (z / 2) = (starRingEnd ℂ) z / 2 := by rw [map_div₀, map_ofNat]
  rw [hc] at a00 a01
  rw [map_neg, hc] at a10 a11
  have b00 : P 0 0 = 0 := key _ (z.re : ℂ) (hre _ hz) (by
    conv_rhs => rw [← a00]
    rw [mul_right_comm, ← Complex.exp_add]; congr 2
    apply Complex.ext <;> simp; ring)
  have b11 : P 1 1 = 0 := key _ ((-z.re : ℝ) : ℂ) (hre _ (neg_ne_zero.2 hz)) (by
    conv_rhs => rw [← a11]
    rw [mul_right_comm, ← Complex.exp_add]; congr 2
    apply Complex.ext <;> simp <;> ring)
  have b10 : P 1 0 = 0 := key _ (Complex.I * z.im) ht (by
    conv_rhs => rw [← a10]
    rw [mul_right_comm, ← Complex.exp_add]; congr 2
    apply Complex.ext <;> simp; ring)
  have b01 : P 0 1 = 0 := by
    have e : Complex.exp (Complex.I * z.im) * P 0 1 = P 0 1 := by
      have e1 : Complex.exp ((starRingEnd ℂ) z / 2) * P 0 1 * Complex.exp (-(z / 2))
          = Complex.exp (-(Complex.I * z.im)) * P 0 1 := by
        rw [mul_right_comm, ← Complex.exp_add]; congr 2
        apply Complex.ext <;> simp; ring
      rw [e1] at a01
      conv_lhs => rw [← a01]
      rw [← mul_assoc, ← Complex.exp_add]; simp
    exact key _ _ ht e
  ext i j
  fin_cases i <;> fin_cases j <;> simp [b00, b01, b10, b11]

/-- Congruence by `A` scales the determinant by `|det A|^2`; it is invariant on SL(2,C). -/
theorem hermitian_det_invariant {A X : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det = 1) :
    (A * X * Aᴴ).det = X.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hA]; simp

theorem hermitian_det_minkowski (t x y z : ℝ) :
    (!![(t + z : ℂ), x - y * Complex.I; x + y * Complex.I, t - z]).det
      = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two_of]; push_cast
  linear_combination (y : ℂ) ^ 2 * Complex.I_sq
end AvianSync
