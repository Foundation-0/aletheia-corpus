import ExactKreiss.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Circle Geometry, Chord Bounds, `ℓ²` Cauchy Kernel Sum, and Cyclic Coloring

Provides:
- `angDist`, `unitVec`, `chord_bounds`, `IsSeparated`, `toIco`
- `angDist_triangle`: triangle inequality for `angDist`
- `separated_l2_cauchy_sum`: `∑ j, (s / ‖(1 + t) - unitVec (θ j - φ)‖)² ≤ 33 * π²`
- `separated_card_mul_le`: `E.card * s ≤ 2 * π` for `2 ≤ E.card`
- `separated_cyclic_coloring`: partition an `s`-separated finset into at most
  `min E.card (2 * ⌈r / s⌉)` `r`-separated subsets for `0 < s ≤ r`.
-/

noncomputable section

namespace ExactKreiss

open Real Finset

/-- Angular distance on `ℝ / 2πℤ`, taking values in `[0, π]`. -/
def angDist (θ φ : Real.Angle) : ℝ := |(θ - φ).toReal|

theorem angDist_nonneg (θ φ : Real.Angle) : 0 ≤ angDist θ φ := abs_nonneg _

theorem angDist_le_pi (θ φ : Real.Angle) : angDist θ φ ≤ π := Real.Angle.abs_toReal_le_pi _

@[simp] theorem angDist_self (θ : Real.Angle) : angDist θ θ = 0 := by
  simp [angDist]

theorem angDist_symm (θ φ : Real.Angle) : angDist θ φ = angDist φ θ := by
  unfold angDist
  rw [← neg_sub φ θ]
  exact Real.Angle.abs_toReal_neg _

theorem angDist_eq_zero_iff (θ φ : Real.Angle) : angDist θ φ = 0 ↔ θ = φ := by
  unfold angDist
  rw [abs_eq_zero, Real.Angle.toReal_eq_zero_iff, sub_eq_zero]

theorem angDist_coe_le_abs (x y : ℝ) : angDist (x : Real.Angle) (y : Real.Angle) ≤ |x - y| := by
  unfold angDist
  rw [← Real.Angle.coe_sub]
  by_cases h : |x - y| ≤ π
  · by_cases hneg : x - y = -π
    · rw [hneg, Real.Angle.coe_neg, Real.Angle.abs_toReal_neg, Real.Angle.toReal_pi,
        abs_neg, abs_of_pos pi_pos]
    · have hgt : -π < x - y := by
        rcases lt_or_eq_of_le (abs_le.mp h).1 with hlt | heq
        · exact hlt
        · exact absurd heq.symm hneg
      have hmem : x - y ∈ Set.Ioc (-π) π := ⟨hgt, (abs_le.mp h).2⟩
      rw [Real.Angle.toReal_coe_eq_self_iff.mpr hmem]
  · exact (Real.Angle.abs_toReal_le_pi _).trans (le_of_not_ge h)

theorem angDist_coe_eq_abs_of_le_pi {x y : ℝ} (h : |x - y| ≤ π) :
    angDist (x : Real.Angle) (y : Real.Angle) = |x - y| := by
  unfold angDist
  rw [← Real.Angle.coe_sub]
  by_cases hneg : x - y = -π
  · rw [hneg, Real.Angle.coe_neg, Real.Angle.abs_toReal_neg, Real.Angle.toReal_pi,
      abs_neg, abs_of_pos pi_pos]
  · have hgt : -π < x - y := by
      rcases lt_or_eq_of_le (abs_le.mp h).1 with hlt | heq
      · exact hlt
      · exact absurd heq.symm hneg
    have hmem : x - y ∈ Set.Ioc (-π) π := ⟨hgt, (abs_le.mp h).2⟩
    rw [Real.Angle.toReal_coe_eq_self_iff.mpr hmem]

theorem angDist_triangle (θ φ ψ : Real.Angle) :
    angDist θ ψ ≤ angDist θ φ + angDist φ ψ := by
  have heq : θ - ψ = (((θ - φ).toReal + (φ - ψ).toReal : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add, Real.Angle.coe_toReal, Real.Angle.coe_toReal]
    abel
  have hle : angDist θ ψ ≤ |(θ - φ).toReal + (φ - ψ).toReal| := by
    have h1 := angDist_coe_le_abs ((θ - φ).toReal + (φ - ψ).toReal) 0
    rw [sub_zero] at h1
    change |(θ - ψ).toReal| ≤ _
    rw [heq]
    simpa [angDist] using h1
  exact hle.trans (abs_add_le _ _)

/-- Unit complex number `e^{i θ}` for an angle `θ ∈ ℝ / 2πℤ`. -/
def unitVec (θ : Real.Angle) : ℂ := Complex.exp ((θ.toReal : ℂ) * Complex.I)

theorem unitVec_coe (x : ℝ) : unitVec (x : Real.Angle) = Complex.exp ((x : ℂ) * Complex.I) := by
  unfold unitVec
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.Angle.cos_toReal, Real.Angle.sin_toReal]
  rfl

theorem norm_unitVec (θ : Real.Angle) : ‖unitVec θ‖ = 1 := by
  unfold unitVec
  exact Complex.norm_exp_ofReal_mul_I _

theorem unitVec_ne_zero (θ : Real.Angle) : unitVec θ ≠ 0 := by
  intro h
  have := norm_unitVec θ
  rw [h, norm_zero] at this
  norm_num at this

theorem unitVec_add (θ φ : Real.Angle) : unitVec (θ + φ) = unitVec θ * unitVec φ := by
  induction θ using Real.Angle.induction_on with | _ x =>
  induction φ using Real.Angle.induction_on with | _ y =>
  rw [← Real.Angle.coe_add, unitVec_coe, unitVec_coe, unitVec_coe, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem unitVec_neg (θ : Real.Angle) : unitVec (-θ) = (unitVec θ)⁻¹ := by
  induction θ using Real.Angle.induction_on with | _ x =>
  rw [← Real.Angle.coe_neg, unitVec_coe, unitVec_coe, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem unitVec_conj (θ : Real.Angle) : starRingEnd ℂ (unitVec θ) = unitVec (-θ) := by
  induction θ using Real.Angle.induction_on with | _ x =>
  rw [← Real.Angle.coe_neg, unitVec_coe, unitVec_coe, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem unitVec_sub (θ φ : Real.Angle) : unitVec (θ - φ) = unitVec θ * (unitVec φ)⁻¹ := by
  rw [sub_eq_add_neg, unitVec_add, unitVec_neg]

theorem unitVec_injective : Function.Injective unitVec := by
  intro θ φ h
  have h1 : unitVec (θ - φ) = 1 := by
    rw [unitVec_sub, h, mul_inv_cancel₀ (unitVec_ne_zero φ)]
  unfold unitVec at h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hreal : (θ - φ).toReal = (k : ℝ) * (2 * π) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h' : (((θ - φ).toReal : ℝ) : ℂ) * Complex.I = (((k : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I := by
      push_cast at hk ⊢; linear_combination hk
    exact Complex.ofReal_injective (mul_right_cancel₀ hI h')
  have hcoe : θ - φ = 0 := by
    rw [← Real.Angle.coe_toReal (θ - φ), hreal,
      show (k : ℝ) * (2 * π) = k • (2 * π) by simp [zsmul_eq_mul],
      Real.Angle.coe_zsmul, Real.Angle.coe_two_pi, smul_zero]
  exact sub_eq_zero.mp hcoe

/-- Every unit complex number `u` with `‖u‖ = 1` equals `unitVec (u.arg : Real.Angle)`. -/
theorem unitVec_arg_eq {u : ℂ} (hu : ‖u‖ = 1) : unitVec (u.arg : Real.Angle) = u := by
  rw [unitVec_coe]
  have := Complex.norm_mul_exp_arg_mul_I u
  rw [hu, Complex.ofReal_one, one_mul] at this
  exact this

/-- Norm of `e^{i r} - 1` equals `2 * sin (|r| / 2)` for `|r| ≤ π`. -/
theorem norm_exp_mul_I_sub_one {r : ℝ} (hr : |r| ≤ π) :
    ‖Complex.exp ((r : ℂ) * Complex.I) - 1‖ = 2 * Real.sin (|r| / 2) := by
  have hsq : ‖Complex.exp ((r : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (|r| / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos r = 1 - 2 * Real.sin (r / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (r / 2)
      have h2 := Real.sin_sq_add_cos_sq (r / 2)
      rw [show 2 * (r / 2) = r by ring] at h1
      nlinarith
    have hsc := Real.sin_sq_add_cos_sq r
    have hsin_abs : Real.sin (|r| / 2) ^ 2 = Real.sin (r / 2) ^ 2 := by
      rcases le_total 0 r with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_div, Real.sin_neg, neg_sq]
    rw [mul_pow, hsin_abs]
    nlinarith
  have hsin_nn : 0 ≤ Real.sin (|r| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  nlinarith [norm_nonneg (Complex.exp ((r : ℂ) * Complex.I) - 1)]

/-- Chord bounds: `(2 / π) d ≤ ‖ζ - (1 + s) u‖ ≤ s + d` for `u = e^{i θ}`, `ζ = e^{i φ}`. -/
theorem chord_bounds {s : ℝ} (hs : 0 ≤ s) (θ φ : Real.Angle) :
    (2 / π) * angDist θ φ ≤ ‖unitVec φ - ((1 + s : ℝ) : ℂ) * unitVec θ‖ ∧
    ‖unitVec φ - ((1 + s : ℝ) : ℂ) * unitVec θ‖ ≤ s + angDist θ φ := by
  set r := (θ - φ).toReal
  have hr : |r| ≤ π := Real.Angle.abs_toReal_le_pi _
  have hd : angDist θ φ = |r| := rfl
  have hnorm_eq : ‖unitVec φ - ((1 + s : ℝ) : ℂ) * unitVec θ‖ =
      ‖((1 + s : ℝ) : ℂ) * Complex.exp ((r : ℂ) * Complex.I) - 1‖ := by
    have hfac : unitVec φ - ((1 + s : ℝ) : ℂ) * unitVec θ =
        -unitVec φ * (((1 + s : ℝ) : ℂ) * unitVec (θ - φ) - 1) := by
      rw [unitVec_sub]
      have hne := unitVec_ne_zero φ
      field_simp [hne]
      ring
    rw [hfac, norm_mul, norm_neg, norm_unitVec, one_mul]
    rfl
  rw [hnorm_eq, hd]
  have hchord : ‖Complex.exp ((r : ℂ) * Complex.I) - 1‖ = 2 * Real.sin (|r| / 2) :=
    norm_exp_mul_I_sub_one hr
  constructor
  · have hge : ‖Complex.exp ((r : ℂ) * Complex.I) - 1‖ ≤
        ‖((1 + s : ℝ) : ℂ) * Complex.exp ((r : ℂ) * Complex.I) - 1‖ := by
      have hsq : ‖Complex.exp ((r : ℂ) * Complex.I) - 1‖ ^ 2 ≤
          ‖((1 + s : ℝ) : ℂ) * Complex.exp ((r : ℂ) * Complex.I) - 1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        have hsc' : Real.sin r * Real.sin r + Real.cos r * Real.cos r = 1 := by
          simpa [sq] using Real.sin_sq_add_cos_sq r
        have hcos : Real.cos r ≤ 1 := Real.cos_le_one r
        have hdiff : ((1 + s) * Real.cos r - 1) * ((1 + s) * Real.cos r - 1) +
            (1 + s) * Real.sin r * ((1 + s) * Real.sin r) -
            ((Real.cos r - 1) * (Real.cos r - 1) + Real.sin r * Real.sin r) =
            s * (s + 2 * (1 - Real.cos r)) := by
          linear_combination (2 * s + s ^ 2) * hsc'
        have hnn : 0 ≤ s * (s + 2 * (1 - Real.cos r)) :=
          mul_nonneg hs (by linarith)
        linarith
      nlinarith [norm_nonneg (Complex.exp ((r : ℂ) * Complex.I) - 1),
        norm_nonneg (((1 + s : ℝ) : ℂ) * Complex.exp ((r : ℂ) * Complex.I) - 1)]
    have hsin : (2 / π) * (|r| / 2) ≤ Real.sin (|r| / 2) :=
      Real.mul_le_sin (by positivity) (by linarith)
    have h2 : (2 / π) * |r| = 2 * ((2 / π) * (|r| / 2)) := by ring
    have h3 : (2 / π) * |r| ≤ 2 * Real.sin (|r| / 2) := by
      rw [h2]
      exact mul_le_mul_of_nonneg_left hsin (by norm_num)
    exact h3.trans (hchord.symm.le.trans hge)
  · have hdecomp : ((1 + s : ℝ) : ℂ) * Complex.exp ((r : ℂ) * Complex.I) - 1 =
        (s : ℂ) * Complex.exp ((r : ℂ) * Complex.I) + (Complex.exp ((r : ℂ) * Complex.I) - 1) := by
      push_cast; ring
    rw [hdecomp]
    have h1 : ‖(s : ℂ) * Complex.exp ((r : ℂ) * Complex.I)‖ = s := by
      rw [norm_mul, Complex.norm_of_nonneg hs, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h2 : 2 * Real.sin (|r| / 2) ≤ |r| := by
      have := Real.sin_le (show 0 ≤ |r| / 2 by positivity)
      linarith
    linarith [norm_add_le ((s : ℂ) * Complex.exp ((r : ℂ) * Complex.I))
      (Complex.exp ((r : ℂ) * Complex.I) - 1), h1, hchord, h2]

/-- Symmetric chord bound: `(2 / π) * angDist θ 0 ≤ ‖(1 + t) - unitVec θ‖`. -/
theorem chord_lower_one_add {t : ℝ} (ht : 0 ≤ t) (θ : Real.Angle) :
    (2 / π) * angDist θ 0 ≤ ‖((1 + t : ℝ) : ℂ) - unitVec θ‖ := by
  have h := (chord_bounds ht 0 θ).1
  rw [angDist_symm] at h
  have h0 : unitVec 0 = 1 := by simp [unitVec]
  rw [h0, mul_one, norm_sub_rev] at h
  exact h

/-- Unit-circle chord bounds: `(2 / π) * angDist θ φ ≤ ‖unitVec θ - unitVec φ‖ ≤ angDist θ φ`. -/
theorem unitVec_chord_bounds (θ φ : Real.Angle) :
    (2 / π) * angDist θ φ ≤ ‖unitVec θ - unitVec φ‖ ∧
    ‖unitVec θ - unitVec φ‖ ≤ angDist θ φ := by
  have h := chord_bounds (le_refl 0) θ φ
  rw [add_zero, Complex.ofReal_one, one_mul, norm_sub_rev] at h
  simpa using h

/-- A finite set of angles is `s`-separated if distinct elements have angular distance `≥ s`. -/
def IsSeparated (s : ℝ) (E : Finset Real.Angle) : Prop :=
  ∀ θ ∈ E, ∀ φ ∈ E, θ ≠ φ → s ≤ angDist θ φ

theorem IsSeparated.subset {s : ℝ} {E₁ E : Finset Real.Angle} (h : IsSeparated s E)
    (hsub : E₁ ⊆ E) : IsSeparated s E₁ :=
  fun θ hθ φ hφ hne => h θ (hsub hθ) φ (hsub hφ) hne

/-- Canonical representative in `[0, 2π)` of an angle `θ : Real.Angle`. -/
def toIco (θ : Real.Angle) : ℝ :=
  if θ.toReal < 0 then θ.toReal + 2 * π else θ.toReal

theorem toIco_nonneg (θ : Real.Angle) : 0 ≤ toIco θ := by
  unfold toIco
  split_ifs with h
  · linarith [Real.Angle.neg_pi_lt_toReal θ, pi_pos]
  · exact not_lt.mp h

theorem toIco_lt_two_pi (θ : Real.Angle) : toIco θ < 2 * π := by
  unfold toIco
  split_ifs with h
  · linarith [pi_pos]
  · linarith [Real.Angle.toReal_le_pi θ, pi_pos]

theorem coe_toIco (θ : Real.Angle) : (toIco θ : Real.Angle) = θ := by
  unfold toIco
  split_ifs with h
  · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero, Real.Angle.coe_toReal]
  · exact Real.Angle.coe_toReal θ

theorem toIco_injective : Function.Injective toIco := by
  intro θ φ h
  have := congrArg (fun x : ℝ => (x : Real.Angle)) h
  simpa [coe_toIco] using this

/-- Elementary telescoping bound `∑_{k ∈ S, k ≥ 1} 1 / k² ≤ 2` for any `S : Finset ℕ`. -/
private theorem sum_inv_sq_le_two (S : Finset ℕ) (hpos : ∀ k ∈ S, 1 ≤ k) :
    ∑ k ∈ S, ((k : ℝ) ^ 2)⁻¹ ≤ 2 := by
  classical
  -- Bound by `∑_{k ∈ range (M + 1)} (if k ≥ 1 then 1/k^2 else 0)` where `M = S.sup id`
  set M := S.sup id
  have hsub : S ⊆ (Finset.range (M + 1)).filter (fun k => 1 ≤ k) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hk), hpos k hk⟩
  have hle1 : ∑ k ∈ S, ((k : ℝ) ^ 2)⁻¹ ≤
      ∑ k ∈ (Finset.range (M + 1)).filter (fun k => 1 ≤ k), ((k : ℝ) ^ 2)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  refine hle1.trans ?_
  -- Induction on `M` showing `∑_{1 ≤ k ≤ M} 1/k^2 ≤ 2 - 1 / max 1 M`
  have hind : ∀ N : ℕ, 1 ≤ N →
      ∑ k ∈ (Finset.range (N + 1)).filter (fun k => 1 ≤ k), ((k : ℝ) ^ 2)⁻¹ ≤ 2 - (N : ℝ)⁻¹ := by
    intro N hN
    induction N with
    | zero => omega
    | succ n ih =>
      by_cases hn : n = 0
      · subst hn
        have hset : (Finset.range 2).filter (fun k => 1 ≤ k) = {1} := by decide
        rw [hset]
        norm_num
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        have hsplit : (Finset.range (n + 2)).filter (fun k => 1 ≤ k) =
            insert (n + 1) ((Finset.range (n + 1)).filter (fun k => 1 ≤ k)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
          omega
        have hnotmem : n + 1 ∉ (Finset.range (n + 1)).filter (fun k => 1 ≤ k) := by
          simp
        rw [hsplit, Finset.sum_insert hnotmem]
        have hih := ih hn1
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        have hstep : (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast
          have h1 : (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
            field_simp; ring
          rw [h1, one_div]
          exact inv_anti₀ (by positivity) (by nlinarith)
        linarith
  by_cases hM : M = 0
  · rw [hM]
    have hset : (Finset.range 1).filter (fun k => 1 ≤ k) = ∅ := by decide
    rw [hset]; norm_num
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    have := hind M hM1
    have hpos_inv : 0 ≤ (M : ℝ)⁻¹ := by positivity
    linarith

/-- Section 3 `ℓ²` Cauchy-kernel sum bound:
for `s`-separated angles `θ : ι → Real.Angle` (injective), any center `φ`, and `s / (4 π) ≤ t`,
`∑ j, (s / ‖(1 + t) - unitVec (θ j - φ)‖)² ≤ 33 * π²`. -/
theorem separated_l2_cauchy_sum {ι : Type*} [Fintype ι] {s t : ℝ} (hs : 0 < s)
    (ht : s / (4 * π) ≤ t) (φ : Real.Angle) {θ : ι → Real.Angle}
    (hinj : Function.Injective θ)
    (hsep : ∀ i j : ι, i ≠ j → s ≤ angDist (θ i) (θ j)) :
    ∑ j : ι, (s / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖) ^ 2 ≤ 33 * π ^ 2 := by
  classical
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  let r : ι → ℝ := fun j => (θ j - φ).toReal
  have hr_sep : ∀ i j : ι, i ≠ j → s ≤ |r i - r j| := by
    intro i j hij
    have h1 := hsep i j hij
    have h2 : angDist (θ i) (θ j) = angDist ((r i : Real.Angle)) ((r j : Real.Angle)) := by
      dsimp [r, angDist]
      rw [Real.Angle.coe_toReal, Real.Angle.coe_toReal]
      congr 2; abel
    rw [h2] at h1
    exact h1.trans (angDist_coe_le_abs (r i) (r j))
  -- Split into `r j ≥ 0` and `r j < 0`
  let Spos : Finset ι := Finset.univ.filter (fun j => 0 ≤ r j)
  let Sneg : Finset ι := Finset.univ.filter (fun j => r j < 0)
  have hsplit : ∑ j : ι, (s / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖) ^ 2 =
      (∑ j ∈ Spos, (s / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖) ^ 2) +
      (∑ j ∈ Sneg, (s / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖) ^ 2) := by
    rw [← Finset.sum_union]
    · congr 1; ext j; simp [Spos, Sneg, le_or_gt]
    · rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Spos, Sneg, Finset.mem_filter] at h1 h2; linarith
  -- Bound a one-sided sum where `|r j| / s` gives injective floor buckets
  have hside : ∀ (S : Finset ι), (∀ i ∈ S, ∀ j ∈ S, i ≠ j → s ≤ |(|r i| - |r j|)|) →
      ∑ j ∈ S, (s / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖) ^ 2 ≤ (33 / 2 : ℝ) * π ^ 2 := by
    intro S hS
    let bucket : ι → ℕ := fun j => Nat.floor (|r j| / s)
    have hbinj : Set.InjOn bucket S := by
      intro i hi j hj heq
      by_contra hne
      have hsep_ij := hS i hi j hj hne
      have hi_lo : (bucket i : ℝ) ≤ |r i| / s := Nat.floor_le (by positivity)
      have hi_hi : |r i| / s < (bucket i : ℝ) + 1 := Nat.lt_floor_add_one _
      have hj_lo : (bucket j : ℝ) ≤ |r j| / s := Nat.floor_le (by positivity)
      have hj_hi : |r j| / s < (bucket j : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [heq] at hi_lo hi_hi
      have hlt : |(|r i| / s - |r j| / s)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at hlt
      linarith
    -- Split `S` into `bucket j = 0` and `bucket j ≥ 1`
    let S0 := S.filter (fun j => bucket j = 0)
    let S1 := S.filter (fun j => 1 ≤ bucket j)
    have hSsplit : ∑ j ∈ S, (s / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖) ^ 2 =
        (∑ j ∈ S0, (s / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖) ^ 2) +
        (∑ j ∈ S1, (s / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖) ^ 2) := by
      rw [← Finset.sum_union]
      · congr 1; ext j; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h
          by_cases h0 : bucket j = 0
          · exact Or.inl ⟨h, h0⟩
          · exact Or.inr ⟨h, Nat.pos_of_ne_zero h0⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · rw [Finset.disjoint_left]; intro j h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        omega
    rw [hSsplit]
    -- On `S0`, at most one element, each term `≤ (4 π)^2`
    have hS0_card : S0.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      have hi' := Finset.mem_filter.mp hi
      have hj' := Finset.mem_filter.mp hj
      exact hbinj hi'.1 hj'.1 (hi'.2.trans hj'.2.symm)
    have hS0_bound : ∑ j ∈ S0, (s / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖) ^ 2 ≤ (4 * π) ^ 2 := by
      have hterm : ∀ j ∈ S0, (s / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖) ^ 2 ≤ (4 * π) ^ 2 := by
        intro j _
        have hden : t ≤ ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖ := by
          have htri := norm_sub_norm_le (((1 + t : ℝ) : ℂ)) (unitVec (θ j - φ))
          rw [Complex.norm_of_nonneg (by linarith), norm_unitVec] at htri
          linarith
        have hdiv : s / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖ ≤ 4 * π := by
          calc
            s / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖ ≤ s / t :=
              div_le_div_of_nonneg_left hs.le ht_pos hden
            _ ≤ 4 * π := by
              rw [div_le_iff₀ ht_pos]
              have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * π)).mp ht
              linarith
        exact pow_le_pow_left₀ (by positivity) hdiv 2
      calc
        ∑ j ∈ S0, (s / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖) ^ 2
            ≤ ∑ _j ∈ S0, (4 * π) ^ 2 := Finset.sum_le_sum hterm
        _ = (S0.card : ℝ) * (4 * π) ^ 2 := by simp
        _ ≤ 1 * (4 * π) ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hS0_card) (by positivity)
        _ = (4 * π) ^ 2 := one_mul _
    -- On `S1`, `bucket j ≥ 1` gives `‖(1 + t) - unitVec (θ j - φ)‖ ≥ (2/π) * bucket j * s`
    have hS1_bound : ∑ j ∈ S1, (s / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖) ^ 2 ≤
        (π / 2) ^ 2 * 2 := by
      have hterm : ∀ j ∈ S1,
          (s / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖) ^ 2 ≤
            (π / 2) ^ 2 * ((bucket j : ℝ) ^ 2)⁻¹ := by
        intro j hj
        have hbj1 : 1 ≤ bucket j := (Finset.mem_filter.mp hj).2
        have hbj_pos : (0 : ℝ) < (bucket j : ℝ) := by exact_mod_cast hbj1
        have hfloor : (bucket j : ℝ) * s ≤ |r j| :=
          (le_div_iff₀ hs).mp (Nat.floor_le (by positivity))
        have hchord := chord_lower_one_add ht_pos.le (θ j - φ)
        have hang : angDist (θ j - φ) 0 = |r j| := by simp [angDist, r]
        rw [hang] at hchord
        have hden : (2 / π) * ((bucket j : ℝ) * s) ≤ ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖ :=
          (mul_le_mul_of_nonneg_left hfloor (by positivity)).trans hchord
        have hdiv : s / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖ ≤ (π / 2) * (bucket j : ℝ)⁻¹ := by
          calc
            s / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖
                ≤ s / ((2 / π) * ((bucket j : ℝ) * s)) :=
                  div_le_div_of_nonneg_left hs.le (by positivity) hden
            _ = (π / 2) * (bucket j : ℝ)⁻¹ := by field_simp [hs.ne', pi_pos.ne', hbj_pos.ne']
        have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
        simpa [mul_pow, inv_pow] using hsq
      calc
        ∑ j ∈ S1, (s / ‖((1 + t : ℝ) : ℂ) - unitVec (θ j - φ)‖) ^ 2
            ≤ ∑ j ∈ S1, (π / 2) ^ 2 * ((bucket j : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hterm
        _ = (π / 2) ^ 2 * ∑ j ∈ S1, ((bucket j : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
        _ = (π / 2) ^ 2 * ∑ k ∈ S1.image bucket, ((k : ℝ) ^ 2)⁻¹ := by
              congr 1
              symm
              exact Finset.sum_image fun i hi j hj heq =>
                hbinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 heq
        _ ≤ (π / 2) ^ 2 * 2 := by
              gcongr
              refine sum_inv_sq_le_two _ fun k hk => ?_
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
              exact (Finset.mem_filter.mp hj).2
    linarith
  have hpos_side := hside Spos fun i hi j hj hne => by
    have hi0 := (Finset.mem_filter.mp hi).2
    have hj0 := (Finset.mem_filter.mp hj).2
    rw [abs_of_nonneg hi0, abs_of_nonneg hj0]
    exact hr_sep i j hne
  have hneg_side := hside Sneg fun i hi j hj hne => by
    have hi0 := (Finset.mem_filter.mp hi).2
    have hj0 := (Finset.mem_filter.mp hj).2
    rw [abs_of_neg hi0, abs_of_neg hj0, show -r i - -r j = -(r i - r j) by ring, abs_neg]
    exact hr_sep i j hne
  linarith

/-- Cyclic ordering infrastructure for an `s`-separated finset `E` of size `J ≥ 1`:
gives both `J * s ≤ 2 * π` (for `J ≥ 2`) and the `r`-separated cyclic coloring into
`h ≤ min J (2 * ⌈r / s⌉)` classes for `0 < s ≤ r`. -/
theorem separated_card_mul_le {s : ℝ} (hs : 0 < s) {E : Finset Real.Angle}
    (hsep : IsSeparated s E) (hJ : 2 ≤ E.card) :
    (E.card : ℝ) * s ≤ 2 * π := by
  classical
  set J := E.card
  have hJpos : 0 < J := by omega
  set S : Finset ℝ := E.image toIco
  have hScard : S.card = J := Finset.card_image_of_injective E toIco_injective
  let e : Fin J ≃o S := S.orderIsoOfFin hScard
  let a : Fin J → ℝ := fun i => (e i).val
  have ha_strict : StrictMono a := fun i j hij => e.strictMono hij
  have ha_nn : ∀ i : Fin J, 0 ≤ a i := fun i => by
    obtain ⟨θ, _, hθ⟩ := Finset.mem_image.mp (e i).property
    dsimp [a]; rw [← hθ]; exact toIco_nonneg θ
  have ha_lt : ∀ i : Fin J, a i < 2 * π := fun i => by
    obtain ⟨θ, _, hθ⟩ := Finset.mem_image.mp (e i).property
    dsimp [a]; rw [← hθ]; exact toIco_lt_two_pi θ
  have ha_coe_mem : ∀ i : Fin J, (a i : Real.Angle) ∈ E := fun i => by
    obtain ⟨θ, hθE, hθ⟩ := Finset.mem_image.mp (e i).property
    dsimp [a]; rwa [← hθ, coe_toIco]
  have ha_coe_inj : Function.Injective (fun i : Fin J => (a i : Real.Angle)) := by
    intro i j hij
    obtain ⟨θ₁, _, hθ₁⟩ := Finset.mem_image.mp (e i).property
    obtain ⟨θ₂, _, hθ₂⟩ := Finset.mem_image.mp (e j).property
    dsimp only [a] at hij
    have heq : θ₁ = θ₂ := by rwa [← hθ₁, ← hθ₂, coe_toIco, coe_toIco] at hij
    exact e.injective (Subtype.ext (by rw [← hθ₁, ← hθ₂, heq]))
  -- Step bound for adjacent elements and wrap-around
  have hstep : ∀ k : ℕ, (hk : k + 1 < J) → s ≤ a ⟨k + 1, hk⟩ - a ⟨k, by omega⟩ := by
    intro k hk
    have hlt : a ⟨k, by omega⟩ < a ⟨k + 1, hk⟩ :=
      ha_strict (show (⟨k, by omega⟩ : Fin J) < ⟨k + 1, hk⟩ by simp [Fin.lt_def])
    have hne : (a ⟨k + 1, hk⟩ : Real.Angle) ≠ (a ⟨k, by omega⟩ : Real.Angle) :=
      fun h => by have := congrArg Fin.val (ha_coe_inj h); dsimp at this; omega
    have h1 := hsep _ (ha_coe_mem ⟨k + 1, hk⟩) _ (ha_coe_mem ⟨k, by omega⟩) hne
    have h2 := angDist_coe_le_abs (a ⟨k + 1, hk⟩) (a ⟨k, by omega⟩)
    rw [abs_of_pos (by linarith)] at h2
    exact h1.trans h2
  have hwrap : s ≤ (a ⟨0, hJpos⟩ + 2 * π) - a ⟨J - 1, by omega⟩ := by
    have hpos : 0 < (a ⟨0, hJpos⟩ + 2 * π) - a ⟨J - 1, by omega⟩ := by
      linarith [ha_nn ⟨0, hJpos⟩, ha_lt ⟨J - 1, by omega⟩]
    have hne : (a ⟨0, hJpos⟩ : Real.Angle) ≠ (a ⟨J - 1, by omega⟩ : Real.Angle) :=
      fun h => by have := congrArg Fin.val (ha_coe_inj h); dsimp at this; omega
    have h1 := hsep _ (ha_coe_mem ⟨0, hJpos⟩) _ (ha_coe_mem ⟨J - 1, by omega⟩) hne
    have hcoe : (a ⟨0, hJpos⟩ : Real.Angle) = ((a ⟨0, hJpos⟩ + 2 * π : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    rw [hcoe] at h1
    have h2 := angDist_coe_le_abs (a ⟨0, hJpos⟩ + 2 * π) (a ⟨J - 1, by omega⟩)
    rw [abs_of_pos hpos] at h2
    exact h1.trans h2
  have hind : ∀ k : ℕ, (hk : k < J) → (k : ℝ) * s ≤ a ⟨k, hk⟩ - a ⟨0, hJpos⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k hk
      push_cast; linarith
  have hlast := hind (J - 1) (by omega)
  have hJm1 : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ J), Nat.cast_one]
  rw [hJm1] at hlast
  linarith

/-- Cyclic `r`-separated coloring (Section 4):
for `0 < s ≤ r`, any `s`-separated `E : Finset Real.Angle` can be partitioned into
`h` pairwise disjoint `r`-separated subsets `C : Fin h → Finset Real.Angle` with
`h ≤ E.card` and `(h : ℝ) ≤ 4 * r / s` (and `1 ≤ h` when `E.Nonempty`). -/
theorem separated_cyclic_coloring {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    {E : Finset Real.Angle} (hsep : IsSeparated s E) (hE : E.Nonempty) :
    ∃ (h : ℕ) (C : Fin h → Finset Real.Angle),
      1 ≤ h ∧ h ≤ E.card ∧ (h : ℝ) ≤ 4 * r / s ∧
      (∀ c : Fin h, IsSeparated r (C c)) ∧
      (∀ c₁ c₂ : Fin h, c₁ ≠ c₂ → Disjoint (C c₁) (C c₂)) ∧
      (∀ θ : Real.Angle, θ ∈ E ↔ ∃ c : Fin h, θ ∈ C c) := by
  classical
  set J := E.card
  have hJpos : 0 < J := Finset.card_pos.mpr hE
  set m := Nat.ceil (r / s)
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : r / s ≤ (m : ℝ) := Nat.le_ceil (r / s)
    rw [h0, Nat.cast_zero] at hle
    have : 1 ≤ r / s := (one_le_div hs).mpr hsr
    linarith)
  have hm_ge : r ≤ (m : ℝ) * s := (div_le_iff₀ hs).mp (Nat.le_ceil (r / s))
  have hm_le : (m : ℝ) ≤ 2 * r / s := by
    have hrs_nn : 0 ≤ r / s := div_nonneg (hs.le.trans hsr) hs.le
    have hlt : (m : ℝ) < r / s + 1 := Nat.ceil_lt_add_one hrs_nn
    have h1 : 1 ≤ r / s := (one_le_div hs).mpr hsr
    rw [show 2 * r / s = r / s + r / s by ring]
    linarith
  -- Order `E` cyclically using `toIco`
  set S : Finset ℝ := E.image toIco
  have hScard : S.card = J := Finset.card_image_of_injective E toIco_injective
  let e : Fin J ≃o S := S.orderIsoOfFin hScard
  let a : Fin J → ℝ := fun i => (e i).val
  let pt : Fin J → Real.Angle := fun i => (a i : Real.Angle)
  have ha_strict : StrictMono a := fun i j hij => e.strictMono hij
  have ha_nn : ∀ i : Fin J, 0 ≤ a i := fun i => by
    obtain ⟨θ, _, hθ⟩ := Finset.mem_image.mp (e i).property
    dsimp [a]; rw [← hθ]; exact toIco_nonneg θ
  have ha_lt : ∀ i : Fin J, a i < 2 * π := fun i => by
    obtain ⟨θ, _, hθ⟩ := Finset.mem_image.mp (e i).property
    dsimp [a]; rw [← hθ]; exact toIco_lt_two_pi θ
  have hpt_mem : ∀ i : Fin J, pt i ∈ E := fun i => by
    obtain ⟨θ, hθE, hθ⟩ := Finset.mem_image.mp (e i).property
    dsimp [pt, a]; rwa [← hθ, coe_toIco]
  have hpt_inj : Function.Injective pt := by
    intro i j hij
    obtain ⟨θ₁, _, hθ₁⟩ := Finset.mem_image.mp (e i).property
    obtain ⟨θ₂, _, hθ₂⟩ := Finset.mem_image.mp (e j).property
    dsimp only [pt, a] at hij
    have heq : θ₁ = θ₂ := by rwa [← hθ₁, ← hθ₂, coe_toIco, coe_toIco] at hij
    exact e.injective (Subtype.ext (by rw [← hθ₁, ← hθ₂, heq]))
  have hpt_surj : ∀ θ ∈ E, ∃ i : Fin J, pt i = θ := by
    intro θ hθ
    have hmemS : toIco θ ∈ S := Finset.mem_image.mpr ⟨θ, hθ, rfl⟩
    refine ⟨e.symm ⟨toIco θ, hmemS⟩, ?_⟩
    dsimp [pt, a]
    simp [coe_toIco]
  -- Case 1: `J ≤ 2 * m` -> singleton classes!
  by_cases hsmall : J ≤ 2 * m
  · refine ⟨J, fun i => {pt i}, hJpos, le_rfl, ?_, ?_, ?_, ?_⟩
    · have hJr : (J : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hsmall
      rw [show 4 * r / s = 2 * (2 * r / s) by ring]
      linarith
    · intro i θ hθ φ hφ hne
      simp only [Finset.mem_singleton] at hθ hφ
      exact absurd (hθ.trans hφ.symm) hne
    · intro i j hij
      rw [Finset.disjoint_singleton]
      exact fun h => hij (hpt_inj h)
    · intro θ
      constructor
      · intro hθ; obtain ⟨i, hi⟩ := hpt_surj θ hθ; exact ⟨i, Finset.mem_singleton.mpr hi.symm⟩
      · rintro ⟨i, hi⟩; rw [Finset.mem_singleton.mp hi]; exact hpt_mem i
  · -- Case 2: `2 * m < J`. Color `[0, J - m)` by `i % m` and `[J - m, J)` uniquely by `m + (i - (J - m))`.
    push Not at hsmall
    -- First show cyclic gap bound: if `i.val + m ≤ j.val` and `j.val + m ≤ i.val + J`,
    -- then `r ≤ angDist (pt i) (pt j)`.
    let aLift : ℕ → ℝ := fun k => a ⟨k % J, Nat.mod_lt k hJpos⟩ + ((k / J : ℕ) : ℝ) * (2 * π)
    have haLift_coe : ∀ k : ℕ, (aLift k : Real.Angle) = pt ⟨k % J, Nat.mod_lt k hJpos⟩ := by
      intro k
      dsimp [aLift, pt]
      rw [show (((k / J : ℕ) : ℝ) * (2 * π)) = (k / J : ℕ) • (2 * π) by simp [nsmul_eq_mul],
        Real.Angle.coe_nsmul, Real.Angle.coe_two_pi, smul_zero, add_zero]
    have haLift_step : ∀ k : ℕ, s ≤ aLift (k + 1) - aLift k := by
      intro k
      have hne_mod : (k + 1) % J ≠ k % J := by
        by_cases hlt : k % J + 1 < J
        · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < J), Nat.mod_eq_of_lt hlt]; omega
        · have hmod0 : k % J = J - 1 := by have := Nat.mod_lt k hJpos; omega
          have h1 : k + 1 = J * (k / J + 1) := by have := Nat.div_add_mod k J; rw [Nat.mul_succ]; omega
          rw [h1, Nat.mul_mod_right]; omega
      have hpos_diff : 0 < aLift (k + 1) - aLift k := by
        by_cases hlt : k % J + 1 < J
        · have hmod : (k + 1) % J = k % J + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < J), Nat.mod_eq_of_lt hlt]
          have hdiv : (k + 1) / J = k / J := by
            have hk := Nat.div_add_mod k J
            have h1 : k + 1 = J * (k / J) + (k % J + 1) := by omega
            rw [h1, Nat.mul_add_div hJpos, Nat.div_eq_of_lt hlt, add_zero]
          dsimp [aLift]; rw [hdiv]
          linarith [ha_strict (show (⟨k % J, Nat.mod_lt k hJpos⟩ : Fin J) <
            ⟨(k + 1) % J, Nat.mod_lt _ hJpos⟩ by simp [Fin.lt_def, hmod])]
        · have hmod0 : k % J = J - 1 := by have := Nat.mod_lt k hJpos; omega
          have h1 : k + 1 = J * (k / J + 1) := by have := Nat.div_add_mod k J; rw [Nat.mul_succ]; omega
          have hdiv1 : (k + 1) / J = k / J + 1 := by rw [h1, Nat.mul_div_right _ hJpos]
          dsimp [aLift]; rw [hdiv1]; push_cast
          linarith [ha_nn ⟨(k + 1) % J, Nat.mod_lt _ hJpos⟩, ha_lt ⟨k % J, Nat.mod_lt k hJpos⟩]
      have hne_pt : pt ⟨(k + 1) % J, Nat.mod_lt _ hJpos⟩ ≠ pt ⟨k % J, Nat.mod_lt k hJpos⟩ :=
        fun h => hne_mod (congrArg Fin.val (hpt_inj h))
      have h1 := hsep _ (hpt_mem _) _ (hpt_mem _) hne_pt
      rw [← haLift_coe (k + 1), ← haLift_coe k] at h1
      have h2 := angDist_coe_le_abs (aLift (k + 1)) (aLift k)
      rw [abs_of_pos hpos_diff] at h2
      exact h1.trans h2
    have haLift_mul : ∀ k t : ℕ, (t : ℝ) * s ≤ aLift (k + t) - aLift k := by
      intro k t
      induction t with
      | zero => simp
      | succ t ih =>
        have h1 := haLift_step (k + t)
        have : aLift (k + (t + 1)) - aLift k = (aLift (k + t + 1) - aLift (k + t)) + (aLift (k + t) - aLift k) := by
          rw [Nat.add_assoc]; ring
        rw [this]; push_cast; linarith
    have haLift_eq_a : ∀ i : Fin J, aLift i.val = a i := by
      intro i
      simp [aLift, Nat.mod_eq_of_lt i.isLt, Nat.div_eq_of_lt i.isLt]
    have haLift_shift : ∀ i : Fin J, aLift (i.val + J) = a i + 2 * π := by
      intro i
      simp [aLift, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt, Nat.add_div_right _ hJpos,
        Nat.div_eq_of_lt i.isLt]
    have hgap_ang : ∀ i j : Fin J, i.val + m ≤ j.val → j.val + m ≤ i.val + J →
        r ≤ angDist (pt i) (pt j) := by
      intro i j hij1 hij2
      have h1 : (m : ℝ) * s ≤ a j - a i := by
        have hm1' := haLift_mul i.val (j.val - i.val)
        rw [Nat.add_sub_cancel' (by omega), haLift_eq_a i, haLift_eq_a j] at hm1'
        have hle : (m : ℝ) * s ≤ ((j.val - i.val : ℕ) : ℝ) * s :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m ≤ j.val - i.val)) hs.le
        exact hle.trans hm1'
      have h2 : (m : ℝ) * s ≤ (a i + 2 * π) - a j := by
        have hm2' := haLift_mul j.val (i.val + J - j.val)
        rw [Nat.add_sub_cancel' (by omega), haLift_shift i, haLift_eq_a j] at hm2'
        have hle : (m : ℝ) * s ≤ ((i.val + J - j.val : ℕ) : ℝ) * s :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m ≤ i.val + J - j.val)) hs.le
        exact hle.trans hm2'
      by_cases hle_pi : a j - a i ≤ π
      · have habs : |a j - a i| ≤ π := by rw [abs_of_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg m) hs.le])]; exact hle_pi
        rw [angDist_symm]
        dsimp [pt]
        rw [angDist_coe_eq_abs_of_le_pi habs, abs_of_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg m) hs.le])]
        exact hm_ge.trans h1
      · push Not at hle_pi
        have hpos : 0 < (a i + 2 * π) - a j := by linarith [mul_nonneg (Nat.cast_nonneg m) hs.le]
        have hle_pi2 : (a i + 2 * π) - a j ≤ π := by linarith
        have habs : |(a i + 2 * π) - a j| ≤ π := by rw [abs_of_pos hpos]; exact hle_pi2
        have hcoe : pt i = ((a i + 2 * π : ℝ) : Real.Angle) := by
          dsimp [pt]; rw [Real.Angle.coe_two_pi, add_zero]
        rw [hcoe]
        change r ≤ angDist ((a i + 2 * π : ℝ) : Real.Angle) ((a j : ℝ) : Real.Angle)
        rw [angDist_coe_eq_abs_of_le_pi habs, abs_of_pos hpos]
        exact hm_ge.trans h2
    let col : Fin J → Fin (2 * m) := fun i =>
      if h : i.val < J - m then ⟨i.val % m, lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩
      else ⟨m + (i.val - (J - m)), by omega⟩
    let C : Fin (2 * m) → Finset Real.Angle := fun c =>
      (Finset.univ.filter (fun i : Fin J => col i = c)).image pt
    refine ⟨2 * m, C, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · push_cast
      rw [show 4 * r / s = 2 * (2 * r / s) by ring]
      linarith
    · intro c θ hθ φ hφ hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hθ
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hφ
      have hci : col i = c := (Finset.mem_filter.mp hi).2
      have hcj : col j = c := (Finset.mem_filter.mp hj).2
      have hij_ne : i ≠ j := fun h => hne (by rw [h])
      have hceq : col i = col j := hci.trans hcj.symm
      -- Show both `i, j < J - m` and `i % m = j % m`
      have hlt_both : i.val < J - m ∧ j.val < J - m := by
        dsimp [col] at hceq
        split_ifs at hceq with h1 h2 h2
        · exact ⟨h1, h2⟩
        · have := congrArg Fin.val hceq; dsimp at this
          have := Nat.mod_lt i.val (by omega : 0 < m); omega
        · have := congrArg Fin.val hceq; dsimp at this
          have := Nat.mod_lt j.val (by omega : 0 < m); omega
        · have := congrArg Fin.val hceq; dsimp at this
          exact absurd (Fin.ext (by omega)) hij_ne
      have hmod_eq : i.val % m = j.val % m := by
        dsimp [col] at hceq
        rw [dite_eq_left hlt_both.1, dite_eq_left hlt_both.2] at hceq
        exact congrArg Fin.val hceq
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
      · refine hgap_ang i j ?_ (by omega)
        have h1 := Nat.div_add_mod i.val m
        have h2 := Nat.div_add_mod j.val m
        have hdiv_lt : i.val / m < j.val / m := by
          by_contra hge; push Not at hge
          have : m * (j.val / m) ≤ m * (i.val / m) := Nat.mul_le_mul_left m hge
          omega
        have : m * (i.val / m + 1) ≤ m * (j.val / m) := Nat.mul_le_mul_left m hdiv_lt
        rw [Nat.mul_succ] at this
        omega
      · rw [angDist_symm]
        refine hgap_ang j i ?_ (by omega)
        have h1 := Nat.div_add_mod j.val m
        have h2 := Nat.div_add_mod i.val m
        have hdiv_lt : j.val / m < i.val / m := by
          by_contra hge; push Not at hge
          have : m * (i.val / m) ≤ m * (j.val / m) := Nat.mul_le_mul_left m hge
          omega
        have : m * (j.val / m + 1) ≤ m * (i.val / m) := Nat.mul_le_mul_left m hdiv_lt
        rw [Nat.mul_succ] at this
        omega
    · intro c₁ c₂ hne
      rw [Finset.disjoint_left]
      intro θ h1 h2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h2
      have hij : i = j := hpt_inj heq.symm
      rw [hij] at hi
      exact hne ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
    · intro θ
      constructor
      · intro hθ
        obtain ⟨i, hi⟩ := hpt_surj θ hθ
        refine ⟨col i, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩, hi⟩⟩
      · rintro ⟨c, hc⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
        exact hpt_mem i

end ExactKreiss
