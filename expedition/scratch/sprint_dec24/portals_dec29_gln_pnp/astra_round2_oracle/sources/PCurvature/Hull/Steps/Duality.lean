import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.MetricSpace.HausdorffDistance
namespace PCurvatureTheory.Hull.Steps
open Real Finset Matrix FourierTransform
open Fintype (card)

variable {G m n : Type} [AddCommGroup G] [Fintype G] [Fintype m] [Fintype n] {δ ε ρ : ℝ} {q : ℕ}

theorem parseval (g : G → ℂ) : ∑ ξ : AddChar G ℂ, ‖∑ y, g y * ξ y‖ ^ 2 = card G * ∑ y, ‖g y‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', map_sum, map_mul, sum_mul_sum]
  rw [sum_comm, mul_sum]; refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  have (z) (ξ : AddChar G ℂ) : g y * ξ y * (starRingEnd ℂ (g z) * starRingEnd ℂ (ξ z)) = ξ (y + -z) * (g y * starRingEnd ℂ (g z)) := by
    rw [ξ.map_add_eq_mul, ξ.map_neg_eq_conj]; ring
  simp [this, ← sum_mul, AddChar.sum_apply_eq_ite, add_neg_eq_zero]

theorem exists_char {g : G → ℂ} (p : 0 < ∑ y, ‖g y‖ ^ 2) {t : n → G} {c : n → ℂ} (h : ∀ j, ∑ y, ‖g (y + t j) - c j * g y‖ ^ 2 ≤ ε * ∑ y, ‖g y‖ ^ 2) :
    ∃ ξ : AddChar G ℂ, ∑ j, ‖ξ (t j) - c j‖ ^ 2 ≤ card n * ε := by
  by_contra! l
  have e (ξ : AddChar G ℂ) j : (ξ⁻¹ (t j) - c j) * ∑ y, g y * ξ y = ∑ y, (g (y + t j) - c j * g y) * ξ y := by
    simp only [sub_mul, sum_sub_distrib, mul_sum, mul_assoc, sub_left_inj]
    rw [← Equiv.sum_comp (.addRight (t j))]
    simp [mul_left_comm _ (g _), ← ξ.map_add_eq_mul]
  obtain ⟨ξ, _, z⟩ := exists_lt_of_sum_lt (s := univ) (f := 0) (g := fun ξ : AddChar G ℂ => ‖∑ y, g y * ξ y‖ ^ 2) (by rw [parseval]; simp [p, Fintype.card_pos])
  have := sum_lt_sum (s := univ) (fun ξ _ => mul_le_mul_of_nonneg_right (l ξ⁻¹).le (sq_nonneg ‖∑ y, g y * ξ y‖)) ⟨ξ, mem_univ _, mul_lt_mul_of_pos_right (l _) z⟩
  simp only [sum_mul, ← mul_pow, ← norm_mul, e] at this
  rw [← mul_sum, sum_comm] at this
  simp only [parseval] at this
  refine this.not_ge ?_
  grw [h]; simp; exact le_of_eq (by ring)

variable (pos : 0 < δ) (le : δ ≤ 1)
include pos le

theorem exists_near_char [DecidableEq n] (f : (n → ℤ) →+ G) (big : card G * exp (-δ * ρ) ≤ δ) (χ : AddChar (n → ℤ) Circle)
    (h : ∀ v, ‖v‖ ≤ 2 * ρ + 2 → f v = 0 → χ v = 1) : ∃ ξ : AddChar G ℂ, ∀ j, ‖ξ (f (Pi.single j 1)) - χ (Pi.single j 1)‖ ≤ 5 * card n * δ := by
  classical
  have (y) (m : y ∈ f.range) : ∃ x, f x = y ∧ ∀ v, f v = y → ‖x‖ ≤ ‖v‖ := by
    obtain ⟨x, m, e⟩ := (isClosed_discrete {x | f x = y}).exists_infDist_eq_dist m 0
    exact ⟨x, m, fun v k => by simpa [e] using Metric.infDist_le_dist_of_mem (s := {x | f x = y}) (x := 0) k⟩
  choose! x lift least using this
  let g y : ℂ := if y ∈ f.range then (exp (-δ * ‖x y‖) : ℝ) * χ (x y) else 0
  have norm y (m : y ∈ f.range) : ‖g y‖ = exp (-δ * ‖x y‖) := by simp [g, ite_eq_left m, -Complex.ofReal_exp, -AddMonoidHom.mem_range]
  have one : 1 ≤ ∑ y, ‖g y‖ ^ 2 := le_trans (by simp [norm 0 (zero_mem _), show x 0 = 0 by simpa using least 0 (zero_mem _) 0])
    (single_le_sum (f := fun y => ‖g y‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 0))
  have key v (u : ‖v‖ = 1) y : ‖g (y + f v) - χ v * g y‖ ^ 2 ≤ (2 * δ * ‖g y‖) ^ 2 + (4 * exp (-δ * ρ)) ^ 2 := by
    have i : y + f v ∈ f.range ↔ y ∈ f.range := add_mem_cancel_right ⟨v, rfl⟩
    by_cases m : y ∈ f.range
    swap; · simp only [g, i, m]; simp; positivity
    have m' := i.2 m
    have a := (least _ m' (x y + v) (by simp [lift y m])).trans (norm_add_le ..)
    have b := (least _ m (x (y + f v) - v) (by simp [lift _ m'])).trans (norm_sub_le ..)
    have near : |‖g (y + f v)‖ - ‖g y‖| ≤ 2 * δ * ‖g y‖ := by
      have l : |δ * (‖x y‖ - ‖x (y + f v)‖)| ≤ δ := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      calc _ = |exp (δ * (‖x y‖ - ‖x (y + f v)‖)) - 1| * |‖g y‖| := by rw [← abs_mul, norm _ m, norm _ m', sub_mul, ← exp_add]; ring_nf
        _ ≤ _ := by grw [abs_exp_sub_one_le (l.trans le), l, abs_norm]
    obtain c | c := le_total ‖x y‖ ρ
    · refine le_add_of_le_of_nonneg (pow_le_pow_left₀ (norm_nonneg _) (le_of_eq_of_le ?_ near) 2) (sq_nonneg _)
      have e := h (x (y + f v) - (x y + v)) (by grw [norm_sub_le, norm_add_le]; linarith) (by simp [lift _ m, lift _ m'])
      rw [χ.map_sub_eq_div, div_eq_one] at e
      have : g (y + f v) - χ v * g y = (‖g (y + f v)‖ - ‖g y‖ : ℝ) * χ (x y + v) := by
        rw [norm _ m, norm _ m']; simp only [g, ite_eq_left m, ite_eq_left m', e, χ.map_add_eq_mul]; push_cast; ring
      simp [this, -Complex.ofReal_sub]
    · refine le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans ?_) 2)
      have : ‖g y‖ ≤ exp (-δ * ρ) := (norm y m).trans_le (exp_le_exp.2 (by nlinarith))
      rw [norm_mul, Circle.norm_coe]; nlinarith [le_of_abs_le near, norm_nonneg (g y)]
  obtain ⟨ξ, k⟩ := exists_char (ε := 20 * δ ^ 2) (one_pos.trans_le one) (t := fun j => f (Pi.single j 1)) (c := fun j => χ (Pi.single j 1)) fun j => by
    refine (sum_le_sum fun y _ => key _ (by simp [Pi.norm_single]) y).trans ?_
    have : card G * exp (-δ * ρ) ^ 2 ≤ δ ^ 2 := le_trans (by rw [mul_pow]; gcongr; exact_mod_cast Nat.le_self_pow two_ne_zero _) (pow_le_pow_left₀ (by positivity) big 2)
    simp only [mul_pow, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]; nlinarith [sq_nonneg δ]
  refine ⟨ξ, fun j => le_of_sq_le_sq ((single_le_sum (fun _ _ => by positivity) (mem_univ j)).trans (k.trans ?_)) (by positivity)⟩
  have : (card n : ℝ) ≤ card n ^ 2 := mod_cast Nat.le_self_pow two_ne_zero _
  nlinarith [sq_nonneg δ, sq_nonneg (card n * δ)]

omit pos le in
theorem exists_round (s t : ℝ) : ∃ k : ℤ, 4 * |s + k - t| ≤ ‖(𝐞 s - 𝐞 t : ℂ)‖ := by
  refine ⟨-round (s - t), ?_⟩
  have l : |s + (-round (s - t) : ℤ) - t| ≤ 1 / 2 := by convert abs_sub_round (s - t) using 2; push_cast; ring
  generalize -round (s - t) = k at *
  have : (𝐞 s - 𝐞 t : ℂ) = (Complex.exp (.I * (2 * (π * (s + k - t)) : ℝ)) - 1) * 𝐞 t := by
    rw [sub_one_mul, sub_left_inj, fourierChar_apply, fourierChar_apply, ← Complex.exp_add]
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, by push_cast; ring⟩
  have b := mul_abs_le_abs_sin (x := π * (s + k - t)) (by rw [abs_mul, abs_of_pos pi_pos]; nlinarith [pi_pos])
  rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_ne_zero] at b
  rw [this, norm_mul, Complex.norm_exp_I_mul_ofReal_sub_one]; simp; linarith

variable [NeZero q] (big : q ^ card m * exp (-δ * ρ) ≤ δ) (E : Matrix m n ℤ) {χ : n → ℝ}
  (h : ∀ v : n → ℤ, ‖v‖ ≤ 2 * ρ + 2 → (∀ l, (q : ℤ) ∣ (E *ᵥ v) l) → ∑ j, χ j * v j = 0)
include big h

theorem exists_near_form : ∃ (μ : m → ℤ) (φ : n → ℤ), ∀ j, |(μ ᵥ* E + q • φ) j - χ j| ≤ 2 * (card n * δ * q) := by
  classical
  have p : (0 : ℝ) < q := mod_cast NeZero.pos q
  let c := (Int.castAddHom (ZMod q)).compLeft m
  obtain ⟨ξ, k⟩ := exists_near_char pos le (c.comp E.mulVecLin.toAddMonoidHom) (ρ := ρ) (by simpa using big)
    (fourierChar.compAddMonoidHom (.mk' (fun v => (∑ j, χ j * v j) / q) (by simp [mul_add, sum_add_distrib, add_div]))) fun v l z => by
      simp [h v l fun l => (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (congrFun z l)]
  choose μ _ e using fun l => (Complex.isPrimitiveRoot_exp q (NeZero.ne q)).eq_pow_of_pow_eq_one (ξ := ξ (c (Pi.single l 1)))
    (by rw [← ξ.map_nsmul_eq_pow, ← ξ.map_zero_eq_one]; congr 1; ext; simp)
  have e v : ξ (c v) = 𝐞 (((μ ·) ⬝ᵥ v : ℤ) / q) := by
    induction v using Pi.single_induction with
    | zero => simp
    | add v w a b => simp only [map_add, AddChar.map_add_eq_mul, a, b, dotProduct_add, Int.cast_add, add_div, Circle.coe_mul]
    | single l z =>
      rw [dotProduct_single, show Pi.single l z = z • (Pi.single l 1 : m → ℤ) by rw [← Pi.single_smul']; simp, map_zsmul, ξ.map_zsmul_eq_zpow, ← e,
        ← Complex.exp_nat_mul, ← Complex.exp_int_mul, fourierChar_apply]
      push_cast; ring_nf
  choose φ r using fun j => exists_round ((((fun l => (μ l : ℤ)) ᵥ* E) j : ℤ) / q) (χ j / q)
  refine ⟨(μ ·), φ, fun j => ?_⟩
  have := (r j).trans (le_of_eq_of_le (by simp [e, Pi.single_apply]; rfl) (k j))
  calc _ = |(((fun l => (μ l : ℤ)) ᵥ* E) j : ℤ) / q + φ j - χ j / q| * |(q : ℝ)| := by rw [← abs_mul]; congr 1; simp; field_simp
    _ ≤ 2 * (card n * δ) * |(q : ℝ)| := by gcongr; linarith [show 0 ≤ card n * δ by positivity]
    _ = _ := by simp [mul_assoc]

theorem duality {x : n → ℝ} (k : ∀ (μ : m → ℤ) (φ : n → ℤ), (∀ l, |μ l| ≤ q) → (∀ j, |((μ ᵥ* E + q • φ) j : ℝ)| ≤ 5 * (card n * δ * q)) →
    ∑ j, (μ ᵥ* E + q • φ) j * x j = 0) : ∑ j, χ j * x j = 0 := by
  cases isEmpty_or_nonempty n
  · simp
  have p := NeZero.pos q
  have B0 : 0 < card n * δ * q := by positivity
  have k (μ : m → ℤ) (φ : n → ℤ) : (∀ j, |((μ ᵥ* E + q • φ) j : ℝ)| ≤ 5 * (card n * δ * q)) → ∑ j, (μ ᵥ* E + q • φ) j * x j = 0 := by
    have e : μ ᵥ* E + q • φ = (μ · % q) ᵥ* E + q • ((μ · / q) ᵥ* E + φ) := by
      rw [smul_add, ← add_assoc, ← smul_vecMul, ← add_vecMul]; congr 2; ext; simp [Int.emod_add_mul_ediv]
    exact e ▸ k _ _ fun l => (abs_of_nonneg (Int.emod_nonneg _ (by omega))).trans_le (Int.emod_lt_of_pos _ (by omega)).le
  obtain ⟨t, t0, l⟩ := exists_pos_mul_lt B0 ‖χ‖
  choose μ φ near using fun s : ℕ => exists_near_form pos le big E (χ := fun j => s * t * χ j) fun v a b => by simp [mul_assoc, ← mul_sum, h v a b]
  generalize card n * δ * q = B at *
  have zero s : ∑ j, (μ s ᵥ* E + q • φ s) j * x j = 0 := by
    induction s with
    | zero => exact k _ _ fun j => le_trans (by simp) ((near 0 j).trans (by linarith))
    | succ s z =>
      have := k (μ (s + 1) - μ s) (φ (s + 1) - φ s)
      rw [sub_vecMul, smul_sub, sub_add_sub_comm] at this
      simp only [Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib, z, sub_zero] at this
      refine this fun j => ?_
      have a := near s j
      have b := near (s + 1) j
      have c : |χ j * t| ≤ B := by grw [abs_mul, abs_of_pos t0, ← l, ← norm_le_pi_norm χ j]; rfl
      rw [Nat.cast_succ] at b
      rw [abs_le] at *; constructor <;> linarith
  by_contra z
  obtain ⟨s, l⟩ := exists_lt_nsmul (mul_pos t0 (abs_pos.2 z)) (∑ j, 2 * B * |x j|)
  refine l.not_ge ?_
  calc _ = |∑ j, ((μ s ᵥ* E + q • φ s) j - s * t * χ j) * x j| := by
        simp only [sub_mul, sum_sub_distrib, zero, mul_assoc, ← mul_sum]; simp [abs_of_pos t0]
    _ ≤ _ := (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => by grw [abs_mul, near])

end PCurvatureTheory.Hull.Steps
