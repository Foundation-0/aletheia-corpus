import Ising.Shared.Foundations.Prelude

/-!
# The real-variable core of the Ding–Song–Sun induction

Lemma 2.1 of Ding–Song–Sun (PTRF 2023) in the variables `a = tanh x`, `b = tanh y`,
`c = tanh h_v`, `t = tanh z`, `d = tanh H` (their (2.25)–(2.30)), where a shift of the field at
one vertex acts on its magnetisation by the Möbius map `m ↦ (m + d) / (1 + m d)`.

* `dss_exists_shift`: an explicit `d ∈ (-1, 1)` solving the two inequalities (2.30). With
  `k = 1 + (a - b) c / 2` and `s = (a + b) c / 2`, the choice is `d = s / (k (1 + a) + s)` when
  `a + b ≥ 0` (the first inequality is then an equality, and it is linear in `d`, so no
  intermediate value theorem is needed), and the mirror image otherwise.
* `dss_key_lemma`: the inequality (2.11).
* `dss_step_real`: the induction step (2.13)–(2.17) as a statement about real numbers.
* `dss_base_real`: the one-vertex inequality (2.2).

Departure from the paper: the hypothesis `b ≤ a` (their `x ≥ y`) is not needed.
-/

namespace Ising3D

/-- `1 + x y > 0` for `x, y ∈ (-1, 1)`. -/
theorem dss_one_add_mul_pos {x y : ℝ} (hx : -1 < x) (hx' : x < 1) (hy : -1 < y) (hy' : y < 1) :
    0 < 1 + x * y := by
  nlinarith [mul_pos (sub_pos.2 hx') (sub_pos.2 hy'), mul_pos (neg_lt_iff_pos_add'.1 hx)
    (neg_lt_iff_pos_add'.1 hy)]

/-- The factor `k = 1 + (a - b) c / 2` of (2.30) is positive. -/
theorem dss_factor_pos {a b c : ℝ} (ha : -1 < a) (hb' : b < 1) (hc : 0 ≤ c) (hc' : c < 1) :
    0 < 1 + (a - b) * c / 2 := by
  nlinarith [mul_nonneg hc (show (0 : ℝ) ≤ 2 + a - b by linarith)]

/-- The system (2.30) when `a + b ≥ 0`: the explicit solution `d = s / (k (1 + a) + s)`. -/
theorem dss_exists_shift_of_nonneg {a b c : ℝ} (ha : -1 < a) (hb' : b < 1) (hc : 0 ≤ c)
    (hc' : c < 1) (hab : 0 ≤ a + b) :
    ∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧
      (1 - d) * (1 + a * c) ≤ (1 + (a - b) * c / 2) * (1 + a * d) ∧
      (1 + d) * (1 - b * c) ≤ (1 + (a - b) * c / 2) * (1 + b * d) := by
  have hk := dss_factor_pos ha hb' hc hc'
  have hs : 0 ≤ (a + b) * c / 2 := by positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (1 + (a - b) * c / 2) * (1 + a) + (a + b) * c / 2 := ⟨_, rfl⟩
  have hk1 : 0 < (1 + (a - b) * c / 2) * (1 + a) := mul_pos hk (by linarith)
  have hPpos : 0 < P := by rw [hP]; linarith
  have hd : (a + b) * c / 2 / P * P = (a + b) * c / 2 := div_mul_cancel₀ _ hPpos.ne'
  have hd0 : 0 ≤ (a + b) * c / 2 / P := div_nonneg hs hPpos.le
  refine ⟨(a + b) * c / 2 / P, hd0, ?_, ?_, ?_⟩
  · rw [div_lt_one hPpos, hP]
    linarith
  · generalize (a + b) * c / 2 / P = d at hd hd0 ⊢
    have e : (1 + (a - b) * c / 2) * (1 + a * d) - (1 - d) * (1 + a * c) =
        d * P - (a + b) * c / 2 := by rw [hP]; ring
    linarith
  · generalize (a + b) * c / 2 / P = d at hd hd0 ⊢
    have e : (1 + (a - b) * c / 2) * (1 + b * d) - (1 + d) * (1 - b * c) =
        (a + b) * c / 2 - d * P + d * (a + b) * (c + (1 + (a - b) * c / 2)) := by rw [hP]; ring
    have h3 : 0 ≤ d * (a + b) * (c + (1 + (a - b) * c / 2)) :=
      mul_nonneg (mul_nonneg hd0 hab) (by linarith)
    linarith

/-- The system (2.30) of Ding–Song–Sun has a solution `d ∈ (-1, 1)`. -/
theorem dss_exists_shift {a b c : ℝ} (ha : -1 < a) (hb' : b < 1) (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ d : ℝ, -1 < d ∧ d < 1 ∧
      (1 - d) * (1 + a * c) ≤ (1 + (a - b) * c / 2) * (1 + a * d) ∧
      (1 + d) * (1 - b * c) ≤ (1 + (a - b) * c / 2) * (1 + b * d) := by
  by_cases hab : 0 ≤ a + b
  · obtain ⟨d, hd, hd', h1, h2⟩ := dss_exists_shift_of_nonneg ha hb' hc hc' hab
    exact ⟨d, by linarith, hd', h1, h2⟩
  · obtain ⟨d, hd, hd', h1, h2⟩ := dss_exists_shift_of_nonneg (a := -b) (b := -a)
      (by linarith) (by linarith) hc hc' (by linarith)
    refine ⟨-d, by linarith, by linarith, ?_, ?_⟩
    · have e1 : (1 - -d) * (1 + a * c) = (1 + d) * (1 - -a * c) := by ring
      have e2 : (1 + (a - b) * c / 2) * (1 + a * -d) =
          (1 + (-b - -a) * c / 2) * (1 + -a * d) := by ring
      rw [e1, e2]
      exact h2
    · have e1 : (1 + -d) * (1 - b * c) = (1 - d) * (1 + -b * c) := by ring
      have e2 : (1 + (a - b) * c / 2) * (1 + b * -d) =
          (1 + (-b - -a) * c / 2) * (1 + -b * d) := by ring
      rw [e1, e2]
      exact h1

/-- Comparing the coefficients of `c₊` in (2.11): one inequality of (2.30) gives one inequality
of (2.29), for every mixture weight `α` with `α k ≤ 1 - c`. -/
theorem dss_coefficient_bound {a c d k α : ℝ} (ha : -1 < a) (ha' : a < 1) (hc : 0 ≤ c)
    (hc' : c < 1) (hd : -1 < d) (hd' : d < 1) (hα : 0 ≤ α) (hαk : α * k ≤ 1 - c)
    (h : (1 - d) * (1 + a * c) ≤ k * (1 + a * d)) :
    (a + c) / (1 + a * c) ≤ α * ((a + d) / (1 + a * d)) + (1 - α) := by
  have h1 : 0 < 1 + a * c := dss_one_add_mul_pos ha ha' (by linarith) hc'
  have h2 : 0 < 1 + a * d := dss_one_add_mul_pos ha ha' hd hd'
  have h3 : α * (1 - d) * (1 + a * c) ≤ (1 - c) * (1 + a * d) := by
    nlinarith [mul_le_mul_of_nonneg_left h hα, mul_le_mul_of_nonneg_right hαk h2.le]
  have e : α * ((a + d) / (1 + a * d)) + (1 - α) - (a + c) / (1 + a * c) =
      (1 - a) * ((1 - c) * (1 + a * d) - α * (1 - d) * (1 + a * c)) /
        ((1 + a * c) * (1 + a * d)) := by
    field_simp
    ring
  have h4 : 0 ≤ α * ((a + d) / (1 + a * d)) + (1 - α) - (a + c) / (1 + a * c) := by
    rw [e]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos h1 h2).le
  linarith

/-- **Lemma 2.1 of Ding–Song–Sun**, inequality (2.11), in the variables (2.25): there is a
common shift `d = tanh H` such that the pair `(m_v(g + h), m_v(g - h))` is dominated by the
`α`-mixture of the shifted pair and `(1, -1)`, where `α = (1 - c) / (1 + t c)` is the weight with
`(t + c) / (1 + t c) = α t + (1 - α)`. -/
theorem dss_key_lemma {a b c t cp cm : ℝ} (ha : -1 < a) (ha' : a < 1) (hb : -1 < b)
    (hb' : b < 1) (hc : 0 ≤ c) (hc' : c < 1) (ht : -1 < t) (hab : a - b ≤ 2 * t)
    (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    ∃ d : ℝ, -1 < d ∧ d < 1 ∧
      cp * ((a + c) / (1 + a * c)) - cm * ((b - c) / (1 - b * c)) ≤
        (1 - c) / (1 + t * c) * (cp * ((a + d) / (1 + a * d)) - cm * ((b + d) / (1 + b * d))) +
          (1 - (1 - c) / (1 + t * c)) * (cp + cm) := by
  obtain ⟨d, hd, hd', h1, h2⟩ := dss_exists_shift ha hb' hc hc'
  refine ⟨d, hd, hd', ?_⟩
  have h1t : 0 < 1 + t * c := by nlinarith [mul_nonneg hc (show (0 : ℝ) ≤ 1 + t by linarith)]
  have hα : 0 ≤ (1 - c) / (1 + t * c) := div_nonneg (by linarith) h1t.le
  have hαk : (1 - c) / (1 + t * c) * (1 + (a - b) * c / 2) ≤ 1 - c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h1t]
    have h5 : 1 + (a - b) * c / 2 ≤ 1 + t * c := by nlinarith [mul_nonneg hc (sub_nonneg.2 hab)]
    exact mul_le_mul_of_nonneg_left h5 (by linarith)
  have hA := dss_coefficient_bound ha ha' hc hc' hd hd' hα hαk h1
  have hB := dss_coefficient_bound (a := -b) (d := -d) (by linarith) (by linarith) hc hc'
    (by linarith) (by linarith) hα hαk (by
      have e1 : (1 - -d) * (1 + -b * c) = (1 + d) * (1 - b * c) := by ring
      have e2 : (1 + (a - b) * c / 2) * (1 + -b * -d) =
          (1 + (a - b) * c / 2) * (1 + b * d) := by ring
      rw [e1, e2]
      exact h2)
  have e3 : (-b + c) / (1 + -b * c) = -((b - c) / (1 - b * c)) := by
    rw [← neg_div]
    congr 1 <;> ring
  have e4 : (-b + -d) / (1 + -b * -d) = -((b + d) / (1 + b * d)) := by
    rw [← neg_div]
    congr 1 <;> ring
  rw [e3, e4] at hB
  generalize (1 - c) / (1 + t * c) = α at hα hA hB ⊢
  generalize (a + c) / (1 + a * c) = X at hA ⊢
  generalize (a + d) / (1 + a * d) = X' at hA ⊢
  generalize (b - c) / (1 - b * c) = Y at hB ⊢
  generalize (b + d) / (1 + b * d) = Y' at hB ⊢
  nlinarith [mul_le_mul_of_nonneg_left hA hcp, mul_le_mul_of_nonneg_left hB hcm]

/-- The mixture weight `α = (1 - c) / (1 + t c)` of (2.20) writes `(t + c) / (1 + t c)` as the
`α`-mixture of `t` and `1`. -/
theorem dss_mixture_eq {c t : ℝ} (hc : 0 ≤ c) (ht : -1 < t) (hc' : c < 1) :
    (t + c) / (1 + t * c) = (1 - c) / (1 + t * c) * t + (1 - (1 - c) / (1 + t * c)) := by
  have h1t : 0 < 1 + t * c := by nlinarith [mul_nonneg hc (show (0 : ℝ) ≤ 1 + t by linarith)]
  field_simp
  ring

/-- **The induction step (2.13)–(2.17) of Ding–Song–Sun as a statement about reals.** Here
`A ± c m` are the magnetisations at `o` as affine functions of the magnetisation `m` at `v`
(for the fields `g + h`, `g - h` and `h`), `IH1` is the hypothesis with the field at `v` reset
to a common value, and `IH2` the hypothesis with the spin at `v` frozen to `±1`. -/
theorem dss_step_real {a b c t Ap Am A0 cp cm c0 : ℝ} (ha : -1 < a) (ha' : a < 1)
    (hb : -1 < b) (hb' : b < 1) (hc : 0 ≤ c) (hc' : c < 1) (ht : -1 < t)
    (hab : a - b ≤ 2 * t) (hcp : 0 ≤ cp) (hcm : 0 ≤ cm)
    (IH1 : ∀ d : ℝ, -1 < d → d < 1 →
      Ap + cp * ((a + d) / (1 + a * d)) - (Am + cm * ((b + d) / (1 + b * d))) ≤
        2 * (A0 + c0 * t))
    (IH2 : Ap + cp - (Am - cm) ≤ 2 * (A0 + c0)) :
    Ap + cp * ((a + c) / (1 + a * c)) - (Am + cm * ((b - c) / (1 - b * c))) ≤
      2 * (A0 + c0 * ((t + c) / (1 + t * c))) := by
  obtain ⟨d, hd, hd', hkey⟩ := dss_key_lemma ha ha' hb hb' hc hc' ht hab hcp hcm
  have h1t : 0 < 1 + t * c := by nlinarith [mul_nonneg hc (show (0 : ℝ) ≤ 1 + t by linarith)]
  have hα : 0 ≤ (1 - c) / (1 + t * c) := div_nonneg (by linarith) h1t.le
  have hα' : (1 - c) / (1 + t * c) ≤ 1 := by
    rw [div_le_one h1t]
    nlinarith [mul_nonneg hc (show (0 : ℝ) ≤ 1 + t by linarith)]
  rw [dss_mixture_eq hc ht hc']
  have h1 := IH1 d hd hd'
  generalize (1 - c) / (1 + t * c) = α at hα hα' hkey ⊢
  generalize (a + c) / (1 + a * c) = X at hkey ⊢
  generalize (a + d) / (1 + a * d) = X' at hkey h1 ⊢
  generalize (b - c) / (1 - b * c) = Y at hkey ⊢
  generalize (b + d) / (1 + b * d) = Y' at hkey h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 hα,
    mul_le_mul_of_nonneg_left IH2 (sub_nonneg.2 hα')]

/-- **The one-vertex case (2.2) of Ding–Song–Sun**: `tanh(x + h) - tanh(x - h) ≤ 2 tanh h`, with
`a = tanh x` and `c = tanh h`. -/
theorem dss_base_real {a c : ℝ} (ha : -1 < a) (ha' : a < 1) (hc : 0 ≤ c) (hc' : c < 1) :
    (a + c) / (1 + a * c) - (a - c) / (1 - a * c) ≤ c - -c := by
  have h1 : 0 < 1 + a * c := dss_one_add_mul_pos ha ha' (by linarith) hc'
  have h2 : 0 < 1 - a * c := by
    have := dss_one_add_mul_pos (x := -a) (y := c) (by linarith) (by linarith) (by linarith) hc'
    linarith
  rw [div_sub_div _ _ h1.ne' h2.ne', div_le_iff₀ (mul_pos h1 h2)]
  nlinarith [mul_nonneg (mul_nonneg hc (sq_nonneg a)) (show (0 : ℝ) ≤ 1 - c ^ 2 by nlinarith)]

/-- `tanh` of a nonnegative number lies in `[0, 1)`. -/
theorem dss_tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))) (by positivity)

end Ising3D
