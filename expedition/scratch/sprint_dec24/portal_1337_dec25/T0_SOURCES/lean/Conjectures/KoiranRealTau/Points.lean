import Conjectures.KoiranRealTau.Analysis
import Conjectures.KoiranRealTau.ArctanLower

/-!
# The test points at which the derivative alternates in sign
-/

namespace KoiranRealTau

open Real Finset

noncomputable section

section params

variable (n : ℕ) (η : ℝ)

/-- Half width of the `j`-th interval. -/
def ww (j : ℕ) : ℝ := (1 - η) * δ j / 2

/-- Half the total angle swept in the `j`-th interval. -/
def al (j : ℕ) : ℝ := Real.arctan (ww η j / A)

/-- The number of half-periods in the `j`-th interval, over two. -/
def uu (j : ℕ) : ℝ := ((n + 1 : ℝ) * al η j) / Real.pi

/-- The number of points used in the `j`-th interval. -/
def Nn (j : ℕ) : ℕ := ⌊2 * uu n η j⌋₊

/-- The first index used. -/
def mm0 (j : ℕ) : ℕ := ⌈((n : ℝ) + 1) / 2 - uu n η j - 1 / 2⌉₊

/-- The test point. -/
def tpt (j m : ℕ) : ℝ :=
  c j + A * Real.tan (((m : ℝ) + 1 / 2) * Real.pi / (n + 1) - Real.pi / 2)

end params

variable {n : ℕ} {η : ℝ}

lemma al_lt (j : ℕ) : al η j < Real.pi / 2 := Real.arctan_lt_pi_div_two _

lemma uu_lt (j : ℕ) : uu n η j < ((n : ℝ) + 1) / 2 := by
  have := al_lt (η := η) j
  have hπ := Real.pi_pos
  unfold uu
  rw [div_lt_iff₀ hπ]
  nlinarith [al_lt (η := η) j]

lemma al_nonneg (hη : η ≤ 1) (j : ℕ) : 0 ≤ al η j := by
  unfold al
  rw [Real.arctan_nonneg]
  have := δ_pos j
  have := A_pos
  unfold ww
  positivity

lemma uu_nonneg (hη : η ≤ 1) (j : ℕ) : 0 ≤ uu n η j := by
  unfold uu
  have := al_nonneg hη j
  have := Real.pi_pos
  positivity

lemma range_ok (hη : η ≤ 1) (j m : ℕ) (h1 : mm0 n η j ≤ m) (h2 : m < mm0 n η j + Nn n η j) :
    |((m : ℝ) + 1 / 2) * Real.pi / (n + 1) - Real.pi / 2| ≤ al η j := by
  have hπ := Real.pi_pos
  have hn : (0 : ℝ) < n + 1 := by positivity
  set u := uu n η j with hu
  have hu0 : 0 ≤ u := uu_nonneg hη j
  have hal : al η j = u * Real.pi / (n + 1) := by
    rw [hu]; unfold uu; field_simp
  have hlow : ((n : ℝ) + 1) / 2 - u - 1 / 2 ≤ m := by
    have := Nat.le_ceil (((n : ℝ) + 1) / 2 - u - 1 / 2)
    have h3 : ((mm0 n η j : ℕ) : ℝ) ≤ m := by exact_mod_cast h1
    exact this.trans h3
  have hup : (m : ℝ) + 1 / 2 ≤ ((n : ℝ) + 1) / 2 + u := by
    have hm : (m : ℝ) + 1 ≤ mm0 n η j + Nn n η j := by exact_mod_cast h2
    have hN : (Nn n η j : ℝ) ≤ 2 * u := Nat.floor_le (by positivity)
    have hc : (mm0 n η j : ℝ) < ((n : ℝ) + 1) / 2 - u - 1 / 2 + 1 := by
      have hlt := uu_lt (n := n) (η := η) j
      rcases lt_or_ge (((n : ℝ) + 1) / 2 - u - 1 / 2) 0 with h | h
      · have : mm0 n η j = 0 := Nat.ceil_eq_zero.2 h.le
        rw [this]; push_cast; linarith
      · exact Nat.ceil_lt_add_one h
    linarith
  have hy : ((m : ℝ) + 1 / 2) * Real.pi / (n + 1) - Real.pi / 2 =
      ((m : ℝ) + 1 / 2 - ((n : ℝ) + 1) / 2) * (Real.pi / (n + 1)) := by
    field_simp
  have hal2 : al η j = u * (Real.pi / (n + 1)) := by rw [hal]; ring
  have hpos : 0 < Real.pi / (n + 1) := by positivity
  rw [hy, hal2, abs_mul, abs_of_pos hpos]
  refine mul_le_mul_of_nonneg_right ?_ hpos.le
  rw [abs_le]
  constructor <;> linarith


lemma tpt_arg (hη : η ≤ 1) {j m : ℕ} (h1 : mm0 n η j ≤ m) (h2 : m < mm0 n η j + Nn n η j) :
    Real.arctan ((tpt n j m - c j) / A) = ((m : ℝ) + 1 / 2) * Real.pi / (n + 1) - Real.pi / 2 := by
  have hA := A_pos
  have hr := range_ok hη j m h1 h2
  have hal := al_lt (η := η) j
  have hπ := Real.pi_pos
  have : (tpt n j m - c j) / A = Real.tan (((m : ℝ) + 1 / 2) * Real.pi / (n + 1) - Real.pi / 2) := by
    unfold tpt; field_simp; ring
  rw [this]
  rw [abs_le] at hr
  exact Real.arctan_tan (by linarith [hr.1]) (by linarith [hr.2])

lemma tpt_close (hη : η ≤ 1) {j m : ℕ} (h1 : mm0 n η j ≤ m) (h2 : m < mm0 n η j + Nn n η j) :
    |tpt n j m - c j| ≤ ww η j := by
  have hA := A_pos
  have hr := range_ok hη j m h1 h2
  have hat := tpt_arg hη h1 h2
  rw [abs_le] at hr ⊢
  have hw : 0 ≤ ww η j := by
    unfold ww; have := δ_pos j; nlinarith
  have e1 : (tpt n j m - c j) / A ≤ ww η j / A := by
    rw [← Real.arctan_le_arctan_iff, hat]
    exact hr.2
  have e2 : -(ww η j / A) ≤ (tpt n j m - c j) / A := by
    rw [← Real.arctan_le_arctan_iff, Real.arctan_neg, hat]
    have : al η j = Real.arctan (ww η j / A) := rfl
    linarith [hr.1]
  constructor
  · exact (div_le_div_iff_of_pos_right hA).1 (by rw [neg_div]; exact e2)
  · exact (div_le_div_iff_of_pos_right hA).1 e1

lemma theta_tpt (hη : η ≤ 1) {j m : ℕ} (h1 : mm0 n η j ≤ m) (h2 : m < mm0 n η j + Nn n η j) :
    θ j (tpt n j m) = ((m : ℝ) + 1 / 2) * Real.pi / (n + 1) := by
  unfold θ
  rw [tpt_arg hη h1 h2]; ring

lemma sin_tpt (hη : η ≤ 1) {j m : ℕ} (h1 : mm0 n η j ≤ m) (h2 : m < mm0 n η j + Nn n η j) :
    Real.sin (((n + 1 : ℕ) : ℝ) * θ j (tpt n j m)) = (-1) ^ m := by
  rw [theta_tpt hη h1 h2]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have : ((n + 1 : ℕ) : ℝ) * (((m : ℝ) + 1 / 2) * Real.pi / (n + 1)) = (m : ℝ) * Real.pi + Real.pi / 2 := by
    push_cast; field_simp
  rw [this, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

lemma sign_tpt (hη : η ≤ 1) (hη0 : 0 < η) (hη2 : η ≤ 1 / 2) {j m : ℕ} (hj : 1 ≤ j)
    (h1 : mm0 n η j ≤ m) (h2 : m < mm0 n η j + Nn n η j)
    (hB : 48 / (η * δ j ^ 2) / R j ^ n < 2 / (r j * ρ j (tpt n j m) ^ (n + 1))) :
    (-1 : ℝ) ^ m * (iteratedDeriv n g ((tpt n j m : ℝ) : ℂ)).re < 0 := by
  have hme := main_estimate hj hη0 hη2 (tpt_close hη h1 h2) n
  rw [sin_tpt hη h1 h2] at hme
  set X := iteratedDeriv n g ((tpt n j m : ℝ) : ℂ) / n.factorial with hX
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hre : ((-1 : ℝ) ^ m) * X.re + 2 / (r j * ρ j (tpt n j m) ^ (n + 1)) ≤
      48 / (η * δ j ^ 2) / R j ^ n := by
    have h3 : |(X + (((2 * (-1) ^ m / (r j * ρ j (tpt n j m) ^ (n + 1)) : ℝ)) : ℂ)).re|
        ≤ 48 / (η * δ j ^ 2) / R j ^ n :=
      (Complex.abs_re_le_norm _).trans hme
    rw [Complex.add_re, Complex.ofReal_re] at h3
    have hsq : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by rw [← mul_pow]; simp
    have h4 := (abs_le.1 h3).2
    have h5 : ((-1 : ℝ) ^ m) * (X.re + 2 * (-1) ^ m / (r j * ρ j (tpt n j m) ^ (n + 1))) =
        ((-1 : ℝ) ^ m) * X.re + 2 / (r j * ρ j (tpt n j m) ^ (n + 1)) := by
      calc ((-1 : ℝ) ^ m) * (X.re + 2 * (-1) ^ m / (r j * ρ j (tpt n j m) ^ (n + 1)))
          = ((-1 : ℝ) ^ m) * X.re +
            (((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m)) * 2 / (r j * ρ j (tpt n j m) ^ (n + 1)) := by ring
        _ = _ := by rw [hsq, one_mul]
    have h6 : |((-1 : ℝ) ^ m) * (X.re + 2 * (-1) ^ m / (r j * ρ j (tpt n j m) ^ (n + 1)))| =
        |X.re + 2 * (-1) ^ m / (r j * ρ j (tpt n j m) ^ (n + 1))| := by
      rw [abs_mul]; simp
    rw [← h5]
    calc _ ≤ |((-1 : ℝ) ^ m) * (X.re + 2 * (-1) ^ m / (r j * ρ j (tpt n j m) ^ (n + 1)))| :=
          le_abs_self _
      _ = |X.re + 2 * (-1) ^ m / (r j * ρ j (tpt n j m) ^ (n + 1))| := h6
      _ ≤ _ := h3
  have hlt : (-1 : ℝ) ^ m * X.re < 0 := by linarith
  have e : (iteratedDeriv n g ((tpt n j m : ℝ) : ℂ)).re = n.factorial * X.re := by
    rw [hX]
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [Complex.div_natCast_re]
    field_simp
  rw [e]
  nlinarith


lemma tpt_mono (hη : η ≤ 1) {j m m' : ℕ} (hmm : m ≤ m')
    (h1 : mm0 n η j ≤ m) (h2 : m < mm0 n η j + Nn n η j)
    (h1' : mm0 n η j ≤ m') (h2' : m' < mm0 n η j + Nn n η j) :
    tpt n j m ≤ tpt n j m' := by
  have hA := A_pos
  have hr := range_ok hη j m h1 h2
  have hr' := range_ok hη j m' h1' h2'
  have hal := al_lt (η := η) j
  rw [abs_le] at hr hr'
  unfold tpt
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hπ := Real.pi_pos
  have hlt : ((m : ℝ) + 1 / 2) * Real.pi / (n + 1) - Real.pi / 2 ≤
      ((m' : ℝ) + 1 / 2) * Real.pi / (n + 1) - Real.pi / 2 := by
    have : (m : ℝ) ≤ m' := by exact_mod_cast hmm
    have : ((m : ℝ) + 1 / 2) * Real.pi / (n + 1) ≤ ((m' : ℝ) + 1 / 2) * Real.pi / (n + 1) := by
      gcongr
    linarith
  have := Real.strictMonoOn_tan.monotoneOn
    (show _ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (show _ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hr'.1], by linarith [hr'.2]⟩)
    hlt
  nlinarith

lemma tpt_strictMono (hη : η ≤ 1) {j m : ℕ}
    (h1 : mm0 n η j ≤ m) (h2 : m + 1 < mm0 n η j + Nn n η j) :
    tpt n j m < tpt n j (m + 1) := by
  have hA := A_pos
  have hr := range_ok hη j m h1 (by omega)
  have hr' := range_ok hη j (m + 1) (by omega) h2
  have hal := al_lt (η := η) j
  rw [abs_le] at hr hr'
  unfold tpt
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hπ := Real.pi_pos
  have hlt : ((m : ℝ) + 1 / 2) * Real.pi / (n + 1) - Real.pi / 2 <
      (((m + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi / (n + 1) - Real.pi / 2 := by
    have : ((m : ℝ) + 1 / 2) * Real.pi / (n + 1) < (((m + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi / (n + 1) := by
      gcongr
      linarith
    linarith
  have := Real.strictMonoOn_tan
    (show _ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (show _ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hr'.1], by linarith [hr'.2]⟩)
    hlt
  nlinarith

lemma columns_sep (hη : 0 < η) {j j' : ℕ} (hjj : j < j') :
    c j + ww η j < c j' - ww η j' := by
  have h1 : c (j + 1) ≤ c j' := c_mono hjj
  have h2 : δ j' ≤ δ j := δ_anti hjj.le
  have h3 : δ j = c (j + 1) - c j := rfl
  have h4 := δ_pos j
  have h5 := δ_pos j'
  unfold ww
  nlinarith


/-- The index set of the pairs of consecutive test points. -/
def idxSet (n : ℕ) (η : ℝ) (J : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 J).sigma fun j => Finset.Ico (mm0 n η j) (mm0 n η j + Nn n η j - 1)

lemma idxSet_card (n : ℕ) (η : ℝ) (J : ℕ) :
    (idxSet n η J).card = ∑ j ∈ Finset.Icc 1 J, (Nn n η j - 1) := by
  rw [idxSet, Finset.card_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.card_Ico]; omega

lemma mem_idxSet {J : ℕ} {i : Σ _ : ℕ, ℕ} (hi : i ∈ idxSet n η J) :
    1 ≤ i.1 ∧ i.1 ≤ J ∧ mm0 n η i.1 ≤ i.2 ∧ i.2 + 1 < mm0 n η i.1 + Nn n η i.1 := by
  rw [idxSet, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico] at hi
  omega

lemma idx_lt (hη : η ≤ 1) {J : ℕ} {i : Σ _ : ℕ, ℕ} (hi : i ∈ idxSet n η J) :
    tpt n i.1 i.2 < tpt n i.1 (i.2 + 1) := by
  obtain ⟨_, _, h1, h2⟩ := mem_idxSet hi
  exact tpt_strictMono hη h1 h2

lemma idx_disj (hη : 0 < η) (hη1 : η ≤ 1) {J : ℕ} {i i' : Σ _ : ℕ, ℕ}
    (hi : i ∈ idxSet n η J) (hi' : i' ∈ idxSet n η J) (hne : i ≠ i') :
    tpt n i.1 (i.2 + 1) ≤ tpt n i'.1 i'.2 ∨ tpt n i'.1 (i'.2 + 1) ≤ tpt n i.1 i.2 := by
  obtain ⟨a1, a2, a3, a4⟩ := mem_idxSet hi
  obtain ⟨b1, b2, b3, b4⟩ := mem_idxSet hi'
  obtain ⟨j, m⟩ := i
  obtain ⟨j', m'⟩ := i'
  simp only at a1 a2 a3 a4 b1 b2 b3 b4 ⊢
  rcases lt_trichotomy j j' with h | h | h
  · left
    have e1 := tpt_close hη1 (j := j) (m := m + 1) (by omega) a4
    have e2 := tpt_close hη1 (j := j') (m := m') b3 (by omega)
    have := columns_sep hη h
    rw [abs_le] at e1 e2
    linarith
  · subst h
    have hm : m ≠ m' := by
      intro hm; subst hm; exact hne rfl
    rcases lt_or_gt_of_ne hm with h | h
    · left
      exact tpt_mono hη1 (by omega) (by omega) a4 b3 (by omega)
    · right
      exact tpt_mono hη1 (by omega) (by omega) b4 a3 (by omega)
  · right
    have e1 := tpt_close hη1 (j := j') (m := m' + 1) (by omega) b4
    have e2 := tpt_close hη1 (j := j) (m := m) a3 (by omega)
    have := columns_sep hη h
    rw [abs_le] at e1 e2
    linarith

end

end KoiranRealTau
