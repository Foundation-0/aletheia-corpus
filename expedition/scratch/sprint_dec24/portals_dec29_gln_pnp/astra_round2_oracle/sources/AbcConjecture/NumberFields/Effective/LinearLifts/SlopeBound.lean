import AbcConjecture.NumberFields.Effective.LinearLifts.Statement

noncomputable section
namespace AbcNumberFields.E.LiftsS
open AbcFoundations AbcFoundations.JetTheory

private theorem large_of_small {u L : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 1 ≤ 2 * L * u ^ 40) :
    10 ^ 9 ≤ L * u ^ 30 := by
  by_contra h
  push Not at h
  have small : u ^ 10 ≤ (1 / 1000) ^ 10 := pow_le_pow_left₀ hu0.le hu 10
  have split : L * u ^ 40 = L * u ^ 30 * u ^ 10 := by ring
  have pos : 0 < u ^ 10 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h.le pos.le]

private theorem small_powers {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) : u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 ≤ u := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have h3 : u ^ 3 ≤ (1 / 1000) ^ 3 := pow_le_pow_left₀ hu0.le hu 3
  have h6 : u ^ 6 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have h10 : u ^ 10 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have sum : u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10 ≤ 1 := by linarith
  have split : u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 = u * (u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10) := by ring
  rw [split]
  nlinarith [mul_le_mul_of_nonneg_left sum hu0.le]

private theorem degree_term {u M D X ν : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hM : 0 ≤ M) (hD0 : 0 ≤ D)
    (hD : D ≤ (1 + u ^ 4) * M) (νm : 0 < ν - 1) (ratio : X - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1)) :
    X * (D / (ν - 1)) ≤ (1 + u) * M := by
  have h1 : X / (ν - 1) ≤ 1 + 4 * u ^ 7 := by rw [div_le_iff₀ νm]; linarith
  have h4 := mul_le_mul_of_nonneg_left (small_powers hu0 hu) hM
  calc X * (D / (ν - 1)) = D * (X / (ν - 1)) := by ring
    _ ≤ D * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_left h1 hD0
    _ ≤ (1 + u ^ 4) * M * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = M + M * (u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11) := by ring
    _ ≤ (1 + u) * M := by linarith

private theorem error_term {u L M X e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L) (hX : X ≤ 3 * L * u)
    (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10) (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (4 * e) ≤ u / 2 * M := by
  have u6 : u ^ 6 ≤ (1 / 1000) ^ 6 := pow_le_pow_left₀ hu0.le hu 6
  have h2 := mul_le_mul_of_nonneg_left u6 (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 2)
  calc X * (4 * e) ≤ 3 * L * u * (4 * (3 * L * u ^ 10)) :=
        mul_le_mul hX (by linarith) (by positivity) (by positivity)
    _ = 36 * (L ^ 2 * u ^ 5 * u ^ 6) := by ring
    _ ≤ u / 2 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 2 * M := h3

private theorem quadratic_term {u L M X ν K e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (ν0 : 0 < ν)
    (hX : X ≤ 2 * ν) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (K * e ^ 2 / ν) ≤ u / 4 * M := by
  have h1 : X / ν ≤ 2 := by rw [div_le_iff₀ ν0]; linarith
  have h2 : e ^ 2 ≤ (3 * L * u ^ 10) ^ 2 := pow_le_pow_left₀ he0 he 2
  have h3 : K * e ^ 2 ≤ 18 * L ^ 2 * u ^ 6 :=
    calc K * e ^ 2 ≤ K * (3 * L * u ^ 10) ^ 2 := mul_le_mul_of_nonneg_left h2 hK0
      _ = 9 * L ^ 2 * u ^ 6 * (K * u ^ 14) := by ring
      _ ≤ 9 * L ^ 2 * u ^ 6 * 2 := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 18 * L ^ 2 * u ^ 6 := by ring
  have h5 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4)
  have h6 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  calc X * (K * e ^ 2 / ν) = X / ν * (K * e ^ 2) := by ring
    _ ≤ 2 * (18 * L ^ 2 * u ^ 6) := mul_le_mul h1 h3 (by positivity) (by norm_num)
    _ = 36 * (L ^ 2 * u ^ 5 * u) := by ring
    _ ≤ u / 4 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M := h5

private theorem rounding_term {u L M X K : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L)
    (hX : X ≤ 3 * L * u) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (big : 864 ≤ L * u ^ 18)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (9 * (K + 2)) ≤ u / 4 * M := by
  have pos : 0 < u ^ 14 := by positivity
  refine le_of_mul_le_mul_right ?_ pos
  have u14 : u ^ 14 ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4 * u ^ 14)
  have h4 : 864 * (L * u) ≤ L * u ^ 18 * (L * u) := mul_le_mul_of_nonneg_right big (by positivity)
  calc X * (9 * (K + 2)) * u ^ 14 = 9 * X * (K * u ^ 14 + 2 * u ^ 14) := by ring
    _ ≤ 9 * (3 * L * u) * 4 := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ u / 4 * u ^ 14 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M * u ^ 14 := by linarith

private theorem factor_bound {u L w ν e K D : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 1 ≤ 2 * L * u ^ 40)
    (hw : u ^ 4 / 2 ≤ w) (hD0 : 0 ≤ D) (hD : D ≤ (1 + u ^ 4) * (L ^ 2 * w)) (hν1 : L * u ^ 2 / 2 ≤ ν)
    (hν2 : ν ≤ 2 * L * u) (he0 : 0 ≤ e) (he : e ≤ 2 * L * u ^ 10 + 6) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) :
    10 ≤ ν ∧ e ≤ ν / 5 ∧
      (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) ≤ (1 + 3 * u) * (L ^ 2 * w) := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have big := large_of_small hu0 hu hL
  have L0 : 0 ≤ L := by
    by_contra h
    have : L * u ^ 30 < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by positivity)
    linarith
  have lower (k : ℕ) (hk : k ≤ 30) : 10 ^ 9 ≤ L * u ^ k :=
    big.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu0.le u1 hk) L0)
  have shift (k m : ℕ) : L * u ^ (k + m) ≤ L * u ^ k * (1 / 1000) ^ m := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu m) (by positivity)
  have p1 := lower 1 (by norm_num)
  have p2 := lower 2 (by norm_num)
  have p9 := lower 9 (by norm_num)
  have p10 := lower 10 (by norm_num)
  have p18 := lower 18 (by norm_num)
  have s2 := shift 2 8
  have s9 := shift 9 1
  have s1 := shift 1 9
  norm_num at s2 s9 s1
  have e3 : e ≤ 3 * L * u ^ 10 := by linarith
  have e1 : e + 14 ≤ ν := by linarith
  have hν : 10 ≤ ν := by linarith
  refine ⟨hν, by linarith, ?_⟩
  have M0 : L ^ 2 * u ^ 4 / 2 ≤ L ^ 2 * w := by
    have := mul_le_mul_of_nonneg_left hw (sq_nonneg L)
    linarith
  have Mnn : 0 ≤ L ^ 2 * w := le_trans (by positivity) M0
  have uM : 0 ≤ u * (L ^ 2 * w) := mul_nonneg hu0.le Mnn
  have X3 : ν + e + 14 ≤ 3 * L * u := by linarith
  have ratio : ν + e + 14 - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hν1 (by positivity : (0 : ℝ) ≤ 4 * u ^ 7)
    have u7 : u ^ 7 ≤ 1 := pow_le_one₀ hu0.le u1
    have h2 : 4 * u ^ 7 * (L * u ^ 2 / 2) = 2 * (L * u ^ 9) := by ring
    linarith
  have termA := degree_term hu0 hu Mnn hD0 hD (by linarith) ratio
  have termB := error_term hu0 hu L0 X3 he0 e3 M0
  have termC := quadratic_term (ν := ν) (X := ν + e + 14) hu0 hu (by linarith) (by linarith) hK0 hK he0 e3 M0
  have termD := rounding_term (X := ν + e + 14) hu0 hu L0 X3 hK0 hK (by linarith) M0
  have split : (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) =
      (ν + e + 14) * (D / (ν - 1)) + (ν + e + 14) * (4 * e) + (ν + e + 14) * (K * e ^ 2 / ν) +
        (ν + e + 14) * (9 * (K + 2)) := by ring
  rw [split]
  linarith

private theorem width_bounds {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) : 3 * η / 4 ≤ wd η * (1 + η / 2) ∧ wd η ≤ η := by
  have a0 : 0 < 1 + η / 2 := by linarith
  have b0 : 0 < 1 - η / 4 := by linarith
  have q0 : 0 < (1 + η / 2) / (1 - η / 4) := div_pos a0 b0
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos q0
    rw [inv_div] at h
    have split : 1 - (1 - η / 4) / (1 + η / 2) = 3 * η / 4 / (1 + η / 2) := by field_simp; ring
    rw [split, div_le_iff₀ a0] at h
    exact h
  · have h := Real.log_le_sub_one_of_pos q0
    have h2 : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ b0]; nlinarith
    unfold wd
    linarith

private theorem degree_le {η l : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) (hl : 0 ≤ l) :
    lineDegree η l ≤ (1 + η) * (lo η l ^ 2 * wd η) := by
  have b0 : 0 < 1 - η / 4 := by linarith
  have hw := (width_bounds h0 h1).1
  refine le_of_mul_le_mul_right ?_ b0
  have L0 : 0 ≤ lo η l := by unfold lo; positivity
  have h2 := mul_le_mul_of_nonneg_left hw (sq_nonneg (lo η l))
  have h3 : 0 ≤ lo η l ^ 2 * wd η * (η / 4 - η ^ 2 / 4) := by
    have w0 : 0 ≤ wd η := by nlinarith
    have : 0 ≤ η / 4 - η ^ 2 / 4 := by nlinarith
    positivity
  calc lineDegree η l * (1 - η / 4) = lo η l ^ 2 * (3 * η / 4) := by unfold lineDegree lo hi; ring
    _ ≤ lo η l ^ 2 * (wd η * (1 + η / 2)) := h2
    _ ≤ (1 + η) * (lo η l ^ 2 * wd η) * (1 - η / 4) := by nlinarith

theorem slopeBound : SlopeBound := by
  intro p n j t η l ε room hj ε0 ε1
  have t0 : 0 < t := lt_of_lt_of_le (by norm_num) room.big
  obtain ⟨s, hs⟩ : ∃ s, s = √t := ⟨_, rfl⟩
  have s2 : s ^ 2 = t := by rw [hs]; exact Real.sq_sqrt t0.le
  have s1000 : 1000 ≤ s := by rw [hs, Real.le_sqrt (by norm_num) t0.le]; linarith [room.big]
  have s0 : 0 < s := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have us : u * s = 1 := by rw [hu]; exact inv_mul_cancel₀ s0.ne'
  have u1000 : u ≤ 1 / 1000 := by nlinarith [mul_le_mul_of_nonneg_left s1000 u0.le]
  have hη : η = u ^ 4 := by rw [room.width, ← s2, hu]; ring
  have η0 := room.par.η0
  have η1 := room.par.η4
  have hl : 0 ≤ l := by linarith [room.par.l2]
  have L0 : 0 ≤ lo η l := by unfold lo; nlinarith
  have L2 : l / 2 ≤ lo η l := by unfold lo; nlinarith
  have ts : t ^ 20 * u ^ 40 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
  have hL : 1 ≤ 2 * lo η l * u ^ 40 := by
    have := mul_le_mul_of_nonneg_right room.pow (by positivity : (0 : ℝ) ≤ u ^ 40)
    nlinarith [mul_le_mul_of_nonneg_right L2 (by positivity : (0 : ℝ) ≤ u ^ 40)]
  obtain ⟨hw1, hw2⟩ := width_bounds η0 η1
  have hw : u ^ 4 / 2 ≤ wd η := by rw [← hη]; nlinarith
  have hD := degree_le η0 η1 hl
  have e4 : 1 + η = 1 + u ^ 4 := by rw [hη]
  rw [e4] at hD
  have hD0 : 0 ≤ lineDegree η l := by
    have e : lineDegree η l = lo η l * (l * (3 * η / 4)) := by unfold lineDegree lo hi; ring
    rw [e]
    positivity
  have w0 : 0 ≤ wd η := le_trans (by positivity) hw
  have jn : (j : ℝ) + 1 ≤ t := by
    have : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    push_cast at this
    linarith [room.order]
  have root1 : u ^ 2 / 2 ≤ √((2 * j + 1) * wd η) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : wd η ≤ (2 * j + 1) * wd η := le_mul_of_one_le_left w0 (by linarith)
    nlinarith
  have root2 : √((2 * j + 1) * wd η) ≤ 2 * u := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : (2 * j + 1) * wd η ≤ (2 * t) * η :=
      mul_le_mul (by linarith) hw2 (by linarith) (by positivity)
    have h3 : 2 * t * η = 2 * u ^ 2 := by
      have e : s ^ 2 * u ^ 4 = u ^ 2 * (u * s) ^ 2 := by ring
      rw [hη, ← s2, mul_assoc, e, us]
      ring
    nlinarith
  have hν1 : lo η l * u ^ 2 / 2 ≤ lineNorm η l j := by
    unfold lineNorm; nlinarith [mul_le_mul_of_nonneg_left root1 L0]
  have hν2 : lineNorm η l j ≤ 2 * lo η l * u := by
    unfold lineNorm; nlinarith [mul_le_mul_of_nonneg_left root2 L0]
  have hε : ε ≤ 2 * u ^ 10 := by rw [← s2] at ε1; rw [hu]; convert ε1 using 1; ring
  have he : lo η l * ε + 6 ≤ 2 * lo η l * u ^ 10 + 6 := by nlinarith [mul_le_mul_of_nonneg_left hε L0]
  have hK : (halves t : ℝ) * u ^ 14 ≤ 2 := by
    have h1 : (halves t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : t ^ 7 * u ^ 14 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
    have h3 : u ^ 14 ≤ 1 := pow_le_one₀ u0.le (u1000.trans (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_right h1.le (by positivity : (0 : ℝ) ≤ u ^ 14)]
  have key := factor_bound u0 u1000 hL hw hD0 hD hν1 hν2 (by positivity) he (by positivity) hK
  refine ⟨key.1, key.2.1, ?_⟩
  have h3 : 3 / √t = 3 * u := by rw [← hs, hu]; ring
  have ν1 : 0 < lineNorm η l j - 1 := by linarith [key.1]
  have N0 : 0 ≤ lineDegree η l / (lineNorm η l j - 1) + 4 * (lo η l * ε + 6) +
      (halves t : ℝ) * (lo η l * ε + 6) ^ 2 / lineNorm η l j + 9 * ((halves t : ℝ) + 2) := by
    have h1 := div_nonneg hD0 ν1.le
    have h2 : 0 ≤ (halves t : ℝ) * (lo η l * ε + 6) ^ 2 / lineNorm η l j :=
      div_nonneg (by positivity) (by linarith [key.1])
    have h4 : 0 ≤ lo η l * ε := by positivity
    have h5 : 0 ≤ (halves t : ℝ) := by positivity
    linarith
  unfold normLoss
  rw [h3, mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) N0) key.2.2

end AbcNumberFields.E.LiftsS
