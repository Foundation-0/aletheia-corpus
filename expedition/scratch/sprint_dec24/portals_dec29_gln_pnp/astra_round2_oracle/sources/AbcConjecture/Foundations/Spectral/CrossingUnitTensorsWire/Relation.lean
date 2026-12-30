module

public import AbcConjecture.Foundations.Spectral.CrossingUnitTensorsWire.Expansion

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

open SpectralArray

namespace IsEdgeNumberingWire

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j ϱ ρ : ℕ} {ε e b : ℝ} {L : Fin 3 → (Leg → Q) → ℚ}
  {Y₁ Y₂ : Grid m → Type} [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ}

noncomputable def rate (ε : ℝ) (m q ϱ : ℕ) : ℝ := 8 * m * (ϱ - 1) + 10 * ε * m * ϱ + 8 * √2 * ϱ * q

theorem rate_nonneg (hε : 0 ≤ ε) (hϱ : 1 ≤ ϱ) : 0 ≤ rate ε m q ϱ := by
  have : (0 : ℝ) ≤ ϱ - 1 := sub_nonneg.2 (by exact_mod_cast hϱ)
  unfold rate
  positivity

def Below (ε : ℝ) (q : ℕ) (L : Fin 3 → (Leg → Q) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ) (T₂ : (∀ v, Y₂ v) → ℚ) : Prop :=
  ∀ h k : ℕ, 0 < h → ∀ (p : Marked (2 * m * h) k) (F : PFun (Grid m)),
    F.val (at' (gridRoundedTensor q (block L p.1.1)) id) ≤
      marks p / (2 * m * h : ℕ) * F.val (at' T₁ id) + blockGaugeCopiesCost ε q p * F.val (at' T₂ id)

theorem sum_marks_div (hm : 0 < m) (hh : 0 < h) {ω : Fin j → Marked (2 * m * h) (k * ϱ)}
    (hω : ∑ i, marks (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, (marks (ω i) : ℝ) / (2 * m * h : ℕ) = 2 * m * (h * k * j : ℕ) := by
  rw [← sum_div, ← Nat.cast_sum, hω]
  push_cast
  field_simp

theorem sum_blockGaugeCopiesCost (hh : 0 < h) {ω : Fin j → Marked (2 * m * h) (k * ϱ)}
    (hω : ∑ i, marks (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, blockGaugeCopiesCost ε q (ω i) = rate ε m q ϱ * (h * k * j : ℕ) := by
  simp only [blockGaugeCopiesCost, rate, sum_add_distrib, ← sum_div, ← sum_mul, sum_sub_distrib, ← Nat.cast_sum, hω, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem error_le (hL : Split L e b) (herr : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) {M N : ℕ} (hN : N = (ρ + 2) * M) :
    1 / 2 ^ M + 3 ^ N * e ^ (ρ * M) * b ^ (N - ρ * M) ≤ 2 / 2 ^ M := by
  have he : 0 ≤ e := (sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have h2 : N - ρ * M = 2 * M := by rw [hN, add_mul, Nat.add_sub_cancel_left]
  rw [h2, hN, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  have := pow_le_pow_left₀ (by positivity) herr M
  rw [div_pow, one_pow] at this
  have h3 : (2 : ℝ) / 2 ^ M = 1 / 2 ^ M + 1 / 2 ^ M := by ring
  linarith

theorem array_approx (hL : Split L e b) (herr : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) (hB : Below ε q L T₁ T₂)
    (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε) (hm : 0 < m) (hh : 0 < h) (k : ℕ) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ α β : ℕ, (2 * m * (h * k * j : ℕ) + j : ℝ) ≤ α →
      rate ε m q (ρ + 2) * (h * k * j : ℕ) + j ≤ β → ∀ θ : ℝ,
        TApprox θ (2 / 2 ^ (j * k * (2 * m * h) ^ 2))
          (Real.exp ((3 * (2 * m * h : ℕ) ^ 2 * Real.log (k * (ρ + 2 : ℕ) + 1) + 1) * j))
          (Real.exp (r * (j + α + β))) (pw j (gridRoundedTensor q (lines (2 * m * h) (Fin (k * (ρ + 2)) → Q))))
          (kr (pw α T₁) (pw β T₂)) := by
  obtain ⟨r, hr⟩ := blocks_sum_real (fun p : Marked (2 * m * h) (k * (ρ + 2)) => gridRoundedTensor q (block L p.1.1)) T₁ T₂ h₁ h₂
    (fun p => marks p / (2 * m * h : ℕ)) (blockGaugeCopiesCost ε q) (fun _ => by positivity) (blockGaugeCopiesCost_nonneg hε) (hB h _ hh)
  refine ⟨r, hr.mono fun j hj α β hα hβ θ => ?_⟩
  set M := j * k * (2 * m * h) ^ 2 with hM
  obtain ⟨θ₁, Z, hZ⟩ := expand_gridRoundedTensor (m := m) (h := h) (k := k * (ρ + 2)) (q := q) (j := j) hL M (ρ * M) θ
  have hN : j * (k * (ρ + 2)) * (2 * m * h) ^ 2 = (ρ + 2) * M := by rw [hM]; ring
  refine (tApprox_of_sum (J := Real.exp j) _ _ (fun τ hτ => ?_) θ₁ Z hZ).mono (error_le hL herr hN) ?_ le_rfl
  · obtain ⟨ω, hτω, hω⟩ := exists_marked (M := M) hτ (by rw [hN]; exact le_of_eq (by ring))
    simpa only [hτω] using hj ω α β (by rwa [sum_marks_div hm hh hω]) (by rwa [sum_blockGaugeCopiesCost hh hω])
  · rw [add_mul, one_mul, Real.exp_add, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (card_kept_le ..) (Real.exp_pos _).le

theorem two_div_le_exp {x : ℝ} {M : ℕ} (hx : 1 ≤ x) (hM : 8 * x ≤ M) : (2 : ℝ) / 2 ^ M ≤ Real.exp (-x) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow]
  nlinarith [Real.log_two_gt_d9]

theorem blocks_bounds {w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    n ≤ w * (n / w + 1) ∧ w * (n / w + 1) ≤ n + w ∧ 2 * (n / w + 1) ≤ n + 2 := by
  have h1 := Nat.div_add_mod n w
  have h2 := Nat.mod_lt n (by omega : 0 < w)
  have h3 := Nat.mul_le_mul_right (n / w) hw
  rw [mul_add, mul_add]
  omega

theorem source_tLe [Nonempty Q] (hL : Split L e b) (herr : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : Below ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε) (hm : 0 < m)
    {β : ℕ} (hβ : rate ε m q (ρ + 2) + 1 ≤ β) :
    TensorLeModOne ThresholdClass.any (source m (Fin (ρ + 2) → Q) (Fin ((ρ + 2) * q) → Q)) (kr (pw (2 * m + 1) T₁) (pw β T₂)) := by
  refine tLe_of_eventually ((h₁.1.pw _).kr (h₂.1.pw _)) fun η hη C hC => ?_
  obtain ⟨h, hh, hCh⟩ : ∃ h : ℕ, 0 < h ∧ 2 * C ≤ h := ⟨⌈2 * C⌉₊, Nat.ceil_pos.2 (by linarith), Nat.le_ceil _⟩
  obtain ⟨k, hk, hΛ⟩ := exists_lanes (3 * (2 * m * h : ℕ) ^ 2) (ρ + 2) (half_pos hη)
  obtain ⟨r, hr⟩ := array_approx hL herr hB h₁ h₂ hε hm hh k
  have hw : 2 ≤ h * k := hk.trans (Nat.le_mul_of_pos_left k hh)
  have hR : 0 ≤ rate ε m q (ρ + 2) := rate_nonneg hε (by omega)
  have hj : Tendsto (fun n : ℕ => n / (h * k) + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by omega))
  filter_upwards [hj.eventually hr, eventually_mul_le_exp (|r| * (1 + (2 * m + 1) + β)) hη,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * ((2 * m + rate ε m q (ρ + 2)) * (h * k : ℕ) + 1)),
    eventually_ge_atTop (h * k)] with n hn hheight hlarge hkn θ
  obtain ⟨hn₁, hn₂, hn₃⟩ := blocks_bounds hw n
  generalize n / (h * k) + 1 = j at hn hn₁ hn₂ hn₃
  have hn₂' : ((h * k * j : ℕ) : ℝ) ≤ n + (h * k : ℕ) := by exact_mod_cast hn₂
  have hn₃' : (2 * j : ℝ) ≤ n + 2 := by exact_mod_cast hn₃
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hw0 : (0 : ℝ) ≤ (h * k : ℕ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨s, hs⟩ := exists_source_subst (Q := Q) (m := m) (q := q) (ϱ := ρ + 2) hn₁
  have happ := hn (n * (2 * m + 1)) (n * β)
    (by rw [Nat.cast_mul n]; push_cast at *; nlinarith [mul_nonneg hR hw0])
    (by rw [Nat.cast_mul n]; nlinarith [mul_nonneg hm0 hw0, mul_le_mul_of_nonneg_left hn₂' hR]) θ
  have hres : IsIntegerRestriction (kr (pw (n * (2 * m + 1)) T₁) (pw (n * β) T₂)) (pw n (kr (pw (2 * m + 1) T₁) (pw β T₂))) :=
    ((tensorPow_mul T₁ n _).1.kr (tensorPow_mul T₂ n β).1).trans (tensorPow_kronecker _ _ n).2
  refine ((tApprox_subst happ (fun _ => s) hs).right (hres.denomRestriction_of_intRestriction le_rfl)).mono ?_ ?_ ?_
  ·
    have hM : 4 * h * n ≤ j * k * (2 * m * h) ^ 2 :=
      calc 4 * h * n ≤ 4 * h * (h * k * j) * m ^ 2 :=
            (Nat.mul_le_mul_left _ hn₁).trans (Nat.le_mul_of_pos_right _ (by positivity))
        _ = _ := by ring
    have hM' : (4 * h * n : ℝ) ≤ (j * k * (2 * m * h) ^ 2 : ℕ) := by exact_mod_cast hM
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    rw [neg_mul]
    exact two_div_le_exp (one_le_mul_of_one_le_of_one_le hC hn1)
      (by linarith [mul_le_mul_of_nonneg_right hCh hn0])
  ·
    have hkj : k * j ≤ 2 * n := by
      have := Nat.mul_le_mul_right j (Nat.le_mul_of_pos_left k hh)
      omega
    have hkj' : (k * j : ℝ) ≤ 2 * n := by exact_mod_cast hkj
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hΛ j.cast_nonneg).trans ?_)
    linarith [mul_le_mul_of_nonneg_left hkj' hη.le]
  ·
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
    rw [mul_one]
    refine Real.exp_le_exp.2 (((mul_le_mul_of_nonneg_right (le_abs_self r) (by positivity)).trans ?_).trans hheight)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
    push_cast
    linarith

end IsEdgeNumberingWire

end AbcFoundations
