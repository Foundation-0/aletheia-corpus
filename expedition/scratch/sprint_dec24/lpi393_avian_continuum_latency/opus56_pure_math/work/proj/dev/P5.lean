import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Order
namespace AvianSync

/-! Phase locking.  `psi' = d - K sin psi`. -/
theorem lock_exists_iff {K d : ℝ} (hK : 0 < K) : (∃ ψ, d - K * Real.sin ψ = 0) ↔ |d| ≤ K := by
  constructor
  · rintro ⟨ψ, h⟩
    have : d = K * Real.sin ψ := by linarith
    rw [this, abs_mul, abs_of_pos hK]
    exact mul_le_of_le_one_right hK.le (Real.abs_sin_le_one ψ)
  · intro h
    refine ⟨Real.arcsin (d / K), ?_⟩
    rw [abs_le] at h
    rw [Real.sin_arcsin (by rw [le_div_iff₀ hK]; linarith) (by rw [div_le_iff₀ hK]; linarith)]
    field_simp; ring

/-- Strict detuning margin: the locked phase has a strictly negative linearisation. -/
theorem lock_stable {K d : ℝ} (hK : 0 < K) (h : |d| < K) :
    ∃ ψ, d - K * Real.sin ψ = 0 ∧
      HasDerivAt (fun ψ => d - K * Real.sin ψ) (-√(K ^ 2 - d ^ 2)) ψ ∧
      -√(K ^ 2 - d ^ 2) < 0 := by
  have h' := abs_lt.1 h
  have hs : Real.sin (Real.arcsin (d / K)) = d / K :=
    Real.sin_arcsin (by rw [le_div_iff₀ hK]; linarith) (by rw [div_le_iff₀ hK]; linarith)
  refine ⟨Real.arcsin (d / K), ?_, ?_, ?_⟩
  · rw [hs]; field_simp; ring
  · refine (((Real.hasDerivAt_sin _).const_mul K).const_sub d).congr_deriv ?_
    rw [Real.cos_arcsin]
    have : √(K ^ 2 - d ^ 2) = K * √(1 - (d / K) ^ 2) := by
      rw [show K ^ 2 - d ^ 2 = K ^ 2 * (1 - (d / K) ^ 2) by field_simp,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hK.le]
    rw [this]
  · have : 0 < K ^ 2 - d ^ 2 := by
      have := sq_lt_sq.2 (show |d| < |K| by rwa [abs_of_pos hK]); linarith
    simpa using Real.sqrt_pos.2 this

/-- Beyond the threshold the phase slips without bound at rate at least `d - K`. -/
theorem phase_slip {K d : ℝ} (hK : 0 < K) {ψ : ℝ → ℝ}
    (h : ∀ t, HasDerivAt ψ (d - K * Real.sin (ψ t)) t) {t : ℝ} (ht : 0 ≤ t) :
    ψ 0 + (d - K) * t ≤ ψ t := by
  have hm : Monotone fun t => ψ t - (d - K) * t := by
    have hd : ∀ t, HasDerivAt (fun t => ψ t - (d - K) * t)
        (d - K * Real.sin (ψ t) - (d - K)) t := fun t => by
      simpa using (h t).fun_sub ((hasDerivAt_id t).const_mul (d - K))
    refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => ?_
    rw [(hd t).deriv]
    nlinarith [Real.sin_le_one (ψ t)]
  have := hm ht
  simp only [mul_zero, sub_zero] at this
  linarith

/-- Zero detuning: exact solution, exponential in `tan (psi/2)`. -/
theorem lock_exact_solution (K c t : ℝ) :
    HasDerivAt (fun t => 2 * Real.arctan (c * Real.exp (-K * t)))
      (0 - K * Real.sin (2 * Real.arctan (c * Real.exp (-K * t)))) t := by
  have h1 : HasDerivAt (fun t => c * Real.exp (-K * t)) (c * (Real.exp (-K * t) * -K)) t := by
    have := ((hasDerivAt_id t).const_mul (-K)).exp.const_mul c
    simpa using this
  refine (h1.arctan.const_mul 2).congr_deriv ?_
  set u := c * Real.exp (-K * t) with hu
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hp : 0 < 1 + u ^ 2 := by positivity
  have hs : √(1 + u ^ 2) * √(1 + u ^ 2) = 1 + u ^ 2 := Real.mul_self_sqrt hp.le
  have e : u / √(1 + u ^ 2) * (1 / √(1 + u ^ 2)) = u / (1 + u ^ 2) := by
    rw [div_mul_div_comm, mul_one, hs]
  rw [mul_assoc 2, e]
  rw [show c * (Real.exp (-K * t) * -K) = -K * u by rw [hu]; ring]
  field_simp; ring

/-- Unidirectional chain: a travelling-wave lock exists iff every stage is within `K` of
the leader frequency, whatever the length of the chain. -/
theorem chain_lock_iff {M : ℕ} {K : ℝ} (hK : 0 < K) (ω lag : ℕ → ℝ) :
    (∃ φ0 : ℕ → ℝ, ∀ i < M,
        ω (i + 1) + K * Real.sin (φ0 i - φ0 (i + 1) - lag (i + 1)) = ω 0)
      ↔ ∀ i < M, |ω 0 - ω (i + 1)| ≤ K := by
  constructor
  · rintro ⟨φ, h⟩ i hi
    exact (lock_exists_iff hK).1 ⟨_, by linarith [h i hi]⟩
  · intro h
    have hex : ∀ i, ∃ ψ, i < M → ω 0 - ω (i + 1) - K * Real.sin ψ = 0 := fun i => by
      by_cases hi : i < M
      · obtain ⟨ψ, hψ⟩ := (lock_exists_iff hK).2 (h i hi); exact ⟨ψ, fun _ => hψ⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose ψ hψ using hex
    refine ⟨fun n => -∑ j ∈ Finset.range n, (ψ j + lag (j + 1)), fun i hi => ?_⟩
    have : -∑ j ∈ Finset.range i, (ψ j + lag (j + 1))
        - -∑ j ∈ Finset.range (i + 1), (ψ j + lag (j + 1)) - lag (i + 1) = ψ i := by
      rw [Finset.sum_range_succ]; ring
    rw [this]; linarith [hψ i hi]

/-! Wavefront and barrier schedules. `T i k` is the duration of stage `i` on wave `k`. -/
/-- Completion time of stage `i` on wave `k` when each start waits only for its own
upstream stage and its own previous wave. -/
def wave (T : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, 0 => T 0 0
  | i + 1, 0 => wave T i 0 + T (i + 1) 0
  | 0, k + 1 => wave T 0 k + T 0 (k + 1)
  | i + 1, k + 1 => max (wave T i (k + 1)) (wave T (i + 1) k) + T (i + 1) (k + 1)
termination_by i k => i + k

/-- Any barrier schedule `c` whose cycle `m` covers all jobs with `i + k = m` is no faster. -/
theorem wave_le_barrier {T : ℕ → ℕ → ℚ} {c : ℕ → ℚ} {M : ℕ}
    (h : ∀ i k, i < M → T i k ≤ c (i + k)) :
    ∀ i k, i < M → wave T i k ≤ ∑ m ∈ Finset.range (i + k + 1), c m := by
  intro i k
  induction i, k using wave.induct with
  | case1 => intro hi; simpa [wave] using h 0 0 hi
  | case2 i ih =>
    intro hi
    rw [wave, Finset.sum_range_succ]
    have := ih (by omega); have := h (i + 1) 0 hi
    simp only [add_zero] at *; linarith
  | case3 k ih =>
    intro hi
    rw [wave, Finset.sum_range_succ]
    have := ih hi; have := h 0 (k + 1) hi
    simp only [zero_add] at *; linarith
  | case4 i k ih1 ih2 =>
    intro hi
    rw [wave, Finset.sum_range_succ]
    have h1 := ih1 (by omega); have h2 := ih2 hi; have h3 := h (i + 1) (k + 1) hi
    have e1 : i + (k + 1) + 1 = i + 1 + (k + 1) := by ring
    have e2 : i + 1 + k + 1 = i + 1 + (k + 1) := by ring
    rw [e1] at h1; rw [e2] at h2
    have := max_le h1 h2
    linarith

/-- No schedule beats the busiest stage: wavefront time is at least each stage's work. -/
theorem wave_ge_stage_work {T : ℕ → ℕ → ℚ} (hT : ∀ i k, 0 ≤ T i k) (i k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), T i m ≤ wave T i k := by
  have hw : ∀ i k, 0 ≤ wave T i k := by
    intro i k
    induction i, k using wave.induct with
    | case1 => simpa [wave] using hT 0 0
    | case2 i ih => rw [wave]; linarith [hT (i + 1) 0]
    | case3 k ih => rw [wave]; linarith [hT 0 (k + 1)]
    | case4 i k ih1 ih2 =>
      rw [wave]; linarith [hT (i + 1) (k + 1), le_max_left (wave T i (k + 1)) (wave T (i + 1) k)]
  induction k with
  | zero =>
    cases i with
    | zero => simp [wave]
    | succ i => simp [wave]; exact hw i 0
  | succ k ih =>
    rw [Finset.sum_range_succ]
    cases i with
    | zero => rw [wave]; linarith
    | succ i =>
      rw [wave]; linarith [le_max_right (wave T i (k + 1)) (wave T (i + 1) k)]

/-- Running maximum of the stage durations. -/
def runMax (t : ℕ → ℚ) : ℕ → ℚ
  | 0 => t 0
  | i + 1 => max (runMax t i) (t (i + 1))

/-- Time-independent stage durations: exact completion time. -/
theorem wave_constant (t : ℕ → ℚ) (i k : ℕ) :
    wave (fun i _ => t i) i k = ∑ j ∈ Finset.range (i + 1), t j + k * runMax t i := by
  induction i, k using wave.induct with
  | case1 => simp [wave]
  | case2 i ih => rw [wave, ih, Finset.sum_range_succ _ (i + 1)]; simp
  | case3 k ih => rw [wave, ih]; simp [runMax]; ring
  | case4 i k ih1 ih2 =>
    rw [wave, ih1, ih2, Finset.sum_range_succ _ (i + 1), runMax]
    set S := ∑ j ∈ Finset.range (i + 1), t j
    have hk : (0 : ℚ) ≤ k := by positivity
    push_cast
    rcases le_total (runMax t i) (t (i + 1)) with h | h
    · rw [max_eq_right h, max_eq_right (by nlinarith)]; ring
    · rw [max_eq_left h, max_eq_left (by nlinarith)]; ring

/-- Constant durations: the barrier excess is a one-off, independent of the wave count. -/
theorem constant_gap (t : ℕ → ℚ) (i k : ℕ) :
    ((i + k + 1 : ℕ) : ℚ) * runMax t i - wave (fun i _ => t i) i k
      = ∑ j ∈ Finset.range (i + 1), (runMax t i - t j) := by
  rw [wave_constant, Finset.sum_sub_distrib]
  simp; ring

/-- Rotating delay: stage `i` is slow exactly on waves `k = i mod M`. -/
def spike (M : ℕ) (a b : ℚ) (i k : ℕ) : ℚ := if k % M = i then b else a

/-- Number of slow jobs any dependency path to `(i, k)` can meet. -/
def slowCount (M i k : ℕ) : ℕ := i + (k + M - i) / M

theorem slowCount_wave_step {M i k : ℕ} (hi : i < M) :
    slowCount M i k + (if (k + 1) % M = i then 1 else 0) ≤ slowCount M i (k + 1) := by
  have e : k + 1 + M - i = (k + M - i) + 1 := by omega
  simp only [slowCount]
  rw [e, Nat.succ_div]
  have : (k + 1) % M = i → M ∣ k + M - i + 1 := by
    intro h
    have h1 := Nat.div_add_mod (k + 1) M
    exact ⟨(k + 1) / M + 1, by rw [mul_add, mul_one]; omega⟩
  split_ifs <;> omega

theorem slowCount_stage_step {M i k : ℕ} (hi : i + 1 < M) :
    slowCount M i k + (if k % M = i + 1 then 1 else 0) ≤ slowCount M (i + 1) k := by
  have e : k + M - i = (k + M - (i + 1)) + 1 := by omega
  simp only [slowCount]
  rw [e, Nat.succ_div]
  have : k % M = i + 1 → ¬ M ∣ k + M - (i + 1) + 1 := by
    rintro h ⟨c, hc⟩
    have h1 := Nat.div_add_mod k M
    have h2 : M * c = M * (k / M + 1) + 1 := by rw [mul_add, mul_one]; omega
    have h3 : M ∣ 1 := (Nat.dvd_add_right (Dvd.intro _ rfl)).1 (h2 ▸ Dvd.intro _ rfl)
    have := Nat.le_of_dvd one_pos h3
    omega
  split_ifs <;> omega

theorem wave_spike_bound {M : ℕ} {a b : ℚ} (hab : a ≤ b) :
    ∀ i k, i < M →
      wave (spike M a b) i k ≤ (i + k + 1 : ℕ) * a + (b - a) * slowCount M i k := by
  have hsp : ∀ i k, spike M a b i k = a + (b - a) * (if k % M = i then 1 else 0 : ℕ) := by
    intro i k; simp only [spike]; split_ifs <;> simp
  have step : ∀ (x : ℚ) (p q e n : ℕ), p + e ≤ q → x ≤ n * a + (b - a) * p →
      x + (a + (b - a) * e) ≤ (n + 1 : ℕ) * a + (b - a) * q := by
    intro x p q e n hpq hx
    have h1 : ((p + e : ℕ) : ℚ) ≤ q := by exact_mod_cast hpq
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hab)
    push_cast at h2 ⊢; linarith
  intro i k
  induction i, k using wave.induct with
  | case1 =>
    intro hi
    have : slowCount M 0 0 = 1 := by simp [slowCount, Nat.div_self hi]
    rw [wave, this]; simp [spike]
  | case2 i ih =>
    intro hi
    rw [wave, hsp]
    exact step _ _ _ _ _ (slowCount_stage_step hi) (ih (by omega))
  | case3 k ih =>
    intro hi
    rw [wave, hsp]
    have := step _ _ _ _ _ (slowCount_wave_step hi) (ih hi)
    simpa [add_assoc] using this
  | case4 i k ih1 ih2 =>
    intro hi
    rw [wave, hsp, max_add]
    refine max_le ?_ ?_
    · have := step _ _ _ _ _ (slowCount_stage_step hi) (ih1 (by omega))
      rwa [show i + (k + 1) + 1 + 1 = i + 1 + (k + 1) + 1 by ring] at this
    · have := step _ _ _ _ _ (slowCount_wave_step hi) (ih2 hi)
      rwa [show i + 1 + k + 1 + 1 = i + 1 + (k + 1) + 1 by ring] at this

/-- For odd `M`, from cycle `M` on, every barrier cycle contains a slow job. -/
theorem slow_job_every_cycle {M m : ℕ} (hodd : M % 2 = 1) (hm : M ≤ m) :
    ∃ i < M, i ≤ m ∧ (m - i) % M = i := by
  have hM : 0 < M := by omega
  have h1 := Nat.div_add_mod m M
  have h2 := Nat.mod_lt m hM
  set r := m % M with hr
  set q := m / M with hq
  have hq1 : 1 ≤ q := by rw [hq]; exact (Nat.one_le_div_iff hM).2 hm
  rcases Nat.even_or_odd' r with ⟨s, hs | hs⟩
  · refine ⟨s, by omega, by omega, ?_⟩
    have : m - s = s + M * q := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨u, hu⟩ : ∃ u, M = 2 * u + 1 := ⟨M / 2, by omega⟩
    refine ⟨s + 1 + u, by omega, by omega, ?_⟩
    obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have : m - (s + 1 + u) = (s + 1 + u) + M * q' := by
      rw [hq', mul_add, mul_one] at h1; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Rotating delay on `M` stages (odd) and `M q` waves: the barrier loses at least
`(b - a) ((M - 1) q - M)`, that is `(b - a)(1 - 1/M)` per wave in the long run. -/
theorem rotating_delay_gap {M q : ℕ} (hodd : M % 2 = 1) (hq : 1 ≤ q) {a b : ℚ}
    (hab : a ≤ b) {c : ℕ → ℚ} (hc : ∀ i k, i < M → spike M a b i k ≤ c (i + k)) :
    (b - a) * ((M - 1) * q - M) ≤
      ∑ m ∈ Finset.range (M * q + M - 1), c m - wave (spike M a b) (M - 1) (M * q - 1) := by
  have hM : 0 < M := by omega
  have hMq : M ≤ M * q := Nat.le_mul_of_pos_right M hq
  have hslow : ∀ m, M ≤ m → b ≤ c m := by
    intro m hm
    obtain ⟨i, hi, him, hs⟩ := slow_job_every_cycle hodd hm
    have := hc i (m - i) hi
    rw [show i + (m - i) = m by omega] at this
    simpa [spike, hs] using this
  have hall : ∀ m, a ≤ c m := by
    intro m
    have := hc 0 m hM
    rw [zero_add] at this
    refine le_trans ?_ this
    simp only [spike]; split_ifs <;> linarith
  have hB : M * a + (M * q - 1 : ℕ) * b ≤ ∑ m ∈ Finset.range (M * q + M - 1), c m := by
    rw [show M * q + M - 1 = M + (M * q - 1) by omega, Finset.sum_range_add]
    refine add_le_add ?_ ?_
    · simpa using Finset.card_nsmul_le_sum (Finset.range M) c a fun m _ => hall m
    · simpa using Finset.card_nsmul_le_sum (Finset.range (M * q - 1))
        (fun m => c (M + m)) b fun m _ => hslow _ (by omega)
  have hW := wave_spike_bound hab (M := M) (M - 1) (M * q - 1) (by omega)
  have hs : slowCount M (M - 1) (M * q - 1) = M - 1 + q := by
    simp only [slowCount]
    rw [show M * q - 1 + M - (M - 1) = M * q by omega, Nat.mul_div_cancel_left _ hM]
  rw [hs, show M - 1 + (M * q - 1) + 1 = M * q + M - 1 by omega] at hW
  have c1 : ((M * q - 1 : ℕ) : ℚ) = M * q - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c2 : ((M * q + M - 1 : ℕ) : ℚ) = M * q + M - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c3 : ((M - 1 + q : ℕ) : ℚ) = M - 1 + q := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  rw [c1] at hB
  rw [c2, c3] at hW
  nlinarith

/-- A fixed time table with period `P` must budget the worst case at every stage. -/
theorem static_period_iff {M : ℕ} (T : ℕ → ℕ → ℚ) (S : ℕ → ℚ) (P : ℚ) :
    (∀ i < M, ∀ k : ℕ, S i + k * P + T i k ≤ S i + (k + 1 : ℕ) * P)
      ↔ ∀ i < M, ∀ k, T i k ≤ P := by
  refine forall₂_congr fun i _ => forall_congr' fun k => ?_
  push_cast
  constructor <;> intro h <;> linarith
end AvianSync
