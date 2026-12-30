import PCurvature.TraceFormula.PoleReduction.GaussNormBounds
import Mathlib.RingTheory.Binomial

namespace PCurvatureTheory.Trace.Poles
open Polynomial Finset
open scoped PowerSeries Nat

section
variable {R : Type*} [CommRing R] (x y : R) (n : ℕ)

theorem fall_succ : fall x (n + 1) = fall x n * (x - n) := prod_range_succ _ _

theorem fall_add (m : ℕ) : fall x (m + n) = fall x m * fall (x - m) n := by
  simp [fall, prod_range_add, sub_sub]

theorem fall_succ' : fall x (n + 1) = x * fall (x - 1) n := by
  rw [add_comm, fall_add]; simp [fall]

theorem vandermonde : fall (x + y) n = ∑ l ∈ antidiagonal n, n.choose l.1 * (fall x l.1 * fall y l.2) := by
  have (x : R) (n) : (descPochhammer ℤ n).smeval x = fall x n := by
    rw [← aeval_eq_smeval]
    induction n with
    | zero => simp [fall]
    | succ n ih => simp [descPochhammer_succ_right, ih, fall_succ]
  simpa only [this] using Ring.descPochhammer_smeval_add n (Commute.all x y)

end

variable {K ι : Type*} [NormedField K] [IsUltrametricDist K] {T : Module.End K (ι → K⟦X⟧)} {B E : ℝ}

theorem factorial_div_fall_le (n : ℕ) {x : K} (h : ∀ l ≤ n, x - l ≠ 0 ∧ ‖(x - l)⁻¹‖ ≤ B) : ‖(n ! : K) / fall x (n + 1)‖ ≤ B := by
  induction n generalizing x with
  | zero => simpa [fall] using (h 0 le_rfl).2
  | succ n ih =>
    have h0 : fall x (n + 1 + 1) ≠ 0 := prod_ne_zero_iff.2 fun l hl => (h l (by grind)).1
    have h1 := left_ne_zero_of_mul (fall_succ x _ ▸ h0)
    have h2 := right_ne_zero_of_mul (fall_succ' x _ ▸ h0)
    have e1 : (n ! : K) / fall (x - 1) (n + 1) = n ! * x / fall x (n + 1 + 1) := by
      rw [div_eq_div_iff h2 h0, fall_succ' x]; ring
    have e2 : (n ! : K) / fall x (n + 1) = n ! * (x - (n + 1 : ℕ)) / fall x (n + 1 + 1) := by
      rw [div_eq_div_iff h1 h0, fall_succ x]; ring
    have e : ((n + 1)! : K) / fall x (n + 1 + 1) = n ! / fall (x - 1) (n + 1) + -(n ! / fall x (n + 1)) := by
      rw [e1, e2, Nat.factorial_succ]; push_cast; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih fun l hl => ?_) ?_)
    · simpa only [sub_sub, Nat.cast_add, Nat.cast_one] using h (1 + l) (by omega)
    · rw [norm_neg]; exact ih fun l hl => h l (by omega)

def Inverts (T : Module.End K (ι → K⟦X⟧)) (B : ℝ) (s : Set K) : Prop := ∃ P : K[X], OpLe B (aeval T P) ∧ ∀ z ∈ s, z * P.eval z = 1

theorem inverts_progression (n : ℕ) {x : K} (h : ∀ l ≤ n, x - l ≠ 0 ∧ ‖(x - l)⁻¹‖ ≤ B) (hE : 0 ≤ E)
    (hT : ∀ l ≤ n, OpLe (E * ‖(l ! : K)‖) (aeval T (fall (X : K[X]) l))) : Inverts T (E * B) {z | ∃ l ≤ n, z + x = (l : ℕ)} := by
  have hB := (norm_nonneg _).trans (h n le_rfl).2
  have h0 : fall x (n + 1) ≠ 0 := prod_ne_zero_iff.2 fun l hl => (h l (by grind)).1
  have pascal (l) (hl : l ≤ n) : OpLe (E * ‖(l ! : K)‖) (aeval T (fall (X - 1 : K[X]) l)) := by
    induction l with
    | zero => exact hT 0 hl
    | succ l ih =>
      have e : fall (X - 1 : K[X]) (l + 1) = fall X (l + 1) - ((l + 1 : ℕ) : K) • fall (X - 1) l := by
        rw [fall_succ, fall_succ', Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; push_cast; ring
      rw [e, map_sub, map_smul]
      refine (hT _ hl).sub (((ih (by omega)).smul _).mono (le_of_eq ?_))
      rw [Nat.factorial_succ, Nat.cast_mul, norm_mul]; ring
  refine ⟨-∑ l ∈ antidiagonal n, ((n + 1).choose (l.1 + 1) * (fall x l.2 / fall x (n + 1))) • fall (X - 1 : K[X]) l.1, ?_, ?_⟩
  · rw [map_neg, map_sum]
    refine (OpLe.sum (by positivity) fun l hl => ?_).neg
    rw [mem_antidiagonal] at hl
    rw [map_smul]
    refine ((pascal _ (by omega)).smul _).mono ?_
    have e : fall x (n + 1) = fall x l.2 * fall (x - l.2) (l.1 + 1) := by rw [← fall_add]; congr 1; omega
    have := factorial_div_fall_le (B := B) l.1 (x := x - l.2) fun m hm => by
      simpa only [sub_sub, Nat.cast_add] using h (l.2 + m) (by omega)
    rw [e, div_mul_cancel_left₀ (left_ne_zero_of_mul (e ▸ h0))]
    calc _ = ‖((n + 1).choose (l.1 + 1) : K)‖ * (E * ‖(l.1 ! : K) / fall (x - l.2) (l.1 + 1)‖) := by simp; ring
      _ ≤ 1 * (E * B) := by gcongr; exact IsUltrametricDist.norm_natCast_le_one _ _
      _ = _ := one_mul _
  · rintro z ⟨m, hm, hz⟩
    have v := vandermonde z x (n + 1)
    rw [hz, show fall (m : K) (n + 1) = 0 from prod_eq_zero (i := m) (by grind) (sub_self _), Nat.sum_antidiagonal_succ] at v
    have e (l) : (fall (X - 1 : K[X]) l).eval z = fall (z - 1) l := by simp [fall, eval_prod]
    simp only [Nat.choose_zero_right, show fall z 0 = 1 from rfl, Nat.cast_one, one_mul] at v
    apply mul_right_cancel₀ h0
    conv_rhs => rw [one_mul, eq_neg_of_add_eq_zero_left v.symm]
    simp only [eval_neg, eval_finsetSum, eval_smul, e, mul_neg, neg_mul, mul_sum, sum_mul, fall_succ' z, smul_eq_mul]
    congr 1
    exact sum_congr rfl fun l _ => by field_simp

variable [CharZero K]

theorem exists_pow_norm : ∃ a : ℕ, ∀ m : ℕ, ‖(m : K)⁻¹‖ ≤ (m : ℝ) ^ a := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, ∀ p : ℕ, p.Prime → ‖(p : K)⁻¹‖ ≤ (p : ℝ) ^ a := by
    by_cases! h : ∀ p : ℕ, p.Prime → 1 ≤ ‖(p : K)‖
    · exact ⟨0, fun p hp => by simpa using inv_le_one_of_one_le₀ (h p hp)⟩
    obtain ⟨p, hp, h⟩ := h
    obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt ‖(p : K)⁻¹‖ (Nat.one_lt_cast.2 hp.one_lt)
    refine ⟨a, fun l hl => ?_⟩
    obtain rfl | ne := eq_or_ne p l
    · exact ha.le
    rw [norm_inv]
    refine (inv_le_one_of_one_le₀ (not_lt.1 fun h' => ?_)).trans (one_le_pow₀ (Nat.one_le_cast.2 hl.pos))
    obtain ⟨u, v, e⟩ := ((Nat.coprime_primes hp hl).2 ne).isCoprime
    have e' : (u * p + v * l : K) = 1 := by exact_mod_cast e
    have small (u : ℤ) {x : K} (hx : ‖x‖ < 1) : ‖u * x‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans_lt hx
    simpa [e'] using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (small u h) (small v h'))
  refine ⟨a, fun m => ?_⟩
  induction m using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p m hp ih =>
    simp only [Nat.cast_mul, mul_inv, norm_mul, mul_pow]
    gcongr; exact ha p hp

theorem exists_norm_inv_le (e : ℚ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ (n : ℕ) (k : ℤ), |k| ≤ n → ‖((k + e : ℚ) : K)⁻¹‖ ≤ C * Real.exp (ε * n) := by
  obtain ⟨a, ha⟩ := exists_pow_norm (K := K)
  refine ⟨((e.den + e.num.natAbs : ℕ) / ε) ^ a * a ! * Real.exp ε, fun n k hk => ?_⟩
  have h1 : ((k + e : ℚ) : K)⁻¹ = e.den * ((k * e.den + e.num : ℤ) : K)⁻¹ := by
    rw [← div_eq_mul_inv, ← inv_div]; push_cast; rw [Rat.cast_def e]; field_simp
  have h2 (m : ℤ) : ‖(m : K)⁻¹‖ ≤ (m.natAbs : ℝ) ^ a := by
    obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg <;> simpa using ha m
  have h3 : (k * e.den + e.num).natAbs ≤ (e.den + e.num.natAbs) * (n + 1) := by
    have : k.natAbs ≤ n := by grind
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]; nlinarith [Nat.zero_le (e.num.natAbs * n), e.den_pos]
  rw [h1, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans ((h2 _).trans ?_)
  generalize e.den + e.num.natAbs = M at h3
  calc _ ≤ ((M * (n + 1) : ℕ) : ℝ) ^ a := by gcongr
    _ = (M / ε) ^ a * a ! * ((ε * (n + 1)) ^ a / a !) := by push_cast; rw [mul_pow, mul_pow, div_pow]; field_simp
    _ ≤ (M / ε) ^ a * a ! * Real.exp (ε * (n + 1)) := by gcongr; exact Real.pow_div_factorial_le_exp _ (by positivity) _
    _ = _ := by rw [mul_add, Real.exp_add, mul_one]; ring

def SubexponentiallyInvertible (T : Module.End K (ι → K⟦X⟧)) (s : ℕ → Set K) : Prop := ∀ ε > 0, ∃ C ≥ 1, ∀ n : ℕ, Inverts T (C * Real.exp (ε * n)) (s n)

def Mild (T : Module.End K (ι → K⟦X⟧)) : Prop :=
  ∀ ε > 0, ∃ C ≥ 0, ∀ n : ℕ, OpLe (C * Real.exp (ε * n) * ‖(n ! : K)‖) (aeval T (fall (X : K[X]) n))

variable {s t : ℕ → Set K}

theorem SubexponentiallyInvertible.mono (h : SubexponentiallyInvertible T s) (sub : ∀ n, t n ⊆ s n) : SubexponentiallyInvertible T t := fun ε hε =>
  (h ε hε).imp fun _ h => ⟨h.1, fun n => (h.2 n).imp fun _ h => ⟨h.1, fun z hz => h.2 z (sub n hz)⟩⟩

theorem Mild.union (h : Mild T) (hs : SubexponentiallyInvertible T s) (ht : SubexponentiallyInvertible T t) : SubexponentiallyInvertible T fun n => s n ∪ t n := fun ε hε => by
  obtain ⟨M, h1, hM⟩ : ∃ M ≥ 1, OpLe M T := by
    obtain ⟨C, -, hC⟩ := h 1 one_pos
    exact ⟨_, le_max_right _ 1, by simpa [fall] using (hC 1).mono (le_max_left _ 1)⟩
  obtain ⟨C, h2, hC⟩ := hs _ (half_pos hε)
  obtain ⟨D, h3, hD⟩ := ht _ (half_pos hε)
  refine ⟨M * C * D, by bound, fun n => ?_⟩
  obtain ⟨P, hP, eP⟩ := hC n
  obtain ⟨R, hR, eR⟩ := hD n
  have h4 : 1 ≤ Real.exp (ε / 2 * n) := Real.one_le_exp (by positivity)
  rw [show M * C * D * Real.exp (ε * n) = M * (C * Real.exp (ε / 2 * n) * (D * Real.exp (ε / 2 * n))) by
    rw [show ε * n = ε / 2 * n + ε / 2 * n by ring, Real.exp_add]; ring]
  replace h2 := one_le_mul_of_one_le_of_one_le h2 h4
  replace h3 := one_le_mul_of_one_le_of_one_le h3 h4
  generalize C * Real.exp _ = a at *
  generalize D * Real.exp _ = b at *
  have : a * b ≤ M * (a * b) := le_mul_of_one_le_left (by positivity) h1
  refine ⟨P + R - X * (P * R), ?_, fun z hz => ?_⟩
  · simp only [map_sub, map_add, map_mul, aeval_X]
    exact ((hP.mono (by nlinarith)).add (hR.mono (by nlinarith))).sub (hM.mul (hP.mul hR))
  · simp only [eval_sub, eval_add, eval_mul, eval_X]
    rcases hz with hz | hz
    · linear_combination (1 - z * R.eval z) * eP z hz
    · linear_combination (1 - z * P.eval z) * eR z hz

theorem Mild.iUnion (h : Mild T) {J : Type*} (u : Finset J) {s : J → ℕ → Set K} (hs : ∀ j, SubexponentiallyInvertible T (s j)) :
    SubexponentiallyInvertible T fun n => ⋃ j ∈ u, s j n := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    exact fun ε _ => ⟨1, le_rfl, fun n => ⟨0, fun f b hf i k => by have := (hf i).nonneg; simp; positivity, by simp⟩⟩
  | insert j u _ ih => simpa using h.union (hs j) ih

theorem Mild.progression (h : Mild T) (e : ℚ) (a : ℕ → ℕ) (ha : ∀ n, a n ≤ n) (h0 : ∀ n, ∀ l ≤ n, a n - l + e ≠ 0) :
    SubexponentiallyInvertible T fun n => {z | ∃ l ≤ n, z + (a n + e : K) = (l : ℕ)} := fun ε hε => by
  obtain ⟨C, h1, hC⟩ := h _ (half_pos hε)
  obtain ⟨D, hD⟩ := exists_norm_inv_le (K := K) e (half_pos hε)
  refine ⟨max (C * D) 1, le_max_right _ _, fun n => ?_⟩
  obtain ⟨P, hP, eP⟩ := inverts_progression (T := T) (B := D * Real.exp (ε / 2 * n)) (E := C * Real.exp (ε / 2 * n)) n (x := (a n + e : K))
    (fun l hl => by
      rw [show (a n + e - l : K) = ((a n - l : ℤ) + e : ℚ) by push_cast; ring]
      exact ⟨Rat.cast_ne_zero.2 (by simpa using h0 n l hl), hD n _ (by have := ha n; grind)⟩)
    (by positivity) fun l hl => (hC l).mono (by gcongr)
  refine ⟨P, hP.mono ?_, eP⟩
  rw [mul_mul_mul_comm, ← Real.exp_add, ← add_mul, add_halves]
  gcongr; exact le_max_left _ _

theorem Mild.subexponentiallyInvertible_euler (h : Mild T) {J : Type*} [Fintype J] {σ : K} (hσ : σ = 1 ∨ σ = -1) (e : J → ℚ) {c : ℕ} (hc : ∀ j, e j < c) :
    SubexponentiallyInvertible T fun n => {z | ∃ (j : J) (k : ℤ), -c - n ≤ k ∧ k ≤ -c ∧ z = σ * (k + e j)} := by
  rcases hσ with rfl | rfl
  · refine (h.iUnion univ fun j => h.progression (c - e j) id (fun _ => le_rfl) fun n l hl => ?_).mono ?_
    · have : (l : ℚ) ≤ (id n : ℕ) := Nat.cast_le.2 hl
      exact ne_of_gt (by linarith [hc j])
    rintro n _ ⟨j, k, h1, h2, rfl⟩
    obtain ⟨l, rfl⟩ := Int.le.dest h1
    exact Set.mem_iUnion₂.2 ⟨j, mem_univ _, l, by omega, by simp; ring⟩
  · refine (h.iUnion univ fun j => h.progression (e j - c) (fun _ => 0) Nat.zero_le fun n l hl => ?_).mono ?_
    · exact ne_of_lt (by push_cast; linarith [hc j, l.cast_nonneg (α := ℚ)])
    rintro n _ ⟨j, k, h1, h2, rfl⟩
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, k = -c - l := ⟨(-c - k).toNat, by omega⟩
    exact Set.mem_iUnion₂.2 ⟨j, mem_univ _, l, by omega, by simp; ring⟩

end PCurvatureTheory.Trace.Poles
