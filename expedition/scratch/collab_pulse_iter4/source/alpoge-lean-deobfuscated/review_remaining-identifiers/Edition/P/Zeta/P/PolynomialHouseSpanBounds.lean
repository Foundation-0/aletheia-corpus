/- Reading edition
Defines polynomial spans with bounded sums of coefficient houses and derives explicit
bounds for multiplication by powers and products of linear factors.
-/

module
public import P.Zeta.P.PresentationMatricesForLocalExpansion

@[expose] public section

noncomputable section
open Polynomial Finset
open scoped BigOperators NumberField

namespace ZetaTheory.GridApproximation.Scatter.PolynomialSpanBounds

variable {L : Type} [Field L] [NumberField L]

def integerHouse2 (x : 𝓞 L) : ℝ := NumberField.house (x : L)

theorem integer_house_nonneg2 (x : 𝓞 L) : 0 ≤ integerHouse2 x := NumberField.house_nonneg _

theorem house_zero6 : integerHouse2 (0 : 𝓞 L) = 0 := by
  simp [integerHouse2, NumberField.house]

theorem house_one5 : integerHouse2 (1 : 𝓞 L) = 1 := by
  simpa [integerHouse2] using NumberField.house_pow (0 : L) 0

theorem integer_house_mul_le2 (x y : 𝓞 L) : integerHouse2 (x * y) ≤ integerHouse2 x * integerHouse2 y := by
  simpa [integerHouse2] using NumberField.house_mul_le (x : L) (y : L)

theorem house_add_le3 (x y : 𝓞 L) : integerHouse2 (x + y) ≤ integerHouse2 x + integerHouse2 y := by
  simpa [integerHouse2] using NumberField.house_add_le (x : L) (y : L)

theorem house_neg5 (x : 𝓞 L) : integerHouse2 (-x) = integerHouse2 x := by
  simp [integerHouse2, NumberField.house]

def spanGenerator (P : (𝓞 L)[X]) (k D m : ℕ) : (𝓞 L)[X] := P ^ ((D - m) / k) * X ^ m

def HasBoundedExpansion (P : (𝓞 L)[X]) (k D : ℕ) (B : ℝ) (G : (𝓞 L)[X]) : Prop :=
  ∃ q : ℕ → 𝓞 L, G = ∑ m ∈ range (D + 1), C (q m) * spanGenerator P k D m ∧ ∑ m ∈ range (D + 1), integerHouse2 (q m) ≤ B

variable {P : (𝓞 L)[X]} {k D : ℕ}

theorem HasBoundedExpansion.mono {B B' : ℝ} {G : (𝓞 L)[X]} (h : HasBoundedExpansion P k D B G) (hB : B ≤ B') : HasBoundedExpansion P k D B' G := by
  obtain ⟨q, hq, hb⟩ := h
  exact ⟨q, hq, hb.trans hB⟩

theorem has_bounded_expansion_zero : HasBoundedExpansion P k D 0 0 :=
  ⟨fun _ => 0, by simp, by simp [house_zero6]⟩

theorem HasBoundedExpansion.add {B₁ B₂ : ℝ} {G₁ G₂ : (𝓞 L)[X]} (h₁ : HasBoundedExpansion P k D B₁ G₁) (h₂ : HasBoundedExpansion P k D B₂ G₂) :
    HasBoundedExpansion P k D (B₁ + B₂) (G₁ + G₂) := by
  obtain ⟨q₁, e₁, b₁⟩ := h₁
  obtain ⟨q₂, e₂, b₂⟩ := h₂
  refine ⟨fun m => q₁ m + q₂ m, ?_, ?_⟩
  · rw [e₁, e₂, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by rw [C_add, add_mul]
  · calc ∑ m ∈ range (D + 1), integerHouse2 (q₁ m + q₂ m) ≤ ∑ m ∈ range (D + 1), (integerHouse2 (q₁ m) + integerHouse2 (q₂ m)) :=
          sum_le_sum fun m _ => house_add_le3 _ _
      _ = ∑ m ∈ range (D + 1), integerHouse2 (q₁ m) + ∑ m ∈ range (D + 1), integerHouse2 (q₂ m) := sum_add_distrib
      _ ≤ B₁ + B₂ := add_le_add b₁ b₂

theorem HasBoundedExpansion.smul {B : ℝ} {G : (𝓞 L)[X]} (c : 𝓞 L) (h : HasBoundedExpansion P k D B G) :
    HasBoundedExpansion P k D (integerHouse2 c * B) (C c * G) := by
  obtain ⟨q, e, b⟩ := h
  refine ⟨fun m => c * q m, ?_, ?_⟩
  · rw [e, mul_sum]
    exact sum_congr rfl fun m _ => by rw [C_mul, mul_assoc]
  · calc ∑ m ∈ range (D + 1), integerHouse2 (c * q m) ≤ ∑ m ∈ range (D + 1), integerHouse2 c * integerHouse2 (q m) :=
          sum_le_sum fun m _ => integer_house_mul_le2 _ _
      _ = integerHouse2 c * ∑ m ∈ range (D + 1), integerHouse2 (q m) := (mul_sum _ _ _).symm
      _ ≤ integerHouse2 c * B := mul_le_mul_of_nonneg_left b (integer_house_nonneg2 c)

theorem weighted_span_bound_generator3 {m : ℕ} (hm : m ≤ D) : HasBoundedExpansion P k D 1 (spanGenerator P k D m) := by
  refine ⟨fun m' => if m' = m then 1 else 0, ?_, ?_⟩
  · rw [sum_eq_single m]
    · simp
    · intro m' _ hm'
      simp [hm']
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  · rw [sum_eq_single m]
    · simp [house_one5]
    · intro m' _ hm'
      simp [hm', house_zero6]
    · intro h
      exact absurd (mem_range.2 (by omega)) h

theorem HasBoundedExpansion.sum2 {ι : Type*} (s : Finset ι) {B : ι → ℝ} {G : ι → (𝓞 L)[X]}
    (h : ∀ i ∈ s, HasBoundedExpansion P k D (B i) (G i)) : HasBoundedExpansion P k D (∑ i ∈ s, B i) (∑ i ∈ s, G i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using (has_bounded_expansion_zero : HasBoundedExpansion P k D 0 0)
  · intro a s ha ih h
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem div_succ_jump_and_sub_stable {k t : ℕ} (hk : 0 < k) (h : (t + 1) / k ≠ t / k) :
    (t + 1) / k = t / k + 1 ∧ ∀ l < k, (t - l) / k = t / k := by
  have hd : k ∣ t + 1 := by
    by_contra hd
    exact h (by rw [Nat.succ_div]; simp [hd])
  obtain ⟨c, hc⟩ := hd
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
  rw [Nat.mul_succ] at hc
  have e : t = k * c' + (k - 1) := by omega
  have hq : t / k = c' := by
    rw [e, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), add_zero]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [hc, hq, show k * c' + k = k * (c' + 1) by ring, Nat.mul_div_cancel_left _ hk]
  · rw [show t - l = k * c' + (k - 1 - l) by omega, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), hq,
      add_zero]

theorem span_bound_generator_mul_linear (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {m : ℕ} (hm : m ≤ D) (a b : 𝓞 L) :
    HasBoundedExpansion P k (D + 1) (integerHouse2 π₀ * integerHouse2 a + integerHouse2 b * (integerHouse2 π₀ + 1 + ∑ l ∈ range k, integerHouse2 (lam l)))
      (C π₀ * spanGenerator P k D m * (C a * X + C b)) := by
  have e1 : spanGenerator P k (D + 1) (m + 1) = P ^ ((D - m) / k) * X ^ (m + 1) := by
    simp only [spanGenerator, show D + 1 - (m + 1) = D - m by omega]
  have split : C π₀ * spanGenerator P k D m * (C a * X + C b) =
      C (π₀ * a) * spanGenerator P k (D + 1) (m + 1) + C b * (C π₀ * spanGenerator P k D m) := by
    rw [e1]
    simp only [spanGenerator, C_mul, pow_succ]
    ring
  rw [split]
  have h1 : HasBoundedExpansion P k (D + 1) (integerHouse2 (π₀ * a) * 1) (C (π₀ * a) * spanGenerator P k (D + 1) (m + 1)) :=
    (weighted_span_bound_generator3 (by omega)).smul _
  have hS : 0 ≤ ∑ l ∈ range k, integerHouse2 (lam l) := sum_nonneg fun l _ => integer_house_nonneg2 (lam l)
  have hSuccSubEq : D + 1 - m = D - m + 1 := by omega
  by_cases hj : (D - m + 1) / k = (D - m) / k
  · have e2 : C b * (C π₀ * spanGenerator P k D m) = C (b * π₀) * spanGenerator P k (D + 1) m := by
      simp only [spanGenerator, hSuccSubEq, hj, C_mul]
      ring
    rw [e2]
    refine (h1.add ((weighted_span_bound_generator3 (by omega)).smul (b * π₀))).mono ?_
    have := integer_house_mul_le2 π₀ a
    have := integer_house_mul_le2 b π₀
    have := integer_house_nonneg2 b
    have := integer_house_nonneg2 π₀
    nlinarith
  · obtain ⟨hQuotientStep, hRemainderBound⟩ := div_succ_jump_and_sub_stable (by omega) hj
    have hKLeSubAddOne : k ≤ D - m + 1 := by
      by_contra hlt
      have h0 : (D - m + 1) / k = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0] at hQuotientStep
      exact absurd hQuotientStep.symm (Nat.succ_ne_zero _)
    have hπ : C π₀ = P - X * ∑ l ∈ range k, C (lam l) * X ^ l := by
      rw [hP]
      ring
    have hsum : ∑ l ∈ range k, C (-lam l) * spanGenerator P k (D + 1) (m + 1 + l) =
        -((X * ∑ l ∈ range k, C (lam l) * X ^ l) * (P ^ ((D - m) / k) * X ^ m)) := by
      rw [mul_sum, sum_mul, ← sum_neg_distrib]
      refine sum_congr rfl fun l hl => ?_
      have hl' : l < k := mem_range.1 hl
      simp only [spanGenerator, show D + 1 - (m + 1 + l) = D - m - l by omega, hRemainderBound l hl', C_neg]
      ring
    have hExpEqPow2 : C π₀ * spanGenerator P k D m =
        spanGenerator P k (D + 1) m + ∑ l ∈ range k, C (-lam l) * spanGenerator P k (D + 1) (m + 1 + l) := by
      rw [hsum]
      simp only [spanGenerator, hSuccSubEq, hQuotientStep]
      rw [hπ]
      ring
    rw [hExpEqPow2]
    have h2 : HasBoundedExpansion P k (D + 1) (1 + ∑ l ∈ range k, integerHouse2 (-lam l) * 1)
        (spanGenerator P k (D + 1) m + ∑ l ∈ range k, C (-lam l) * spanGenerator P k (D + 1) (m + 1 + l)) :=
      (weighted_span_bound_generator3 (by omega)).add (HasBoundedExpansion.sum2 _ fun l hl =>
        (weighted_span_bound_generator3 (by have := mem_range.1 hl; omega)).smul _)
    refine (h1.add (h2.smul b)).mono ?_
    simp only [mul_one, house_neg5]
    have := integer_house_mul_le2 π₀ a
    have := integer_house_nonneg2 b
    have := integer_house_nonneg2 π₀
    nlinarith

theorem HasBoundedExpansion.mul_const_linear (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {G : (𝓞 L)[X]}
    (h : HasBoundedExpansion P k D B G) (a b : 𝓞 L)
    (hK : integerHouse2 π₀ * integerHouse2 a + integerHouse2 b * (integerHouse2 π₀ + 1 + ∑ l ∈ range k, integerHouse2 (lam l)) ≤ K) :
    HasBoundedExpansion P k (D + 1) (B * K) (C π₀ * G * (C a * X + C b)) := by
  obtain ⟨q, e, hb⟩ := h
  have hK0 : 0 ≤ K := le_trans (add_nonneg (mul_nonneg (integer_house_nonneg2 _) (integer_house_nonneg2 _))
    (mul_nonneg (integer_house_nonneg2 _) (add_nonneg (add_nonneg (integer_house_nonneg2 _) zero_le_one)
      (sum_nonneg fun l _ => integer_house_nonneg2 (lam l))))) hK
  have e' : C π₀ * G * (C a * X + C b) =
      ∑ m ∈ range (D + 1), C (q m) * (C π₀ * spanGenerator P k D m * (C a * X + C b)) := by
    rw [e, mul_sum, sum_mul]
    exact sum_congr rfl fun m _ => by ring
  rw [e']
  refine (HasBoundedExpansion.sum2 _ fun m hm =>
    ((span_bound_generator_mul_linear hk hP (Nat.lt_succ_iff.mp (mem_range.mp hm)) a b).mono hK).smul (q m)).mono ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hb hK0

def DegreeCompatible (P : (𝓞 L)[X]) (k D : ℕ) (π₀ : 𝓞 L) (B : ℝ) (F : (𝓞 L)[X]) : Prop :=
  HasBoundedExpansion P k D B (C π₀ ^ D * F)

theorem degree_compatible_one (π₀ : 𝓞 L) : DegreeCompatible P k 0 π₀ 1 1 := by
  have := weighted_span_bound_generator3 (P := P) (k := k) (D := 0) (m := 0) le_rfl
  simpa [DegreeCompatible, spanGenerator] using this

theorem DegreeCompatible.mul_linear (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {F : (𝓞 L)[X]}
    (h : DegreeCompatible P k D π₀ B F) (a b : 𝓞 L)
    (hK : integerHouse2 π₀ * integerHouse2 a + integerHouse2 b * (integerHouse2 π₀ + 1 + ∑ l ∈ range k, integerHouse2 (lam l)) ≤ K) :
    DegreeCompatible P k (D + 1) π₀ (B * K) (F * (C a * X + C b)) := by
  have := HasBoundedExpansion.mul_const_linear hk hP h a b hK
  unfold DegreeCompatible
  convert this using 1
  rw [pow_succ]
  ring

theorem DegreeCompatible.mul_linear_pow (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {F : (𝓞 L)[X]}
    (h : DegreeCompatible P k D π₀ B F) (a b : 𝓞 L)
    (hK : integerHouse2 π₀ * integerHouse2 a + integerHouse2 b * (integerHouse2 π₀ + 1 + ∑ l ∈ range k, integerHouse2 (lam l)) ≤ K) (n : ℕ) :
    DegreeCompatible P k (D + n) π₀ (B * K ^ n) (F * (C a * X + C b) ^ n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := ih.mul_linear hk hP a b hK
    rw [← add_assoc, pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact this

theorem DegreeCompatible.mul_prod_linear_pow (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {K : ℝ} {ι : Type*} (s : Finset ι)
    (a b : ι → 𝓞 L)
    (hK : ∀ i ∈ s, integerHouse2 π₀ * integerHouse2 (a i) + integerHouse2 (b i) * (integerHouse2 π₀ + 1 + ∑ l ∈ range k, integerHouse2 (lam l)) ≤ K)
    (n : ℕ) {B : ℝ} {F : (𝓞 L)[X]} (h : DegreeCompatible P k D π₀ B F) :
    DegreeCompatible P k (D + s.card * n) π₀ (B * K ^ (s.card * n)) (F * ∏ i ∈ s, (C (a i) * X + C (b i)) ^ n) := by
  classical
  revert hK
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using h
  · intro i s hi ih hK
    have h' := (ih fun j hj => hK j (mem_insert_of_mem hj)).mul_linear_pow hk hP (a i) (b i)
      (hK i (mem_insert_self i s)) n
    have e1 : D + (s.card + 1) * n = D + s.card * n + n := by ring
    have e2 : B * K ^ ((s.card + 1) * n) = B * K ^ (s.card * n) * K ^ n := by ring
    have hExpEqPow2 : F * ((C (a i) * X + C (b i)) ^ n * ∏ j ∈ s, (C (a j) * X + C (b j)) ^ n) =
        F * (∏ j ∈ s, (C (a j) * X + C (b j)) ^ n) * (C (a i) * X + C (b i)) ^ n := by ring
    rw [Finset.card_insert_of_notMem hi, prod_insert hi, e1, e2, hExpEqPow2]
    exact h'

theorem house_coeff_prod_linear_le {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (ha : ∀ i ∈ s, integerHouse2 (a i) ≤ H) (hb : ∀ i ∈ s, integerHouse2 (b i) ≤ H) (l : ℕ) :
    integerHouse2 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff l) ≤ (2 * H) ^ s.card := by
  classical
  revert ha hb l
  refine Finset.induction_on s ?_ ?_
  · intro _ _ l
    rcases l with _ | l
    · simp [house_one5]
    · simp [coeff_one, house_zero6]
  · intro i s hi ih ha hb l
    have hG := ih (fun j hj => ha j (mem_insert_of_mem hj)) (fun j hj => hb j (mem_insert_of_mem hj))
    rw [prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    have hM : 0 ≤ (2 * H) ^ s.card := pow_nonneg (by linarith) _
    have e : ((C (a i) * X + C (b i)) * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l =
        a i * (X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l +
          b i * (∏ j ∈ s, (C (a j) * X + C (b j))).coeff l := by
      rw [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul]
    have hX : integerHouse2 ((X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l) ≤ (2 * H) ^ s.card := by
      rcases l with _ | l
      · rw [coeff_X_mul_zero, house_zero6]
        exact hM
      · rw [coeff_X_mul]
        exact hG l
    rw [e]
    have hCoeffG := hG l
    generalize (X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l = u at hX ⊢
    generalize (∏ j ∈ s, (C (a j) * X + C (b j))).coeff l = v at hCoeffG ⊢
    calc integerHouse2 (a i * u + b i * v) ≤ integerHouse2 (a i * u) + integerHouse2 (b i * v) := house_add_le3 _ _
      _ ≤ integerHouse2 (a i) * integerHouse2 u + integerHouse2 (b i) * integerHouse2 v := add_le_add (integer_house_mul_le2 _ _) (integer_house_mul_le2 _ _)
      _ ≤ H * (2 * H) ^ s.card + H * (2 * H) ^ s.card :=
          add_le_add (mul_le_mul (ha i (mem_insert_self i s)) hX (integer_house_nonneg2 _) hH)
            (mul_le_mul (hb i (mem_insert_self i s)) hCoeffG (integer_house_nonneg2 _) hH)
      _ = (2 * H) ^ s.card * (2 * H) := by ring

theorem natDegree_prod_linear_le {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) :
    (∏ i ∈ s, (C (a i) * X + C (b i))).natDegree ≤ s.card := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [prod_insert hi, Finset.card_insert_of_notMem hi]
  have h1 := natDegree_linear_le (a := a i) (b := b i)
  exact natDegree_mul_le.trans (by omega)

theorem eq_const_add_X_mul_coeff_sum {p : (𝓞 L)[X]} (hp : p.natDegree ≤ k) :
    p = C (p.coeff 0) + X * ∑ l ∈ range k, C (p.coeff (l + 1)) * X ^ l := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  rw [sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
  congr 1
  exact sum_congr rfl fun l _ => by ring

def linearFactorHouseBound (H : ℝ) (k : ℕ) : ℝ := H * (2 * (2 * H) ^ k + 1 + k * (2 * H) ^ k)

theorem combined_span_mono {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (ha : ∀ i ∈ s, integerHouse2 (a i) ≤ H) (hb : ∀ i ∈ s, integerHouse2 (b i) ≤ H) {a' b' : 𝓞 L} (ha' : integerHouse2 a' ≤ H)
    (hb' : integerHouse2 b' ≤ H) :
    integerHouse2 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) * integerHouse2 a' + integerHouse2 b' *
             (integerHouse2 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) + 1 +
               ∑ l ∈ range s.card, integerHouse2 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1))) ≤
      linearFactorHouseBound H s.card := by
  have hc := house_coeff_prod_linear_le s a b hH ha hb
  have hsum : ∑ l ∈ range s.card, integerHouse2 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1)) ≤
      s.card * (2 * H) ^ s.card := by
    calc _ ≤ ∑ _l ∈ range s.card, (2 * H) ^ s.card := sum_le_sum fun l _ => hc (l + 1)
      _ = s.card * (2 * H) ^ s.card := by simp
  have h0 := hc 0
  have hM : 0 ≤ (2 * H) ^ s.card := pow_nonneg (by linarith) _
  have hnn : 0 ≤ integerHouse2 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) + 1 +
      ∑ l ∈ range s.card, integerHouse2 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1)) :=
    add_nonneg (add_nonneg (integer_house_nonneg2 _) zero_le_one) (sum_nonneg fun l _ => integer_house_nonneg2 _)
  calc _ ≤ (2 * H) ^ s.card * H + H * ((2 * H) ^ s.card + 1 + s.card * (2 * H) ^ s.card) :=
        add_le_add (mul_le_mul h0 ha' (integer_house_nonneg2 _) hM)
          (mul_le_mul hb' (by linarith) hnn hH)
    _ = linearFactorHouseBound H s.card := by unfold linearFactorHouseBound; ring

end ZetaTheory.GridApproximation.Scatter.PolynomialSpanBounds
