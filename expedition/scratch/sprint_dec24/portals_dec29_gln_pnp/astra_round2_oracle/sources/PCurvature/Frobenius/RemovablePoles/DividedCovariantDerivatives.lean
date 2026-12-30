import PCurvature.Basic.FundamentalMatrix
import PCurvature.Frobenius.Divisibility

namespace PCurvatureTheory.Frob
open Polynomial Matrix Filter Finset
variable {O A ι : Type} [CommRing O] [CommRing A] [Fintype ι] {p E D : ℕ}

variable (O A) in
structure Diff where
  φ : O[X] →+* A
  d : A →+ A
  d_mul (a b) : d (a * b) = a * d b + b * d a
  d_φ (a) : d (φ a) = φ (derivative a)
  dvd (j a) : (j.factorial : A) ∣ d^[j] a

def nabla (d : A →+ A) (M B : Matrix ι ι A) : Matrix ι ι A →+ Matrix ι ι A := d.mapMatrix - .mulLeft M + .mulRight B

theorem nabla_apply (d : A →+ A) (M B g : Matrix ι ι A) : nabla d M B g = g.map d - M * g + g * B := rfl

omit [Fintype ι] in
theorem exists_nsmul_matrix {n : ℕ} {g : Matrix ι ι A} (h : ∀ i k, (n : A) ∣ g i k) : ∃ f, g = n • f := by
  choose f e using h
  exact ⟨.of f, Matrix.ext fun i k => by rw [e, Matrix.smul_apply]; simp⟩

theorem Adic.factorial_dvd_mul (h : Adic O p) (hE : 0 < E) (hp : E < p) (n : ℕ) : (n.factorial : O) ∣ p ^ (n / (E * p)) * p ^ (n / p) := by
  have := Fact.mk h.prime
  rw [← pow_add]
  refine (h.associated n.factorial_ne_zero).symm.dvd.trans (pow_dvd_pow _ ?_)
  rw [← padicValNat_mul_div_factorial, padicValNat_factorial_mul, add_le_add_iff_right, mul_comm, ← Nat.div_div_eq_div_mul,
    Nat.le_div_iff_mul_le hE, mul_comm]
  refine (Nat.mul_le_mul_right _ (show E ≤ p - 1 by omega)).trans ?_
  rw [sub_one_mul_padicValNat_factorial]; exact Nat.sub_le _ _

theorem Adic.natCast_dvd_pow (h : Adic O p) {K n : ℕ} (hK : 0 < K) (hn : 0 < n) : (n : O) ∣ p ^ (K + n / K) := by
  refine (h.associated hn.ne').symm.dvd.trans (pow_dvd_pow _ ?_)
  obtain l | l := le_total (padicValNat p n) K
  · exact le_add_right l
  obtain ⟨v, e⟩ := Nat.exists_eq_add_of_le l
  rw [e, add_le_add_iff_left, Nat.le_div_iff_mul_le hK]
  refine le_trans ?_ (Nat.le_of_dvd hn (pow_padicValNat_dvd (p := p)))
  rw [e, pow_add, mul_comm]
  exact Nat.mul_le_mul (Nat.lt_pow_self h.prime.one_lt).le (Nat.lt_pow_self h.prime.one_lt).le

theorem iterate_leibniz {α β γ : Type} [AddCommMonoid γ] (μ : α → β → γ) (L : α → α) (R : β → β) (N : γ →+ γ)
    (h : ∀ a b, N (μ a b) = μ a (R b) + μ (L a) b) (a : α) (b : β) (n : ℕ) :
    N^[n] (μ a b) = ∑ i ∈ antidiagonal n, n.choose i.1 • μ (L^[i.1] a) (R^[i.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => μ (L^[i] a) (R^[j] b)), Function.iterate_succ_apply', ih, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [map_nsmul, h, smul_add, Function.iterate_succ_apply', Function.iterate_succ_apply',
      Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hi).symm]

namespace Diff
variable (δ : Diff O A) {M B : Matrix ι ι A}

theorem nabla_smul (a : A) (g : Matrix ι ι A) : nabla δ.d M B (a • g) = a • nabla δ.d M B g + δ.d a • g := by
  simp only [nabla_apply, Fund.leibniz_smul δ.d δ.d_mul, Matrix.mul_smul, Matrix.smul_mul]; module

theorem nabla_mul (H g : Matrix ι ι A) : nabla δ.d M B (H * g) = H * nabla δ.d 0 B g + nabla δ.d M 0 H * g := by
  simp only [nabla_apply, Fund.leibniz_mul δ.d δ.d_mul, mul_add, sub_mul, mul_assoc, zero_mul, mul_zero, add_zero, sub_zero]; abel

theorem pow_dvd_nabla (hp : 0 < p) (hB : ∀ i k, (p : A) ∣ B i k) (n : ℕ) (g : Matrix ι ι A) (i k : ι) :
    (p : A) ^ (n / p) ∣ (nabla δ.d 0 B)^[n] g i k := by
  have cong (n g i k) : (p : A) ∣ (nabla δ.d 0 B)^[n] g i k - δ.d^[n] (g i k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨y, e⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', nabla_apply, zero_mul, sub_zero, Matrix.add_apply, Matrix.map_apply,
        add_sub_right_comm, ← map_sub, e, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
      exact dvd_add (dvd_mul_right _ _) (dvd_sum fun _ _ => (hB _ _).mul_left _)
  have this (m g) : ∃ f, (nabla δ.d 0 B)^[p * m] g = p ^ m • f := by
    induction m generalizing g with
    | zero => exact ⟨g, by simp⟩
    | succ m ih =>
      obtain ⟨f, e⟩ := exists_nsmul_matrix fun i k =>
        (dvd_iff_dvd_of_dvd_sub (cong p g i k)).2 ((Nat.cast_dvd_cast (Nat.dvd_factorial hp le_rfl)).trans (δ.dvd _ _))
      obtain ⟨f', e'⟩ := ih f
      exact ⟨f', by rw [Nat.mul_succ, Function.iterate_add_apply, e, iterate_map_nsmul, e', pow_succ', mul_smul]⟩
  obtain ⟨f, e⟩ := this (n / p) ((nabla δ.d 0 B)^[n % p] g)
  rw [← Function.iterate_add_apply, Nat.div_add_mod] at e
  rw [e, Matrix.smul_apply]; simp

theorem map_higher [DecidableEq ι] {T : Sys O ι} (hM : δ.φ T.q • M = T.A.map δ.φ) (n : ℕ) (i k : ι) :
    δ.φ (higher T.q (-T.Aᵀ) n k i) = δ.φ T.q ^ n * (nabla δ.d M 0)^[n] 1 i k := by
  induction n generalizing i with
  | zero => simp [higher, Matrix.one_apply, apply_ite δ.φ, @eq_comm _ k i]
  | succ n ih =>
    have this (j) : δ.φ (higher T.q (-T.Aᵀ) n k j * (-T.Aᵀ) j i) = -δ.φ T.q ^ (n + 1) * (M i j * (nabla δ.d M 0)^[n] 1 j k) := by
      have : δ.φ T.q * M i j = δ.φ (T.A i j) := congr($hM i j)
      rw [map_mul, ih, Matrix.neg_apply, transpose_apply, map_neg, ← this]; ring
    rw [Fund.higher_succ_apply, map_add, map_sum, sum_congr rfl fun j _ => this j, ← mul_sum, Function.iterate_succ_apply', nabla_apply,
      mul_zero, add_zero]
    simp only [map_sub, map_mul, map_natCast, ← δ.d_φ, ih, δ.d_mul, Matrix.sub_apply, Matrix.map_apply, Matrix.mul_apply]
    linear_combination (nabla δ.d M 0)^[n] 1 i k * Fund.leibniz_pow δ.d δ.d_mul (δ.φ T.q) n

end Diff

variable [DecidableEq ι] {T : Sys O ι}

theorem Wide.factorial_dvd_nabla (w : Wide p T E) (h : Adic O p) (hE : 0 < E) (hp : E < p) (δ : Diff O A) (hq : IsUnit (δ.φ T.q))
    {M : Matrix ι ι A} (hM : δ.φ T.q • M = T.A.map δ.φ) :
    ∃ c, ∀ B : Matrix ι ι A, (∀ i k, (p : A) ∣ B i k) → ∀ j g i k, (j.factorial : A) ∣ p ^ (c + j / (E * p)) * (nabla δ.d M B)^[j] g i k := by
  obtain ⟨c, w⟩ := w
  refine ⟨c, fun B hB j g i k => ?_⟩
  rw [← one_mul g, iterate_leibniz HMul.hMul _ _ _ δ.nabla_mul, Matrix.sum_apply, mul_sum]
  refine dvd_sum fun ⟨a, b⟩ e => ?_
  obtain rfl : a + b = j := mem_antidiagonal.1 e
  rw [Matrix.smul_apply, Matrix.mul_apply, Finset.smul_sum, mul_sum]
  refine dvd_sum fun s _ => ?_
  have x := _root_.map_dvd δ.φ (w a s i)
  rw [map_mul, δ.map_higher hM, mul_left_comm, (hq.pow a).dvd_mul_left] at x
  have y := _root_.map_dvd (δ.φ.comp C) (h.factorial_dvd_mul hE hp b)
  simp only [map_mul, map_pow, map_natCast] at x y
  have z := mul_dvd_mul_left ((a + b).choose a : A) (mul_dvd_mul x (y.trans (mul_dvd_mul_left _ (δ.pow_dvd_nabla h.prime.pos hB b g s k))))
  obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le (@Nat.div_add_div_le_add_div a b (E * p))
  convert z.mul_left ((p : A) ^ r) using 1
  · rw [Nat.choose_symm_add, ← Nat.add_choose_mul_factorial_mul_factorial]; push_cast; ring
  · rw [e]; ring

theorem Wide.dvd_nabla (w : Wide p T E) (h : Adic O p) (hE : 8 * D < E) (hp : E < p) (δ : Diff O A) (hq : IsUnit (δ.φ T.q))
    {M : Matrix ι ι A} (hM : δ.φ T.q • M = T.A.map δ.φ) :
    ∀ᶠ l in atTop, ∀ B : Matrix ι ι A, (∀ i k, (p : A) ∣ B i k) → ∀ g, (∀ i k, (p : A) ^ l ∣ nabla δ.d M B g i k) →
      ∀ j, 0 < j → j ≤ D * p * l → ∀ i k, (j.factorial * p ^ (l / 2) : A) ∣ (nabla δ.d M B)^[j] g i k := by
  obtain ⟨c, hc⟩ := w.factorial_dvd_nabla h (by omega) hp δ hq hM
  filter_upwards [eventually_ge_atTop (4 * (c + E * p))] with l hl B hB g hg j pos hj i k
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 pos
  obtain ⟨f, e⟩ := exists_nsmul_matrix (n := p ^ l) (g := nabla δ.d M B g) (by simpa using hg)
  have K : 0 < E * p := Nat.mul_pos (by omega) h.prime.pos
  have x := _root_.map_dvd (δ.φ.comp C) (h.natCast_dvd_pow K pos)
  simp only [map_pow, map_natCast] at x
  have small : 8 * ((j + 1) / (E * p)) ≤ l := Nat.le_of_mul_le_mul_right (c := E * p) (by
    have := Nat.div_mul_le_self (j + 1) (E * p)
    have := Nat.mul_le_mul_right (p * l) hE.le
    linarith) K
  have : j / (E * p) ≤ (j + 1) / (E * p) := Nat.div_le_div_right j.le_succ
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show l / 2 + (E * p + (j + 1) / (E * p)) + (c + j / (E * p)) ≤ l by omega)
  rw [Function.iterate_succ_apply, e, iterate_map_nsmul, Matrix.smul_apply, Nat.factorial_succ, Nat.cast_mul]
  convert (mul_dvd_mul_right (mul_dvd_mul x (hc B hB j f i k)) ((p : A) ^ (l / 2))).mul_left ((p : A) ^ r) using 1
  conv_lhs => rw [hr]
  rw [nsmul_eq_mul]; push_cast; ring

end PCurvatureTheory.Frob
