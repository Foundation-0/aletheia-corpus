import Conjectures.GTZSixRowsCore
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# The sharp bound for six equal-norm rows with three orthonormal columns

For every real `6 × 3` matrix `U` with `Uᵀ U = 1` and all rows of squared norm `1 / 2`, some
three rows form a square matrix whose squared least singular value is at least
`(1 - sin (π / 5)) / 2`, and the constant is attained.

The squared least singular value of a square matrix `S` is at least `t` exactly when
`t ‖x‖² ≤ ‖S x‖²` for all `x`; the statements below use that form.
-/

set_option linter.unusedSimpArgs false

namespace GTZSixRows

open Matrix

/-- A hollow symmetric involution of order six. -/
structure Inv6 (M : Matrix (Fin 6) (Fin 6) ℝ) : Prop where
  symm : ∀ i j, M i j = M j i
  diag : ∀ i, M i i = 0
  sq : M * M = 1

variable {M : Matrix (Fin 6) (Fin 6) ℝ}

/-- Sum of the squares of the three entries of a principal block. -/
def W (M : Matrix (Fin 6) (Fin 6) ℝ) (i j k : Fin 6) : ℝ := M i j ^ 2 + M i k ^ 2 + M j k ^ 2
/-- Product of the three entries of a principal block. -/
def P (M : Matrix (Fin 6) (Fin 6) ℝ) (i j k : Fin 6) : ℝ := M i j * M i k * M j k

lemma Inv6.sum (h : Inv6 M) (i j : Fin 6) :
    M i 0 * M 0 j + M i 1 * M 1 j + M i 2 * M 2 j + M i 3 * M 3 j + M i 4 * M 4 j
      + M i 5 * M 5 j = if i = j then 1 else 0 := by
  have := congrFun (congrFun h.sq i) j
  rwa [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply] at this

/-- Simultaneous relabelling and change of signs. -/
def relabel (M : Matrix (Fin 6) (Fin 6) ℝ) (σ : Fin 6 → Fin 6) (ε : Fin 6 → ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j => ε i * ε j * M (σ i) (σ j)

lemma Inv6.relabel (h : Inv6 M) {σ : Fin 6 → Fin 6} (hσ : Function.Injective σ)
    {ε : Fin 6 → ℝ} (hε : ∀ i, ε i ^ 2 = 1) : Inv6 (GTZSixRows.relabel M σ ε) where
  symm i j := by simp only [GTZSixRows.relabel, of_apply]; rw [h.symm]; ring
  diag i := by simp [GTZSixRows.relabel, h.diag]
  sq := by
    ext i j
    have hb : Function.Bijective σ := Finite.injective_iff_bijective.1 hσ
    have key : ∑ k, M (σ i) (σ k) * M (σ k) (σ j) = (1 : Matrix (Fin 6) (Fin 6) ℝ) (σ i) (σ j) := by
      rw [← h.sq, Matrix.mul_apply]
      exact Fintype.sum_bijective σ hb _ _ fun _ => rfl
    have e : ∑ k, GTZSixRows.relabel M σ ε i k * GTZSixRows.relabel M σ ε k j
        = ε i * ε j * ∑ k, M (σ i) (σ k) * M (σ k) (σ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [GTZSixRows.relabel, of_apply]
      linear_combination (ε i * ε j * M (σ i) (σ k) * M (σ k) (σ j)) * hε k
    rw [Matrix.mul_apply, e, key, Matrix.one_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; linear_combination hε i
    · rw [ite_eq_right hij, ite_eq_right fun c => hij (hσ c), mul_zero]

/-- Complementary principal blocks have the same `W` and opposite `P`. -/
lemma Inv6.compl0 (h : Inv6 M) :
    W M 0 1 2 = W M 3 4 5 ∧ P M 0 1 2 = -P M 3 4 5 := by
  have e : ∀ i j, i < j → (M i 0 * M 0 j + M i 1 * M 1 j + M i 2 * M 2 j + M i 3 * M 3 j
      + M i 4 * M 4 j + M i 5 * M 5 j = 0) := fun i j hij => by
    rw [h.sum, ite_eq_right hij.ne]
  have d : ∀ i, M i 0 * M 0 i + M i 1 * M 1 i + M i 2 * M 2 i + M i 3 * M 3 i
      + M i 4 * M 4 i + M i 5 * M 5 i = 1 := fun i => by rw [h.sum, ite_eq_left rfl]
  have d0 := d 0
  have d1 := d 1
  have d2 := d 2
  have d3 := d 3
  have d4 := d 4
  have d5 := d 5
  have e01 := e 0 1 (by decide)
  have e02 := e 0 2 (by decide)
  have e12 := e 1 2 (by decide)
  have e34 := e 3 4 (by decide)
  have e35 := e 3 5 (by decide)
  have e45 := e 4 5 (by decide)
  have e03 := e 0 3 (by decide)
  have e04 := e 0 4 (by decide)
  have e05 := e 0 5 (by decide)
  have e13 := e 1 3 (by decide)
  have e14 := e 1 4 (by decide)
  have e15 := e 1 5 (by decide)
  have e23 := e 2 3 (by decide)
  have e24 := e 2 4 (by decide)
  have e25 := e 2 5 (by decide)
  have s : ∀ i j : Fin 6, j < i → M i j = M j i := fun i j _ => h.symm i j
  simp only [h.diag, s 1 0 (by decide), s 2 0 (by decide), s 3 0 (by decide), s 4 0 (by decide),
    s 5 0 (by decide), s 2 1 (by decide), s 3 1 (by decide), s 4 1 (by decide),
    s 5 1 (by decide), s 3 2 (by decide), s 4 2 (by decide), s 5 2 (by decide),
    s 4 3 (by decide), s 5 3 (by decide), s 5 4 (by decide), mul_zero, zero_mul, add_zero,
    zero_add] at d0 d1 d2 d3 d4 d5 e01 e02 e12 e34 e35 e45 e03 e04 e05 e13 e14 e15 e23 e24 e25
  unfold W P
  constructor
  · linear_combination (d0 + d1 + d2 - d3 - d4 - d5) / 2
  · linear_combination (M 0 1 * e01 + M 0 2 * e02 + M 1 2 * e12
        + M 3 4 * e34 + M 3 5 * e35 + M 4 5 * e45) / 3
      - (M 0 3 * e03 + M 0 4 * e04 + M 0 5 * e05 + M 1 3 * e13 + M 1 4 * e14 + M 1 5 * e15
        + M 2 3 * e23 + M 2 4 * e24 + M 2 5 * e25) / 6

lemma Inv6.compl (h : Inv6 M) (f : Fin 6 → Fin 6) (hf : Function.Injective f) :
    W M (f 0) (f 1) (f 2) = W M (f 3) (f 4) (f 5) ∧
      P M (f 0) (f 1) (f 2) = -P M (f 3) (f 4) (f 5) := by
  have := (h.relabel hf (ε := fun _ => 1) (by simp)).compl0
  simpa [W, P, GTZSixRows.relabel] using this

/-- A block determinant identity for involutions. -/
lemma det_blocks {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (N : Matrix (Fin 6) (Fin 6) ℝ) (hN : N * N = 1) (e : m ⊕ n ≃ Fin 6) :
    (N.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det
      = N.det * (N.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det := by
  set K := N.submatrix e e with hK
  have hKK : K * K = 1 := by
    rw [hK, submatrix_mul_equiv, hN, submatrix_one_equiv]
  set A := K.toBlocks₁₁
  set B := K.toBlocks₁₂
  set C := K.toBlocks₂₁
  set D := K.toBlocks₂₂
  have hb : K = fromBlocks A B C D := (fromBlocks_toBlocks K).symm
  rw [hb, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hKK
  obtain ⟨_, h12, _, h22⟩ := hKK
  have key : K * fromBlocks 1 B 0 D = fromBlocks A 0 C 1 := by
    rw [hb, fromBlocks_multiply]
    simp [h12, h22]
  have := congrArg Matrix.det key
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, one_mul, det_one,
    mul_one] at this
  have hdet : K.det = N.det := det_submatrix_equiv_self e N
  rw [hdet] at this
  exact this.symm

/-! ## Elementary three-variable estimates -/

lemma heavy_triangle {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx' : (1 - aa) / 2 < x ^ 2) (hy' : (1 - aa) / 2 < y ^ 2) (hz' : (1 - aa) / 2 < z ^ 2)
    (hn : x ^ 2 + y ^ 2 + z ^ 2 + 2 * (x * y * z) ≤ 1)
    (h : aa ^ 2 + 2 * (x * y * z) / aa ≤ x ^ 2 + y ^ 2 + z ^ 2) : False := by
  obtain ⟨ha, ha'⟩ := aa_bounds
  have ha0 := aa_pos
  set u := (1 - aa) / 2 with hu
  have u0 : 0.206 < u := by rw [hu]; linarith
  have u1 : u < 0.2062 := by rw [hu]; linarith
  set v := √(x ^ 2 + y ^ 2 + z ^ 2 - 2 * u) with hv
  have hv2 : v ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 - 2 * u := Real.sq_sqrt (by linarith)
  have v0 : 0 ≤ v := Real.sqrt_nonneg _
  have vlow : 0.45 ≤ v := by
    apply Real.le_sqrt_of_sq_le; nlinarith only [hx', hy', hz', u0]
  have p0 : 0 ≤ x * y * z := mul_nonneg (mul_nonneg hx hy) hz
  have puv : u * v < x * y * z := by
    apply (pow_lt_pow_iff_left₀ (mul_nonneg (by linarith) v0) p0 two_ne_zero).1
    have e1 := sub_pos.2 hx'
    have e2 := sub_pos.2 hy'
    have e3 := sub_pos.2 hz'
    have m1 := mul_pos (mul_pos (by linarith : (0:ℝ) < u) e1) e2
    have m2 := mul_pos (mul_pos (by linarith : (0:ℝ) < u) e1) e3
    have m3 := mul_pos (mul_pos (by linarith : (0:ℝ) < u) e2) e3
    have m4 := mul_pos (mul_pos e1 e2) e3
    rw [mul_pow, hv2]
    nlinarith only [m1, m2, m3, m4]
  have va : v ≤ aa := by
    have h1 : (v + 1) * (v - aa) ≤ 0 := by
      have : (v + 1) * (v - aa) = v ^ 2 + 2 * u * v + 2 * u - 1 := by rw [hu]; ring
      rw [this, hv2]; linarith only [hn, puv, hv2]
    by_contra hc
    exact absurd h1 (not_le.2 (mul_pos (by linarith) (by linarith only [hc])))
  have hmul : aa ^ 3 + 2 * (x * y * z) ≤ aa * (x ^ 2 + y ^ 2 + z ^ 2) := by
    have := mul_le_mul_of_nonneg_left h ha0.le
    have e : aa * (aa ^ 2 + 2 * (x * y * z) / aa) = aa ^ 3 + 2 * (x * y * z) := by
      field_simp
    linarith only [this, e]
  have W : x ^ 2 + y ^ 2 + z ^ 2 = v ^ 2 + 2 * u := by linarith only [hv2]
  rw [W] at hmul
  have fin : 0 ≤ (aa - v) * (aa * (v + aa) - 2 * u) := by
    apply mul_nonneg (by linarith only [va])
    have : 0.58778 * (0.45 + 0.58778) ≤ aa * (v + aa) :=
      mul_le_mul ha.le (by linarith only [ha, vlow]) (by norm_num) ha0.le
    linarith only [this, u1]
  have e : aa * (v ^ 2 + 2 * u) - aa ^ 3 - 2 * (u * v)
      = -((aa - v) * (aa * (v + aa) - 2 * u)) := by rw [hu]; ring
  linarith only [fin, e, hmul, puv]

lemma quad_le {β γ K l h x : ℝ} (hl : l ≤ x) (hh : x ≤ h) (fl : l ^ 2 - β * l + γ < K)
    (fh : h ^ 2 - β * h + γ < K) : x ^ 2 - β * x + γ < K := by
  rcases eq_or_lt_of_le hl with rfl | hl'
  · exact fl
  have hlh : 0 < h - l := by linarith
  have h1 := mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hh)
  have h2 : (h - l) * (x ^ 2 - β * x + γ)
      ≤ (h - x) * (l ^ 2 - β * l + γ) + (x - l) * (h ^ 2 - β * h + γ) := by
    nlinarith only [mul_nonneg h1 hlh.le]
  have h3 : (h - x) * (l ^ 2 - β * l + γ) + (x - l) * (h ^ 2 - β * h + γ) < (h - l) * K := by
    have a1 := mul_le_mul_of_nonneg_left fl.le (sub_nonneg.2 hh)
    have a2 := mul_lt_mul_of_pos_left fh (sub_pos.2 hl')
    linarith only [a1, a2]
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h2 h3) hlh.le

lemma light_triangle {x y z : ℝ} (hx : 0.114 ≤ x) (hy : 0.114 ≤ y) (hz : 0.114 ≤ z)
    (hx' : x ^ 2 ≤ (1 - aa) / 2) (hy' : y ^ 2 ≤ (1 - aa) / 2) (hz' : z ^ 2 ≤ (1 - aa) / 2)
    (h : aa ^ 2 + 2 * (x * y * z) / aa ≤ x ^ 2 + y ^ 2 + z ^ 2) : False := by
  obtain ⟨ha, ha'⟩ := aa_bounds
  obtain ⟨hd, _⟩ := sq_bounds
  have ha0 := aa_pos
  have top : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ (1 - aa) / 2 → t ≤ 0.454 := by
    intro t ht ht'
    exact (pow_le_pow_iff_left₀ ht (by norm_num) two_ne_zero).1 (by linarith only [ht', ha])
  have xt := top x (by linarith) hx'
  have yt := top y (by linarith) hy'
  have zt := top z (by linarith) hz'
  set k := 2 / aa with hk
  have k0 : 3.402 ≤ k := by rw [hk, le_div_iff₀ ha0]; linarith only [ha']
  have k1 : k ≤ 3.403 := by rw [hk, div_le_iff₀ ha0]; linarith only [ha]
  have corner : ∀ p q r : ℝ, (p = 0.114 ∨ p = 0.454) → (q = 0.114 ∨ q = 0.454) →
      (r = 0.114 ∨ r = 0.454) → p ^ 2 + q ^ 2 + r ^ 2 - k * (p * q * r) < 0.345491 := by
    intro p q r hp hq hr
    have p0 : 0 ≤ p * q * r := by
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
        norm_num
    have := mul_le_mul_of_nonneg_right k0 p0
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
      norm_num at this ⊢ <;> linarith only [this]
  have s3 : ∀ p q : ℝ, (p = 0.114 ∨ p = 0.454) → (q = 0.114 ∨ q = 0.454) →
      p ^ 2 + q ^ 2 + z ^ 2 - k * (p * q * z) < 0.345491 := by
    intro p q hp hq
    have := quad_le (β := k * (p * q)) (γ := p ^ 2 + q ^ 2) (K := 0.345491) hz zt
      (by have := corner p q 0.114 hp hq (Or.inl rfl); linarith only [this])
      (by have := corner p q 0.454 hp hq (Or.inr rfl); linarith only [this])
    linarith only [this]
  have s2 : ∀ p : ℝ, (p = 0.114 ∨ p = 0.454) →
      p ^ 2 + y ^ 2 + z ^ 2 - k * (p * y * z) < 0.345491 := by
    intro p hp
    have := quad_le (β := k * (p * z)) (γ := p ^ 2 + z ^ 2) (K := 0.345491) hy yt
      (by have := s3 p 0.114 hp (Or.inl rfl); linarith only [this])
      (by have := s3 p 0.454 hp (Or.inr rfl); linarith only [this])
    linarith only [this]
  have s1 : x ^ 2 + y ^ 2 + z ^ 2 - k * (x * y * z) < 0.345491 := by
    have := quad_le (β := k * (y * z)) (γ := y ^ 2 + z ^ 2) (K := 0.345491) hx xt
      (by have := s2 0.114 (Or.inl rfl); linarith only [this])
      (by have := s2 0.454 (Or.inr rfl); linarith only [this])
    linarith only [this]
  have e : 2 * (x * y * z) / aa = k * (x * y * z) := by rw [hk]; ring
  linarith only [s1, e, h, hd]

/-- The form of `a + B`, with `B` the hollow symmetric matrix with entries `x y z`. -/
def form (a x y z : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  a * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
    + 2 * (x * v 0 * v 1 + y * v 0 * v 2 + z * v 1 * v 2)

/-- The determinant of `a + B`. -/
def det3 (a x y z : ℝ) : ℝ := a ^ 3 - a * (x ^ 2 + y ^ 2 + z ^ 2) + 2 * (x * y * z)

lemma form_nonneg_of_lt {a x y z : ℝ} (ha : 0 < a) (hx : x ^ 2 < a ^ 2)
    (hd : 0 ≤ det3 a x y z) (v : Fin 3 → ℝ) : 0 ≤ form a x y z v := by
  have h1 : 0 < a ^ 2 - x ^ 2 := by linarith
  have key : a * (a ^ 2 - x ^ 2) * form a x y z v
      = (a ^ 2 - x ^ 2) * (a * v 0 + x * v 1 + y * v 2) ^ 2
        + ((a ^ 2 - x ^ 2) * v 1 + (a * z - x * y) * v 2) ^ 2
        + a * det3 a x y z * v 2 ^ 2 := by
    unfold form det3; ring
  have : 0 ≤ a * (a ^ 2 - x ^ 2) * form a x y z v := by
    rw [key]
    exact add_nonneg (add_nonneg (mul_nonneg h1.le (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg (mul_nonneg ha.le hd) (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right this (mul_pos ha h1)

lemma entry_le {x y z : ℝ} (hW : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) (hd : 0 ≤ det3 aa x y z) :
    x ^ 2 ≤ aa ^ 2 := by
  obtain ⟨hs, _⟩ := sq_bounds
  have ha0 := aa_pos
  by_contra hc
  push Not at hc
  have hX : aa < |x| := by
    have := sq_lt_sq.1 hc
    rwa [abs_of_pos ha0] at this
  have h2 : 2 * (x * y * z) ≤ |x| * (y ^ 2 + z ^ 2) := by
    have h3 : 2 * |y * z| ≤ y ^ 2 + z ^ 2 := by
      rw [abs_mul, ← sq_abs y, ← sq_abs z]
      nlinarith only [sq_nonneg (|y| - |z|)]
    calc 2 * (x * y * z) ≤ |2 * (x * y * z)| := le_abs_self _
      _ = |x| * (2 * |y * z|) := by
          rw [abs_mul, mul_assoc x, abs_mul, abs_two]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have h4 : aa * (|x| + aa) ≤ y ^ 2 + z ^ 2 := by
    have h5 : (|x| - aa) * (aa * (|x| + aa)) ≤ (|x| - aa) * (y ^ 2 + z ^ 2) := by
      have e : (|x| - aa) * (aa * (|x| + aa)) = aa * x ^ 2 - aa ^ 3 := by
        rw [← sq_abs x]; ring
      unfold det3 at hd
      linarith only [e, hd, h2]
    exact le_of_mul_le_mul_left h5 (by linarith only [hX])
  have h6 : aa * (2 * aa) ≤ aa * (|x| + aa) :=
    mul_le_mul_of_nonneg_left (by linarith only [hX]) ha0.le
  nlinarith only [h6, h4, hc, hW, hs]

lemma form_nonneg {x y z : ℝ} (hW : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) (hd : 0 ≤ det3 aa x y z)
    (v : Fin 3 → ℝ) : 0 ≤ form aa x y z v := by
  obtain ⟨hs, _⟩ := sq_bounds
  have ha0 := aa_pos
  have hx := entry_le hW hd
  have step : ∀ e : ℝ, 0 < e → 0 ≤ form aa x y z v + e * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
    intro e he
    have h1 : x ^ 2 < (aa + e) ^ 2 :=
      lt_of_le_of_lt hx (pow_lt_pow_left₀ (by linarith) ha0.le two_ne_zero)
    have h2 : 0 ≤ det3 (aa + e) x y z := by
      have h3 : 0 ≤ (aa + e) ^ 2 + (aa + e) * aa + aa ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2) := by
        have : aa ^ 2 ≤ (aa + e) ^ 2 := pow_le_pow_left₀ ha0.le (by linarith) 2
        have : aa * aa ≤ (aa + e) * aa := mul_le_mul_of_nonneg_right (by linarith) ha0.le
        nlinarith only [this, ‹aa ^ 2 ≤ (aa + e) ^ 2›, hs, hW]
      have := mul_nonneg he.le h3
      have e' : det3 (aa + e) x y z = det3 aa x y z
          + e * ((aa + e) ^ 2 + (aa + e) * aa + aa ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2)) := by
        unfold det3; ring
      rw [e']; exact add_nonneg hd this
    have := form_nonneg_of_lt (by linarith) h1 h2 v
    unfold form at this ⊢
    linear_combination this
  by_contra hc
  push Not at hc
  set n := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 with hn
  have n0 : 0 ≤ n := by positivity
  set e := -form aa x y z v / (n + 1) with he
  have e0 : 0 < e := div_pos (by linarith) (by linarith)
  have h1 := step e e0
  have h2 : e * (n + 1) = -form aa x y z v := div_mul_cancel₀ _ (by linarith : n + 1 ≠ 0)
  linarith only [h1, h2, e0]

lemma form_pos_margin {x y z : ℝ} (hW : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) (hd : 0 < det3 aa x y z) :
    ∃ e : ℝ, 0 < e ∧ ∀ v, 0 ≤ form (aa - e) x y z v := by
  have ha0 := aa_pos
  have strict : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 → 0 < det3 aa x y z → x ^ 2 < aa ^ 2 := by
    intro x y z hW hd
    refine lt_of_le_of_ne (entry_le hW hd.le) fun hc => ?_
    have h2 : 2 * (x * y * z) ≤ aa * (y ^ 2 + z ^ 2) := by
      have hX : |x| = aa := (sq_eq_sq₀ (abs_nonneg _) ha0.le).1 (by rw [sq_abs, hc])
      have h3 : 2 * |y * z| ≤ y ^ 2 + z ^ 2 := by
        rw [abs_mul, ← sq_abs y, ← sq_abs z]
        nlinarith only [sq_nonneg (|y| - |z|)]
      calc 2 * (x * y * z) ≤ |2 * (x * y * z)| := le_abs_self _
        _ = |x| * (2 * |y * z|) := by
            rw [abs_mul, mul_assoc x, abs_mul, abs_two]; ring
        _ ≤ _ := by rw [hX]; exact mul_le_mul_of_nonneg_left h3 ha0.le
    have : det3 aa x y z = 2 * (x * y * z) - aa * (y ^ 2 + z ^ 2) := by
      unfold det3; rw [hc]; ring
    linarith
  have hx := strict x y z hW hd
  have hc : Continuous fun e : ℝ => det3 (aa - e) x y z := by unfold det3; fun_prop
  have h1 : ∀ᶠ e in nhds (0 : ℝ), 0 < det3 (aa - e) x y z :=
    continuousAt_const.eventually_lt hc.continuousAt (by simpa using hd)
  have h2 : ∀ᶠ e in nhds (0 : ℝ), x ^ 2 < (aa - e) ^ 2 :=
    continuousAt_const.eventually_lt (by fun_prop : ContinuousAt (fun e : ℝ => (aa - e) ^ 2) 0)
      (by simpa using hx)
  have h3 : ∀ᶠ e in nhds (0 : ℝ), e < aa := eventually_lt_nhds ha0
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 ((h1.and h2).and h3)
  have hr' := hr (y := r / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos r0)]; exact half_lt_self r0)
  refine ⟨r / 2, half_pos r0, fun v => ?_⟩
  exact form_nonneg_of_lt (by linarith [hr'.2]) hr'.1.2 hr'.1.1.le v

/-! ## Principal blocks of an involution -/

lemma Inv6.psd (h : Inv6 M) {s : ℝ} (hs : s ^ 2 = 1) : (1 + s • M).PosSemidef := by
  have hT : (1 + s • M)ᴴ = 1 + s • M := by
    ext i j
    simp only [conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, star_trivial,
      one_apply, h.symm j i, eq_comm (a := j)]
  have e : (1 + s • M) = (1 / 2 : ℝ) • ((1 + s • M)ᴴ * (1 + s • M)) := by
    rw [hT, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_smul_comm, h.sq,
      show s * s = 1 by linear_combination hs, one_smul]
    module
  rw [e]
  exact (posSemidef_conjTranspose_mul_self _).smul (by norm_num)

lemma Inv6.norm_bound (h : Inv6 M) {f : Fin 3 → Fin 6} (hf : Function.Injective f) :
    W M (f 0) (f 1) (f 2) + 2 * |P M (f 0) (f 1) (f 2)| ≤ 1 := by
  have key : ∀ s : ℝ, s ^ 2 = 1 →
      0 ≤ 1 - W M (f 0) (f 1) (f 2) + 2 * s * P M (f 0) (f 1) (f 2) := by
    intro s hs
    have := ((h.psd hs).submatrix f).det_nonneg
    rw [det_fin_three] at this
    simp only [submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_apply,
      hf.eq_iff, h.diag, h.symm (f 1) (f 0), h.symm (f 2) (f 0), h.symm (f 2) (f 1),
      Fin.reduceEq, ite_true, ite_false, mul_zero, add_zero, zero_add] at this
    unfold W P
    have s3 : s ^ 3 = s := by rw [pow_succ, hs, one_mul]
    linear_combination this
      - (M (f 0) (f 1) ^ 2 + M (f 0) (f 2) ^ 2 + M (f 1) (f 2) ^ 2) * hs
      + 2 * (M (f 0) (f 1) * M (f 0) (f 2) * M (f 1) (f 2)) * s3
  have h1 := key 1 (by norm_num)
  have h2 := key (-1) (by norm_num)
  rcases abs_cases (P M (f 0) (f 1) (f 2)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith

lemma inj3 {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Injective ![i, j, k] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first
    | rfl
    | exact absurd h hij
    | exact absurd h.symm hij
    | exact absurd h hik
    | exact absurd h.symm hik
    | exact absurd h hjk
    | exact absurd h.symm hjk

/-! ## The case without zero entries -/

/-- No principal block of order three is below the threshold. -/
def Bad (M : Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k → aa ^ 2 + 2 * |P M i j k| / aa ≤ W M i j k

lemma Bad.relabel (h : Bad M) {σ : Fin 6 → Fin 6} (hσ : Function.Injective σ)
    {ε : Fin 6 → ℝ} (hε : ∀ i, ε i ^ 2 = 1) : Bad (GTZSixRows.relabel M σ ε) := by
  intro i j k hij hik hjk
  have a1 : ∀ i, |ε i| = 1 := fun i =>
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).1 (by rw [sq_abs, hε]; norm_num)
  have eP : |P (GTZSixRows.relabel M σ ε) i j k| = |P M (σ i) (σ j) (σ k)| := by
    simp only [P, GTZSixRows.relabel, of_apply, abs_mul, a1, one_mul]
  have eW : W (GTZSixRows.relabel M σ ε) i j k = W M (σ i) (σ j) (σ k) := by
    simp only [W, GTZSixRows.relabel, of_apply, mul_pow, hε, one_mul]
  rw [eP, eW]
  exact h _ _ _ (hσ.ne hij) (hσ.ne hik) (hσ.ne hjk)

lemma mono_triangle (c : Fin 6 → Fin 6 → Bool) :
    ∃ i j k : Fin 6, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ c i j = c i k ∧ c i j = c j k := by
  have big : ∃ b : Bool, 2 < ((Finset.univ.erase (0 : Fin 6)).filter fun k => c 0 k = b).card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase (0 : Fin 6))
      (fun k => c 0 k = true)
    simp only [Bool.not_eq_true, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin] at this
    by_contra h
    push Not at h
    have := h true
    have := h false
    omega
  obtain ⟨b, hb⟩ := big
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.1 hb
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hi hj hk
  by_cases h1 : c i j = b
  · exact ⟨0, i, j, hi.1.symm, hj.1.symm, hij, by rw [hi.2, hj.2], by rw [hi.2, h1]⟩
  by_cases h2 : c i k = b
  · exact ⟨0, i, k, hi.1.symm, hk.1.symm, hik, by rw [hi.2, hk.2], by rw [hi.2, h2]⟩
  by_cases h3 : c j k = b
  · exact ⟨0, j, k, hj.1.symm, hk.1.symm, hjk, by rw [hj.2, hk.2], by rw [hj.2, h3]⟩
  have key : ∀ x y : Bool, x ≠ b → y ≠ b → x = y :=
    (by decide : ∀ b x y : Bool, x ≠ b → y ≠ b → x = y) b
  exact ⟨i, j, k, hij, hik, hjk, key _ _ h1 h2, key _ _ h1 h3⟩

lemma exists_small (h : Inv6 M) (hb : Bad M) : ∃ i j : Fin 6, i ≠ j ∧ |M i j| < 0.114 := by
  by_contra hc
  push Not at hc
  obtain ⟨i, j, k, hij, hik, hjk, c1, c2⟩ :=
    mono_triangle (fun i j => decide (M i j ^ 2 ≤ (1 - aa) / 2))
  have hn := h.norm_bound (inj3 hij hik hjk)
  have hH := hb i j k hij hik hjk
  simp only [Matrix.cons_val] at hn
  have eP : |P M i j k| = |M i j| * |M i k| * |M j k| := by simp only [P, abs_mul]
  have eW : W M i j k = |M i j| ^ 2 + |M i k| ^ 2 + |M j k| ^ 2 := by simp only [W, sq_abs]
  rw [eP, eW] at hn hH
  by_cases hl : M i j ^ 2 ≤ (1 - aa) / 2
  · rw [decide_eq_true hl] at c1 c2
    exact light_triangle (hc i j hij) (hc i k hik) (hc j k hjk) (by rwa [sq_abs])
      (by rw [sq_abs]; exact of_decide_eq_true c1.symm)
      (by rw [sq_abs]; exact of_decide_eq_true c2.symm) hH
  · rw [decide_eq_false hl] at c1 c2
    push Not at hl
    exact heavy_triangle (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (by rwa [sq_abs])
      (by rw [sq_abs]; exact lt_of_not_ge (of_decide_eq_false c1.symm))
      (by rw [sq_abs]; exact lt_of_not_ge (of_decide_eq_false c2.symm)) hn hH

/-- The relabellings of `{2,3,4,5}` used to normalise the sign pattern. -/
def perms : List (Fin 6 → Fin 6) :=
  [![0,1,2,3,4,5], ![0,1,2,3,5,4], ![0,1,2,4,3,5], ![0,1,2,4,5,3], ![0,1,2,5,3,4],
   ![0,1,2,5,4,3], ![0,1,3,2,4,5], ![0,1,3,2,5,4], ![0,1,3,4,2,5], ![0,1,3,4,5,2],
   ![0,1,3,5,2,4], ![0,1,3,5,4,2], ![0,1,4,2,3,5], ![0,1,4,2,5,3], ![0,1,4,3,2,5],
   ![0,1,4,3,5,2], ![0,1,4,5,2,3], ![0,1,4,5,3,2], ![0,1,5,2,3,4], ![0,1,5,2,4,3],
   ![0,1,5,3,2,4], ![0,1,5,3,4,2], ![0,1,5,4,2,3], ![0,1,5,4,3,2]]

/-- The wanted negative edges among the vertices `1, …, 5`. -/
def pattern (i j : Fin 6) : Bool :=
  [(1, 2), (2, 1), (2, 4), (4, 2), (4, 5), (5, 4), (5, 3), (3, 5), (3, 1), (1, 3)].contains
    ((i.val, j.val))

/-- The negative edges among `1, …, 5`, from the ten signs. -/
def signs (a b c d e f g h i j : Bool) : Fin 6 → Fin 6 → Bool :=
  ![![false, false, false, false, false, false],
    ![false, false, a, b, c, d],
    ![false, a, false, e, f, g],
    ![false, b, e, false, h, i],
    ![false, c, f, h, false, j],
    ![false, d, g, i, j, false]]

/-- The five-cycle conditions on the ten signs. -/
def cycleConditions (a b c d e f g h i j : Bool) : Bool :=
  (a || b || c || d) &&
    !(a && b && c && d) &&
    (a || e || f || g) &&
    !(a && e && f && g) &&
    (b || e || h || i) &&
    !(b && e && h && i) &&
    (c || f || h || j) &&
    !(c && f && h && j) &&
    (d || g || i || j) &&
    !(d && g && i && j) &&
    (a ^^ h ^^ i ^^ j) &&
    (b ^^ f ^^ g ^^ j) &&
    (c ^^ e ^^ g ^^ i) &&
    (d ^^ e ^^ f ^^ h) &&
    (e ^^ c ^^ d ^^ j) &&
    (f ^^ b ^^ d ^^ i) &&
    (g ^^ b ^^ c ^^ h) &&
    (h ^^ a ^^ d ^^ g) &&
    (i ^^ a ^^ c ^^ f) &&
    (j ^^ a ^^ b ^^ e)

/-- The relabelling `p` turns the signs into the wanted pattern. -/
def fits (s : Fin 6 → Fin 6 → Bool) (p : Fin 6 → Fin 6) : Bool :=
  decide (∀ x y : Fin 6, x ≠ 0 → y ≠ 0 → x ≠ y → s (p x) (p y) = pattern x y)

lemma five_cycle_check : ∀ a b c d e f g h i j : Bool,
    (!cycleConditions a b c d e f g h i j
      || perms.any (fits (signs a b c d e f g h i j))) = true := by
  decide +kernel

/-- Each vertex of `K₅` has edges of both signs, and each edge has an odd number of negative
edges among itself and the complementary triangle: the negative graph is a five-cycle. -/
lemma five_cycle (a b c d e f g h i j : Bool)
    (hc : cycleConditions a b c d e f g h i j = true) :
    ∃ p ∈ perms, ∀ x y : Fin 6, x ≠ 0 → y ≠ 0 → x ≠ y →
      signs a b c d e f g h i j (p x) (p y) = pattern x y := by
  have := five_cycle_check a b c d e f g h i j
  rw [hc] at this
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, fits, decide_eq_true_eq] at this
  exact this

lemma perms_spec : ∀ p ∈ perms, Function.Injective p ∧ p 0 = 0 ∧ p 1 = 1 := by
  intro p hp
  simp only [perms, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, rfl, rfl⟩

lemma normalise (h : Inv6 M) (hb : Bad M) (hn : ∀ i j, i ≠ j → M i j ≠ 0) :
    ∃ N : Matrix (Fin 6) (Fin 6) ℝ, Inv6 N ∧ Bad N ∧ |N 0 1| < 0.114 ∧
      (∀ i j, i ≠ j → |N 0 1| ≤ |N i j|) ∧
      (∀ i j, i < j → if pattern i j then N i j < 0 else 0 < N i j) := by
  obtain ⟨i₀, j₀, h0, hs⟩ := exists_small h hb
  obtain ⟨⟨i, j⟩, hm, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun p : Fin 6 × Fin 6 => p.1 ≠ p.2) (fun p => |M p.1 p.2|)
    ⟨(i₀, j₀), by simpa using h0⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall] at hm hmin
  have hsmall : |M i j| < 0.114 := lt_of_le_of_lt (hmin i₀ j₀ h0) hs
  set σ : Equiv.Perm (Fin 6) :=
    (Equiv.swap 1 (Equiv.swap 0 i j)).trans (Equiv.swap 0 i) with hσ
  have s0 : σ 0 = i := by
    have : Equiv.swap 0 i j ≠ 0 := by
      intro c
      have := congrArg (Equiv.swap 0 i) c
      rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      exact hm this.symm
    rw [hσ, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) this.symm,
      Equiv.swap_apply_left]
  have s1 : σ 1 = j := by
    rw [hσ, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]
  set ε : Fin 6 → ℝ := fun k => if M i (σ k) < 0 then -1 else 1 with hε
  have ε2 : ∀ k, ε k ^ 2 = 1 := fun k => by simp only [hε]; split <;> norm_num
  have ε0 : ε 0 = 1 := by simp [hε, s0, h.diag]
  set N := relabel M σ ε with hN
  have iN : Inv6 N := h.relabel σ.injective ε2
  have bN : Bad N := hb.relabel σ.injective ε2
  have aN : ∀ x y, |N x y| = |M (σ x) (σ y)| := by
    intro x y
    have a1 : ∀ i, |ε i| = 1 := fun i =>
      (sq_eq_sq₀ (abs_nonneg _) zero_le_one).1 (by rw [sq_abs, ε2]; norm_num)
    simp only [hN, relabel, of_apply, abs_mul, a1, one_mul]
  have N0 : ∀ k, k ≠ 0 → 0 < N 0 k := by
    intro k hk
    have hne : M i (σ k) ≠ 0 := by
      rw [← s0]; exact hn _ _ (σ.injective.ne hk.symm)
    have e : N 0 k = ε k * M i (σ k) := by
      simp only [hN, relabel, of_apply, ε0, one_mul, s0]
    rw [e]
    simp only [hε]
    split
    · linarith
    · rename_i hc
      rw [one_mul]; exact lt_of_le_of_ne (not_lt.1 hc) hne.symm
  have Nne : ∀ x y, x ≠ y → N x y ≠ 0 := by
    intro x y hxy c
    have := congrArg abs c
    rw [aN, abs_zero, abs_eq_zero] at this
    exact hn _ _ (σ.injective.ne hxy) this
  set neg : Fin 6 → Fin 6 → Bool := fun x y => decide (N x y < 0) with hneg
  -- orthogonality with the first row
  have mixed : ∀ k, k ≠ 0 → (∃ l, l ≠ 0 ∧ l ≠ k ∧ N l k < 0) ∧
      (∃ l, l ≠ 0 ∧ l ≠ k ∧ 0 < N l k) := by
    intro k hk
    have hs : ∑ l, N 0 l * N l k = 0 := by
      have := congrFun (congrFun iN.sq 0) k
      rwa [Matrix.mul_apply, Matrix.one_apply, ite_eq_right hk.symm] at this
    have ex : ∃ l : Fin 6, l ≠ 0 ∧ l ≠ k :=
      (by decide : ∀ k : Fin 6, k ≠ 0 → ∃ l : Fin 6, l ≠ 0 ∧ l ≠ k) k hk
    have term : ∀ l, l = 0 ∨ l = k → N 0 l * N l k = 0 := by
      rintro l (rfl | rfl) <;> simp [iN.diag]
    have other : ∀ l, l ≠ 0 → l ≠ k → N l k < 0 ∨ 0 < N l k := fun l _ h2 =>
      lt_or_gt_of_ne (Nne l k h2)
    constructor
    · by_contra hc
      push Not at hc
      have pos : ∀ l, l ≠ 0 → l ≠ k → 0 < N 0 l * N l k := fun l h1 h2 =>
        mul_pos (N0 l h1) (lt_of_le_of_ne (hc l h1 h2) (Nne l k h2).symm)
      obtain ⟨l, h1, h2⟩ := ex
      refine absurd hs (ne_of_gt (Finset.sum_pos' (fun m _ => ?_) ⟨l, Finset.mem_univ _, pos l h1 h2⟩))
      by_cases hm : m = 0 ∨ m = k
      · rw [term m hm]
      · push Not at hm; exact (pos m hm.1 hm.2).le
    · by_contra hc
      push Not at hc
      have pos : ∀ l, l ≠ 0 → l ≠ k → N 0 l * N l k < 0 := fun l h1 h2 =>
        mul_neg_of_pos_of_neg (N0 l h1) (lt_of_le_of_ne (hc l h1 h2) (Nne l k h2))
      obtain ⟨l, h1, h2⟩ := ex
      have : ∑ m, -(N 0 m * N m k) = 0 := by rw [Finset.sum_neg_distrib, hs, neg_zero]
      refine absurd this (ne_of_gt (Finset.sum_pos' (fun m _ => ?_)
        ⟨l, Finset.mem_univ _, neg_pos.2 (pos l h1 h2)⟩))
      by_cases hm : m = 0 ∨ m = k
      · rw [term m hm, neg_zero]
      · push Not at hm; exact (neg_pos.2 (pos m hm.1 hm.2)).le
  have nsym : ∀ x y, N x y < 0 ↔ N y x < 0 := fun x y => by rw [iN.symm]
  have bit : ∀ x y, x ≠ y → (neg x y = true ∧ N x y < 0) ∨ (neg x y = false ∧ 0 < N x y) := by
    intro x y hxy
    rcases lt_or_gt_of_ne (Nne x y hxy) with h | h
    · exact Or.inl ⟨by simp [hneg, h], h⟩
    · exact Or.inr ⟨by simp [hneg, not_lt.2 h.le], h⟩
  -- parity from complementary blocks
  have parity : ∀ f : Fin 6 → Fin 6, Function.Injective f → f 0 = 0 →
      (neg (f 1) (f 2) ^^ neg (f 3) (f 4) ^^ neg (f 3) (f 5) ^^ neg (f 4) (f 5)) = true := by
    intro f hf f0
    have c := (iN.compl f hf).2
    have ne0 : ∀ x, x ≠ 0 → f x ≠ 0 := fun x hx => f0 ▸ hf.ne hx
    have p1 := N0 (f 1) (ne0 1 (by decide))
    have p2 := N0 (f 2) (ne0 2 (by decide))
    unfold P at c
    rw [f0] at c
    have pp := mul_pos p1 p2
    rcases bit (f 1) (f 2) (hf.ne (by decide)) with ⟨b1, h1⟩ | ⟨b1, h1⟩ <;>
    rcases bit (f 3) (f 4) (hf.ne (by decide)) with ⟨b2, h2⟩ | ⟨b2, h2⟩ <;>
    rcases bit (f 3) (f 5) (hf.ne (by decide)) with ⟨b3, h3⟩ | ⟨b3, h3⟩ <;>
    rcases bit (f 4) (f 5) (hf.ne (by decide)) with ⟨b4, h4⟩ | ⟨b4, h4⟩ <;>
    rw [b1, b2, b3, b4] <;> first
      | rfl
      | (exfalso
         have q1 := mul_pos pp (abs_pos.2 (Nne _ _ (hf.ne (by decide : (1 : Fin 6) ≠ 2))))
         have q2 := mul_pos (mul_pos (abs_pos.2 (Nne _ _ (hf.ne (by decide : (3 : Fin 6) ≠ 4))))
           (abs_pos.2 (Nne _ _ (hf.ne (by decide : (3 : Fin 6) ≠ 5)))))
           (abs_pos.2 (Nne _ _ (hf.ne (by decide : (4 : Fin 6) ≠ 5))))
         first | rw [abs_of_neg h1] at q1 | rw [abs_of_pos h1] at q1
         first | rw [abs_of_neg h2] at q2 | rw [abs_of_pos h2] at q2
         first | rw [abs_of_neg h3] at q2 | rw [abs_of_pos h3] at q2
         first | rw [abs_of_neg h4] at q2 | rw [abs_of_pos h4] at q2
         nlinarith only [c, q1, q2])
  have both : ∀ k a b c d : Fin 6, k ≠ 0 → (∀ l, l ≠ 0 → l ≠ k → l = a ∨ l = b ∨ l = c ∨ l = d) →
      (neg a k || neg b k || neg c k || neg d k) = true ∧
      (neg a k && neg b k && neg c k && neg d k) = false := by
    intro k a b c d hk cover
    obtain ⟨⟨l, l0, lk, hl⟩, ⟨m, m0, mk, hm⟩⟩ := mixed k hk
    constructor
    · have : neg l k = true := by simp [hneg, hl]
      rcases cover l l0 lk with rfl | rfl | rfl | rfl <;> simp [this]
    · have : neg m k = false := by simp [hneg, not_lt.2 hm.le]
      rcases cover m m0 mk with rfl | rfl | rfl | rfl <;> simp [this]
  have nc : ∀ x y, neg x y = neg y x := fun x y => by simp only [hneg, nsym x y]
  have m1 := both 1 2 3 4 5 (by decide) (by decide)
  have m2 := both 2 1 3 4 5 (by decide) (by decide)
  have m3 := both 3 1 2 4 5 (by decide) (by decide)
  have m4 := both 4 1 2 3 5 (by decide) (by decide)
  have m5 := both 5 1 2 3 4 (by decide) (by decide)
  simp only [nc 2 1, nc 3 1, nc 4 1, nc 5 1, nc 3 2, nc 4 2, nc 5 2, nc 4 3, nc 5 3,
    nc 5 4] at m1 m2 m3 m4 m5
  have q : ∀ a b c d e : Fin 6, Function.Injective ![0, a, b, c, d, e] →
      (neg a b ^^ neg c d ^^ neg c e ^^ neg d e) = true := fun a b c d e hf => by
    simpa using parity _ hf rfl
  have cond : cycleConditions (neg 1 2) (neg 1 3) (neg 1 4) (neg 1 5) (neg 2 3) (neg 2 4)
      (neg 2 5) (neg 3 4) (neg 3 5) (neg 4 5) = true := by
    unfold cycleConditions
    rw [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2,
      q 1 2 3 4 5 (by decide), q 1 3 2 4 5 (by decide), q 1 4 2 3 5 (by decide),
      q 1 5 2 3 4 (by decide), q 2 3 1 4 5 (by decide), q 2 4 1 3 5 (by decide),
      q 2 5 1 3 4 (by decide), q 3 4 1 2 5 (by decide), q 3 5 1 2 4 (by decide),
      q 4 5 1 2 3 (by decide)]
    rfl
  obtain ⟨p, hp, hpat⟩ := five_cycle _ _ _ _ _ _ _ _ _ _ cond
  obtain ⟨pinj, p0, p1⟩ := perms_spec p hp
  refine ⟨relabel N p (fun _ => 1), iN.relabel pinj (by simp), bN.relabel pinj (by simp), ?_⟩
  have e : ∀ x y, relabel N p (fun _ => 1) x y = N (p x) (p y) := fun x y => by
    simp [relabel]
  simp only [e, p0, p1]
  have e01 : |N 0 1| = |M i j| := by rw [aN, s0, s1]
  refine ⟨e01 ▸ hsmall, fun x y hxy => ?_, fun x y hxy => ?_⟩
  · rw [e01, aN]
    exact hmin _ _ (σ.injective.ne (pinj.ne hxy))
  · have pne : ∀ z, z ≠ 0 → p z ≠ 0 := fun z hz => p0 ▸ pinj.ne hz
    by_cases hx : x = 0
    · subst hx
      have : pattern 0 y = false := by revert y; decide
      rw [this, p0]
      exact N0 _ (pne _ hxy.ne')
    have hy : y ≠ 0 := by
      intro c; subst c; exact absurd hxy (Fin.not_lt_zero x)
    have tbl : ∀ a b : Fin 6, a ≠ 0 → b ≠ 0 → a ≠ b →
        signs (neg 1 2) (neg 1 3) (neg 1 4) (neg 1 5) (neg 2 3) (neg 2 4) (neg 2 5) (neg 3 4)
          (neg 3 5) (neg 4 5) a b = neg a b := by
      intro a b ha hb hab
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl ha
        | exact absurd rfl hb
        | exact absurd rfl hab
        | rfl
        | exact nc _ _
    have h1 := hpat x y hx hy hxy.ne
    rw [tbl _ _ (pne x hx) (pne y hy) (pinj.ne hxy.ne)] at h1
    rw [← h1]
    rcases bit (p x) (p y) (pinj.ne hxy.ne) with ⟨b, h⟩ | ⟨b, h⟩ <;> simp [b, h]

/-- The vertex `s` of the pair `i`. -/
def vtx : Fin 3 → Fin 2 → Fin 6 := ![![0, 1], ![2, 3], ![4, 5]]

lemma not_bad_of_ne_zero (h : Inv6 M) (hn : ∀ i j, i ≠ j → M i j ≠ 0) (hb : Bad M) : False := by
  obtain ⟨N, iN, bN, small, hmin, hpat⟩ := normalise h hb hn
  set y : Fin 6 → Fin 6 → ℝ := fun i j => |N i j| with hy
  have ysym : ∀ i j, y i j = y j i := fun i j => by simp only [hy, iN.symm i j]
  have yd : ∀ i, y i i = 0 := fun i => by simp [hy, iN.diag]
  have ynn : ∀ i j, 0 ≤ y i j := fun i j => abs_nonneg _
  have sg : ∀ i j, i < j → N i j = if pattern i j then -y i j else y i j := by
    intro i j hij
    have := hpat i j hij
    simp only [hy]
    split
    · rename_i hc
      rw [ite_eq_left hc] at this; rw [abs_of_neg this, neg_neg]
    · rename_i hc
      rw [ite_eq_right hc] at this; rw [abs_of_pos this]
  have ypos : ∀ i j, i ≠ j → 0 < y i j := by
    intro i j hij
    refine abs_pos.2 ?_
    rcases lt_or_gt_of_ne hij with h | h
    · have := hpat i j h
      split at this
      exacts [this.ne, this.ne']
    · rw [iN.symm]
      have := hpat j i h
      split at this
      exacts [this.ne, this.ne']
  have n01 : N 0 1 = y 0 1 := by rw [sg 0 1 (by decide)]; rfl
  have n02 : N 0 2 = y 0 2 := by rw [sg 0 2 (by decide)]; rfl
  have n03 : N 0 3 = y 0 3 := by rw [sg 0 3 (by decide)]; rfl
  have n04 : N 0 4 = y 0 4 := by rw [sg 0 4 (by decide)]; rfl
  have n05 : N 0 5 = y 0 5 := by rw [sg 0 5 (by decide)]; rfl
  have n12 : N 1 2 = -y 1 2 := by rw [sg 1 2 (by decide)]; rfl
  have n13 : N 1 3 = -y 1 3 := by rw [sg 1 3 (by decide)]; rfl
  have n14 : N 1 4 = y 1 4 := by rw [sg 1 4 (by decide)]; rfl
  have n15 : N 1 5 = y 1 5 := by rw [sg 1 5 (by decide)]; rfl
  have n23 : N 2 3 = y 2 3 := by rw [sg 2 3 (by decide)]; rfl
  have n24 : N 2 4 = -y 2 4 := by rw [sg 2 4 (by decide)]; rfl
  have n25 : N 2 5 = y 2 5 := by rw [sg 2 5 (by decide)]; rfl
  have n34 : N 3 4 = y 3 4 := by rw [sg 3 4 (by decide)]; rfl
  have n35 : N 3 5 = -y 3 5 := by rw [sg 3 5 (by decide)]; rfl
  have n45 : N 4 5 = -y 4 5 := by rw [sg 4 5 (by decide)]; rfl
  have low : ∀ i j, i < j → N j i = N i j := fun i j _ => iN.symm j i
  have l10 := (low 0 1 (by decide)).trans n01
  have l20 := (low 0 2 (by decide)).trans n02
  have l30 := (low 0 3 (by decide)).trans n03
  have l40 := (low 0 4 (by decide)).trans n04
  have l50 := (low 0 5 (by decide)).trans n05
  have l21 := (low 1 2 (by decide)).trans n12
  have l31 := (low 1 3 (by decide)).trans n13
  have l41 := (low 1 4 (by decide)).trans n14
  have l51 := (low 1 5 (by decide)).trans n15
  have l32 := (low 2 3 (by decide)).trans n23
  have l42 := (low 2 4 (by decide)).trans n24
  have l52 := (low 2 5 (by decide)).trans n25
  have l43 := (low 3 4 (by decide)).trans n34
  have l53 := (low 3 5 (by decide)).trans n35
  have l54 := (low 4 5 (by decide)).trans n45
  -- generic facts
  have tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      aa ^ 2 + 2 * (y i j * y i k * y j k) / aa ≤ y i j ^ 2 + y i k ^ 2 + y j k ^ 2 := by
    intro i j k h1 h2 h3
    have := bN i j k h1 h2 h3
    simpa only [P, W, abs_mul, hy, sq_abs] using this
  have comp : ∀ f : Fin 6 → Fin 6, Function.Injective f →
      y (f 0) (f 1) * y (f 0) (f 2) * y (f 1) (f 2)
        = y (f 3) (f 4) * y (f 3) (f 5) * y (f 4) (f 5) := by
    intro f hf
    have := congrArg abs (iN.compl f hf).2
    simpa only [P, abs_neg, abs_mul, hy] using this
  have row : ∀ i, y i 0 ^ 2 + y i 1 ^ 2 + y i 2 ^ 2 + y i 3 ^ 2 + y i 4 ^ 2 + y i 5 ^ 2 = 1 := by
    intro i
    have := iN.sum i i
    rw [ite_eq_left rfl] at this
    simp only [hy, sq_abs]
    linear_combination this + N i 0 * iN.symm i 0 + N i 1 * iN.symm i 1
      + N i 2 * iN.symm i 2 + N i 3 * iN.symm i 3 + N i 4 * iN.symm i 4
      + N i 5 * iN.symm i 5
  have orth : ∀ i j, i ≠ j → N i 0 * N 0 j + N i 1 * N 1 j + N i 2 * N 2 j + N i 3 * N 3 j
      + N i 4 * N 4 j + N i 5 * N 5 j = 0 := fun i j hij => by rw [iN.sum, ite_eq_right hij]
  have d0 : y 0 2 * y 1 2 + y 0 3 * y 1 3 = y 0 4 * y 1 4 + y 0 5 * y 1 5 := by
    have := orth 0 1 (by decide)
    rw [iN.diag, iN.diag, n02, l21, n03, l31, n04, l41, n05, l51] at this
    linear_combination -this
  have d1 : y 2 4 * y 3 4 + y 2 5 * y 3 5 = y 0 2 * y 0 3 + y 1 2 * y 1 3 := by
    have := orth 2 3 (by decide)
    rw [iN.diag, iN.diag, l20, n03, l21, n13, n24, l43, n25, l53] at this
    linear_combination -this
  have d2 : y 0 4 * y 0 5 + y 1 4 * y 1 5 = y 2 4 * y 2 5 + y 3 4 * y 3 5 := by
    have := orth 4 5 (by decide)
    rw [iN.diag, iN.diag, l40, n05, l41, n15, l42, n25, l43, n35] at this
    linear_combination this
  -- determinants
  have detN : N.det = -1 := by
    set f : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv with hf
    have := det_blocks N iN.sq f
    have c := (iN.compl id Function.injective_id).2
    have e1 : (N.submatrix (f ∘ Sum.inl) (f ∘ Sum.inl)).det = 2 * P N 0 1 2 := by
      rw [det_fin_three]
      simp only [submatrix_apply, Function.comp_apply, hf, finSumFinEquiv_apply_left]
      change N 0 0 * N 1 1 * N 2 2 - N 0 0 * N 1 2 * N 2 1 - N 0 1 * N 1 0 * N 2 2
        + N 0 1 * N 1 2 * N 2 0 + N 0 2 * N 1 0 * N 2 1 - N 0 2 * N 1 1 * N 2 0 = _
      unfold P
      rw [iN.diag, iN.diag, iN.diag, iN.symm 1 0, iN.symm 2 0, iN.symm 2 1]; ring
    have e2 : (N.submatrix (f ∘ Sum.inr) (f ∘ Sum.inr)).det = 2 * P N 3 4 5 := by
      rw [det_fin_three]
      simp only [submatrix_apply, Function.comp_apply, hf, finSumFinEquiv_apply_right]
      change N 3 3 * N 4 4 * N 5 5 - N 3 3 * N 4 5 * N 5 4 - N 3 4 * N 4 3 * N 5 5
        + N 3 4 * N 4 5 * N 5 3 + N 3 5 * N 4 3 * N 5 4 - N 3 5 * N 4 4 * N 5 3 = _
      unfold P
      rw [iN.diag, iN.diag, iN.diag, iN.symm 4 3, iN.symm 5 3, iN.symm 5 4]; ring
    rw [e1, e2] at this
    simp only [id] at c
    have p0 : P N 0 1 2 ≠ 0 := by
      unfold P
      rw [n01, n02, n12]
      have := ypos 0 1 (by decide)
      have := ypos 0 2 (by decide)
      have := ypos 1 2 (by decide)
      exact mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) (by simpa using ‹0 < y 1 2›.ne')
    have p3 : P N 3 4 5 = -P N 0 1 2 := by rw [c, neg_neg]
    rw [p3] at this
    have : (N.det + 1) * (2 * P N 0 1 2) = 0 := by linear_combination this
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h (mul_ne_zero two_ne_zero p0)
  have minor : ∀ f : Fin 4 ⊕ Fin 2 ≃ Fin 6,
      (N.submatrix (f ∘ Sum.inl) (f ∘ Sum.inl)).det
        = N (f (Sum.inr 0)) (f (Sum.inr 1)) ^ 2 := by
    intro f
    rw [det_blocks N iN.sq f, detN, det_fin_two]
    simp only [submatrix_apply, Function.comp_apply, iN.diag,
      iN.symm (f (Sum.inr 1)) (f (Sum.inr 0))]
    ring
  have det4 : ∀ v : Fin 4 → Fin 6, (N.submatrix v v).det
      = (N (v 0) (v 1) * N (v 2) (v 3)) ^ 2 + (N (v 0) (v 2) * N (v 1) (v 3)) ^ 2
        + (N (v 0) (v 3) * N (v 1) (v 2)) ^ 2
        - 2 * (N (v 0) (v 1) * N (v 2) (v 3)) * (N (v 0) (v 2) * N (v 1) (v 3))
        - 2 * (N (v 0) (v 1) * N (v 2) (v 3)) * (N (v 0) (v 3) * N (v 1) (v 2))
        - 2 * (N (v 0) (v 2) * N (v 1) (v 3)) * (N (v 0) (v 3) * N (v 1) (v 2)) := by
    intro v
    rw [det_succ_row_zero, Fin.sum_univ_four]
    simp only [det_fin_three, submatrix_apply, submatrix_submatrix, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
      show Fin.succAbove (0 : Fin 4) 0 = 1 from rfl, show Fin.succAbove (0 : Fin 4) 1 = 2 from rfl,
      show Fin.succAbove (0 : Fin 4) 2 = 3 from rfl, show Fin.succAbove (1 : Fin 4) 0 = 0 from rfl,
      show Fin.succAbove (1 : Fin 4) 1 = 2 from rfl, show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl,
      show Fin.succAbove (2 : Fin 4) 0 = 0 from rfl, show Fin.succAbove (2 : Fin 4) 1 = 1 from rfl,
      show Fin.succAbove (2 : Fin 4) 2 = 3 from rfl, show Fin.succAbove (3 : Fin 4) 0 = 0 from rfl,
      show Fin.succAbove (3 : Fin 4) 1 = 1 from rfl, show Fin.succAbove (3 : Fin 4) 2 = 2 from rfl,
      iN.diag, iN.symm (v 1) (v 0), iN.symm (v 2) (v 0), iN.symm (v 3) (v 0),
      iN.symm (v 2) (v 1), iN.symm (v 3) (v 1), iN.symm (v 3) (v 2), Fin.val_zero, Fin.val_one,
      Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
    ring
  have mk : ∀ v : Fin 6 → Fin 6, Function.Injective v →
      N (v 4) (v 5) ^ 2
        = (N (v 0) (v 1) * N (v 2) (v 3)) ^ 2 + (N (v 0) (v 2) * N (v 1) (v 3)) ^ 2
        + (N (v 0) (v 3) * N (v 1) (v 2)) ^ 2
        - 2 * (N (v 0) (v 1) * N (v 2) (v 3)) * (N (v 0) (v 2) * N (v 1) (v 3))
        - 2 * (N (v 0) (v 1) * N (v 2) (v 3)) * (N (v 0) (v 3) * N (v 1) (v 2))
        - 2 * (N (v 0) (v 2) * N (v 1) (v 3)) * (N (v 0) (v 3) * N (v 1) (v 2)) := by
    intro v hv
    set e : Fin 6 ≃ Fin 6 := Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
    have h1 := minor ((finSumFinEquiv : Fin 4 ⊕ Fin 2 ≃ Fin 6).trans e)
    rw [det4] at h1
    exact h1.symm
  have k0 := mk ![0, 1, 2, 3, 4, 5] (by decide)
  have k1 := mk ![2, 3, 4, 5, 0, 1] (by decide)
  have k2 := mk ![4, 5, 0, 1, 2, 3] (by decide)
  simp only [Matrix.cons_val] at k0 k1 k2
  rw [n45, n01, n23, n02, n13, n03, n12] at k0
  rw [n01, n23, n45, n24, n35, n25, n34] at k1
  rw [n23, n45, n01, l40, l51, l41, l50] at k2
  -- the block system
  let X : Blocks :=
    { ρ := fun i => y (vtx i 0) (vtx i 1)
      B := fun i s t => y (vtx i s) (vtx (i + 1) t)
      ρpos := fun i => ypos _ _ (by fin_cases i <;> decide)
      Bpos := fun i s t => ypos _ _ (by fin_cases i <;> fin_cases s <;> fin_cases t <;> decide)
      rowN := by
        intro i s
        have r := row (vtx i s)
        fin_cases i <;> fin_cases s <;>
          simp only [vtx, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, zero_add,
            Fin.reduceAdd, Matrix.cons_val, yd, ysym 1 0, ysym 2 0, ysym 3 0, ysym 4 0, ysym 5 0,
            ysym 2 1, ysym 3 1, ysym 4 1, ysym 5 1, ysym 3 2, ysym 4 2, ysym 5 2, ysym 4 3,
            ysym 5 3, ysym 5 4] at r ⊢ <;> linear_combination r
      dot := by
        intro i
        fin_cases i <;>
          simp only [vtx, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, zero_add,
            Fin.reduceAdd, Matrix.cons_val, ysym 2 0, ysym 3 0, ysym 4 0, ysym 5 0,
            ysym 2 1, ysym 3 1, ysym 4 1, ysym 5 1, ysym 4 2, ysym 5 2, ysym 4 3, ysym 5 3]
        · linear_combination d0
        · linear_combination d1
        · linear_combination d2
      minor := by
        intro i
        fin_cases i <;>
          simp only [vtx, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, zero_add,
            Fin.reduceAdd, Matrix.cons_val, ysym 4 0, ysym 5 0, ysym 4 1, ysym 5 1]
        · linear_combination k0
        · linear_combination k1
        · linear_combination k2
      ρm := by
        have c1 := comp ![0, 1, 2, 3, 4, 5] (by decide)
        have c2 := comp ![0, 1, 3, 2, 4, 5] (by decide)
        have c3 := comp ![0, 1, 4, 2, 3, 5] (by decide)
        have c4 := comp ![0, 1, 5, 2, 3, 4] (by decide)
        simp only [Matrix.cons_val, ysym 3 2, ysym 4 2] at c1 c2 c3 c4
        have m02 : y 0 1 * (y 0 2 * y 1 2 + y 0 3 * y 1 3)
            = y 4 5 * (y 0 4 * y 0 5 + y 1 4 * y 1 5) := by
          linear_combination c1 + c2 - y 4 5 * d2
        have m01 : y 0 1 * (y 0 2 * y 1 2 + y 0 3 * y 1 3)
            = y 2 3 * (y 2 4 * y 3 4 + y 2 5 * y 3 5) := by
          linear_combination c3 + c4 + y 0 1 * d0
        intro i
        fin_cases i <;>
          simp only [vtx, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, zero_add,
            Fin.reduceAdd, Matrix.cons_val, ysym 4 0, ysym 5 0, ysym 4 1, ysym 5 1]
        · exact m01
        · linear_combination m02 - m01
        · linear_combination -m02
      triS := by
        intro i s
        have h := tri (vtx i s) (vtx (i + 1) 0) (vtx (i + 1) 1)
          (by fin_cases i <;> fin_cases s <;> decide) (by fin_cases i <;> fin_cases s <;> decide)
          (by fin_cases i <;> decide)
        refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_)) <;> ring
      triP := by
        intro i s
        have e : i + 2 + 1 = i := by revert i; decide
        have h := tri (vtx i s) (vtx (i + 2) 0) (vtx (i + 2) 1)
          (by fin_cases i <;> fin_cases s <;> decide) (by fin_cases i <;> fin_cases s <;> decide)
          (by fin_cases i <;> decide)
        simp only [e, ysym _ (vtx i s)]
        refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_)) <;> ring
      tv := by
        intro s t u
        have c : ∀ s t u : Fin 2, Function.Injective
            ![vtx 0 s, vtx 1 t, vtx 2 u, vtx 0 (s + 1), vtx 1 (t + 1), vtx 2 (u + 1)] := by
          decide
        have h := comp _ (c s t u)
        simp only [Matrix.cons_val] at h
        simp only [zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
          ysym (vtx 2 u), ysym (vtx 2 (u + 1))]
        linear_combination h
      tvT := by
        intro s t u
        have c : ∀ s t u : Fin 2, vtx 0 s ≠ vtx 1 t ∧ vtx 0 s ≠ vtx 2 u ∧ vtx 1 t ≠ vtx 2 u := by
          decide
        have h := tri _ _ _ (c s t u).1 (c s t u).2.1 (c s t u).2.2
        simp only [zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
          ysym (vtx 2 u)]
        refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_)) <;> ring }
  refine X.false_of_small small (fun i s t => ?_)
  exact hmin _ _ (by fin_cases i <;> fin_cases s <;> fin_cases t <;> decide)

end GTZSixRows
