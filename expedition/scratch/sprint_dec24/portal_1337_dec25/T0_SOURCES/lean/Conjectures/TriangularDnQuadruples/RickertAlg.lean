import Conjectures.TriangularDnQuadruples.PartialFraction
import Conjectures.TriangularDnQuadruples.Binom
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Padé polynomials for `1, √(1 - x), √(1 + x)`: algebra

Specialisation of `PartialFraction.lean` to the poles `0, -1, 1` with multiplicities
`k + [l = i]`.  For every order `k ≥ 1` and row `i` we define polynomials `ppol k i l`
(`l = 0, 1, 2`, multiplying `1, √(1 - x), √(1 + x)`) of degree at most `k`, compute the
coefficients of the remainder series exactly, prove integrality after multiplying by `8 ^ k`,
and prove that the constant-term determinant is nonzero.
-/

namespace TriangularDnQuadruples

open Polynomial Finset

noncomputable section

/-- The poles `0, -1, 1`. -/
def a3 : Fin 3 → ℝ := ![0, -1, 1]

theorem a3_inj : Function.Injective a3 := by
  intro x y h
  fin_cases x <;> fin_cases y <;> first | rfl | (norm_num [a3] at h)

/-- Multiplicities `k + [l = i]`. -/
def mi (k : ℕ) (i : Fin 3) : Fin 3 → ℕ := fun l => k + if l = i then 1 else 0

theorem sum_mi (k : ℕ) (i : Fin 3) : ∑ l, mi k i l = 3 * k + 1 := by
  fin_cases i <;> simp [mi, Fin.sum_univ_three] <;> ring

theorem one_le_mi {k : ℕ} (hk : 1 ≤ k) (i l : Fin 3) : 1 ≤ mi k i l := by
  simp only [mi]; omega

theorem mi_le (k : ℕ) (i l : Fin 3) : mi k i l ≤ k + 1 := by
  simp only [mi]; split_ifs <;> omega

/-- `g^{(i)}_{l,s}`. -/
def gg (k : ℕ) (i l : Fin 3) (s : ℕ) : ℝ := gco a3 (mi k i) l s

/-- The Padé polynomials. -/
def ppol (k : ℕ) (i l : Fin 3) : ℝ[X] :=
  ∑ t ∈ range (mi k i l),
    C (gg k i l (mi k i l - 1 - t) * bco k t) * X ^ t * (1 + C (a3 l) * X) ^ (k - t)

/-- The remainder series `∑_l p_{il} √(1 + a_l x)`. -/
def Rhat (k : ℕ) (i : Fin 3) : PowerSeries ℝ := ∑ l, (ppol k i l : PowerSeries ℝ) * Sser (a3 l)

theorem bco_mul_choose (k t N : ℕ) (htN : t ≤ N) (htk : t ≤ k) :
    bco k t * Ring.choose (((k - t : ℕ) : ℝ) + 1 / 2) (N - t) = (N.choose t : ℝ) * bco k N := by
  have h := Ring.choose_smul_choose ((k : ℝ) + 1 / 2) htN
  rw [nsmul_eq_mul] at h
  unfold bco
  rw [h]
  congr 2
  push_cast [htk]; ring

theorem coeff_ppol_mul_Sser (k : ℕ) (i l : Fin 3) (N : ℕ) :
    PowerSeries.coeff N ((ppol k i l : PowerSeries ℝ) * Sser (a3 l)) =
      bco k N * ∑ t ∈ range (mi k i l),
        (N.choose t : ℝ) * a3 l ^ (N - t) * gg k i l (mi k i l - 1 - t) := by
  unfold ppol
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, sum_mul, map_sum, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have htk : t ≤ k := by have := mem_range.mp ht; have := mi_le k i l; omega
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  rw [show PowerSeries.C (gg k i l (mi k i l - 1 - t) * bco k t) * PowerSeries.X ^ t *
      ((((1 + C (a3 l) * X) ^ (k - t) : ℝ[X])) : PowerSeries ℝ) * Sser (a3 l) =
      PowerSeries.C (gg k i l (mi k i l - 1 - t) * bco k t) * (PowerSeries.X ^ t *
      (((((1 + C (a3 l) * X) ^ (k - t) : ℝ[X])) : PowerSeries ℝ) * Sser (a3 l))) by ring,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hN
  · rw [coeff_pow_mul_Sser]
    have := bco_mul_choose k t N hN htk
    calc gg k i l (mi k i l - 1 - t) * bco k t * (Ring.choose (((k - t : ℕ) : ℝ) + 1 / 2) (N - t) *
          a3 l ^ (N - t))
        = gg k i l (mi k i l - 1 - t) * (bco k t * Ring.choose (((k - t : ℕ) : ℝ) + 1 / 2)
          (N - t)) * a3 l ^ (N - t) := by ring
      _ = _ := by rw [this]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem coeff_Rhat (k : ℕ) (i : Fin 3) (N : ℕ) :
    PowerSeries.coeff N (Rhat k i) = bco k N * Vco a3 (mi k i) N := by
  unfold Rhat Vco
  rw [map_sum, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [coeff_ppol_mul_Sser]
  rfl

/-! ### The residue sums -/

/-- The series `(1 + X)^(-m₁) (1 - X)^(-m₂)`. -/
def Einv (k : ℕ) (i : Fin 3) : PowerSeries ℝ := invPow 1 (mi k i 1) * Wser 1 (mi k i 2 - 1)

theorem Dcheck_a3 (k : ℕ) (i : Fin 3) :
    Dcheck a3 (mi k i) = (PowerSeries.C 1 + PowerSeries.X) ^ (mi k i 1) *
      (1 - PowerSeries.C 1 * PowerSeries.X) ^ (mi k i 2) := by
  unfold Dcheck
  rw [Fin.prod_univ_three]
  simp [a3, sub_eq_add_neg, add_comm]

theorem Vco_eq (k : ℕ) (hk : 1 ≤ k) (i : Fin 3) :
    PowerSeries.mk (Vco a3 (mi k i)) = PowerSeries.X ^ (3 * k) * Einv k i := by
  have hgen := Vco_gen a3 (mi k i) a3_inj (one_le_mi hk i)
  rw [sum_mi, Nat.add_sub_cancel] at hgen
  have hE : Dcheck a3 (mi k i) * Einv k i = 1 := by
    rw [Dcheck_a3, Einv]
    have h1 := invPow_mul 1 one_ne_zero (mi k i 1)
    have h2 := Wser_mul 1 (mi k i 2 - 1)
    rw [Nat.sub_add_cancel (one_le_mi hk i 2)] at h2
    calc (PowerSeries.C 1 + PowerSeries.X) ^ mi k i 1 * (1 - PowerSeries.C 1 * PowerSeries.X) ^
          mi k i 2 * (invPow 1 (mi k i 1) * Wser 1 (mi k i 2 - 1))
        = (invPow 1 (mi k i 1) * (PowerSeries.C 1 + PowerSeries.X) ^ mi k i 1) *
          (Wser 1 (mi k i 2 - 1) * (1 - PowerSeries.C 1 * PowerSeries.X) ^ mi k i 2) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  calc PowerSeries.mk (Vco a3 (mi k i)) = PowerSeries.mk (Vco a3 (mi k i)) *
        (Dcheck a3 (mi k i) * Einv k i) := by rw [hE, mul_one]
    _ = _ := by rw [← mul_assoc, hgen]

theorem Vco_eq_coeff (k : ℕ) (hk : 1 ≤ k) (i : Fin 3) (N : ℕ) :
    Vco a3 (mi k i) N = if 3 * k ≤ N then PowerSeries.coeff (N - 3 * k) (Einv k i) else 0 := by
  have := congrArg (PowerSeries.coeff N) (Vco_eq k hk i)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul'] at this
  exact this

theorem Wser_one_mul (a b : ℕ) : Wser 1 a * Wser 1 b = Wser 1 (a + b + 1) := by
  have ha := Wser_mul 1 a
  have hb := Wser_mul 1 b
  have hab := Wser_mul 1 (a + b + 1)
  calc Wser 1 a * Wser 1 b = Wser 1 a * Wser 1 b *
        (Wser 1 (a + b + 1) * (1 - PowerSeries.C 1 * PowerSeries.X) ^ (a + b + 1 + 1)) := by
        rw [hab, mul_one]
    _ = (Wser 1 a * (1 - PowerSeries.C 1 * PowerSeries.X) ^ (a + 1)) *
        (Wser 1 b * (1 - PowerSeries.C 1 * PowerSeries.X) ^ (b + 1)) * Wser 1 (a + b + 1) := by
        rw [show a + b + 1 + 1 = (a + 1) + (b + 1) by ring, pow_add]; ring
    _ = _ := by rw [ha, hb, one_mul, one_mul]

theorem abs_coeff_Einv_le (k : ℕ) (hk : 1 ≤ k) (i : Fin 3) (s : ℕ) :
    |PowerSeries.coeff s (Einv k i)| ≤ ((s + 2 * k).choose (2 * k) : ℝ) := by
  have h1 := one_le_mi hk i 1
  have h2 := one_le_mi hk i 2
  have hsum : mi k i 1 + mi k i 2 ≤ 2 * k + 1 := by fin_cases i <;> simp [mi] <;> omega
  have hW := congrArg (PowerSeries.coeff s) (Wser_one_mul (mi k i 1 - 1) (mi k i 2 - 1))
  rw [PowerSeries.coeff_mul] at hW
  unfold Einv
  rw [PowerSeries.coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x ∈ antidiagonal s, |PowerSeries.coeff x.1 (invPow 1 (mi k i 1)) *
        PowerSeries.coeff x.2 (Wser 1 (mi k i 2 - 1))|
      = ∑ x ∈ antidiagonal s, PowerSeries.coeff x.1 (Wser 1 (mi k i 1 - 1)) *
        PowerSeries.coeff x.2 (Wser 1 (mi k i 2 - 1)) := by
        refine sum_congr rfl fun x _ => ?_
        simp only [invPow, Wser, PowerSeries.coeff_mk, one_pow, mul_one, inv_one, abs_mul,
          abs_pow, abs_neg, abs_one, Nat.abs_cast]
        rw [show x.1 + mi k i 1 - 1 = x.1 + (mi k i 1 - 1) by omega, Nat.choose_symm_add]
    _ = PowerSeries.coeff s (Wser 1 (mi k i 1 - 1 + (mi k i 2 - 1) + 1)) := hW
    _ ≤ _ := by
        simp only [Wser, PowerSeries.coeff_mk, one_pow, mul_one]
        have : (s + (mi k i 1 - 1 + (mi k i 2 - 1) + 1)).choose (mi k i 1 - 1 + (mi k i 2 - 1) + 1)
            ≤ (s + 2 * k).choose (2 * k) := by
          rw [← @Nat.choose_symm_add s, ← @Nat.choose_symm_add s]
          exact Nat.choose_le_choose s (by omega)
        exact_mod_cast this

theorem Vco_lt (k : ℕ) (hk : 1 ≤ k) (i : Fin 3) (N : ℕ) (hN : N < 3 * k) :
    Vco a3 (mi k i) N = 0 := by
  rw [Vco_eq_coeff k hk, ite_eq_right (by omega)]

theorem Vco_three_mul (k : ℕ) (hk : 1 ≤ k) (i : Fin 3) : Vco a3 (mi k i) (3 * k) = 1 := by
  rw [Vco_eq_coeff k hk, ite_eq_left le_rfl, Nat.sub_self, Einv]
  simp [invPow, Wser, PowerSeries.coeff_mul]

theorem abs_Vco_le (k : ℕ) (hk : 1 ≤ k) (i : Fin 3) (N : ℕ) (hN : 3 * k ≤ N) :
    |Vco a3 (mi k i) N| ≤ ((N - 3 * k + 2 * k).choose (2 * k) : ℝ) := by
  rw [Vco_eq_coeff k hk, ite_eq_left hN]
  exact abs_coeff_Einv_le k hk i _

/-! ### Explicit coefficients `g` -/

theorem coeff_invPow (c : ℝ) (m s : ℕ) :
    PowerSeries.coeff s (invPow c m) = ((s + m - 1).choose s : ℝ) * (-c⁻¹) ^ s * c⁻¹ ^ m := by
  simp [invPow]

theorem erase0 (f : Fin 3 → PowerSeries ℝ) : ∏ l ∈ univ.erase 0, f l = f 1 * f 2 := by
  rw [show univ.erase (0 : Fin 3) = {1, 2} by decide, prod_pair (by decide)]

theorem erase1 (f : Fin 3 → PowerSeries ℝ) : ∏ l ∈ univ.erase 1, f l = f 0 * f 2 := by
  rw [show univ.erase (1 : Fin 3) = {0, 2} by decide, prod_pair (by decide)]

theorem erase2 (f : Fin 3 → PowerSeries ℝ) : ∏ l ∈ univ.erase 2, f l = f 0 * f 1 := by
  rw [show univ.erase (2 : Fin 3) = {0, 1} by decide, prod_pair (by decide)]

theorem gg0 (k : ℕ) (i : Fin 3) (s : ℕ) :
    gg k i 0 s = PowerSeries.coeff s (invPow 1 (mi k i 1) * invPow (-1) (mi k i 2)) := by
  simp only [gg, gco, gser, erase0]; norm_num [a3]

theorem gg1 (k : ℕ) (i : Fin 3) (s : ℕ) :
    gg k i 1 s = PowerSeries.coeff s (invPow (-1) (mi k i 0) * invPow (-2) (mi k i 2)) := by
  simp only [gg, gco, gser, erase1]; norm_num [a3]

theorem gg2 (k : ℕ) (i : Fin 3) (s : ℕ) :
    gg k i 2 s = PowerSeries.coeff s (invPow 1 (mi k i 0) * invPow 2 (mi k i 1)) := by
  simp only [gg, gco, gser, erase2]; norm_num [a3]

/-- `h(α, β, s) = [w^s] (1 - w)^(-α) (1 - w/2)^(-β)`. -/
def hh (α β s : ℕ) : ℝ := ∑ x ∈ antidiagonal s,
  ((x.1 + α - 1).choose x.1 : ℝ) * ((x.2 + β - 1).choose x.2 : ℝ) * (1 / 2) ^ x.2

theorem gg1_eq (k : ℕ) (i : Fin 3) (s : ℕ) :
    gg k i 1 s = (-1) ^ (mi k i 0) * (-1 / 2) ^ (mi k i 2) * hh (mi k i 0) (mi k i 2) s := by
  rw [gg1, PowerSeries.coeff_mul, hh, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [coeff_invPow, coeff_invPow]
  norm_num
  ring

theorem gg2_eq (k : ℕ) (i : Fin 3) (s : ℕ) :
    gg k i 2 s = (-1) ^ s * (1 / 2) ^ (mi k i 1) * hh (mi k i 0) (mi k i 1) s := by
  rw [gg2, PowerSeries.coeff_mul, hh, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [coeff_invPow, coeff_invPow, ← mem_antidiagonal.mp hx]
  have e : ∀ n : ℕ, (-(1 / 2) : ℝ) ^ n = (-1) ^ n * (1 / 2) ^ n := fun n => by
    rw [← mul_pow]; norm_num
  norm_num
  rw [pow_add, e]
  ring

/-! ### Integrality -/

theorem isInt_gg0 (k : ℕ) (i : Fin 3) (s : ℕ) : IsInt (gg k i 0 s) := by
  rw [gg0, PowerSeries.coeff_mul]
  refine IsInt.sum _ _ fun x _ => ?_
  rw [coeff_invPow, coeff_invPow]
  norm_num
  exact ((IsInt.natCast _).mul (IsInt.neg_one_pow _)).mul
    ((IsInt.natCast _).mul (IsInt.neg_one_pow _))

theorem isInt_gg1 (k : ℕ) (i : Fin 3) (s : ℕ) : IsInt (2 ^ (mi k i 2 + s) * gg k i 1 s) := by
  rw [gg1_eq, hh, mul_sum, mul_sum]
  refine IsInt.sum _ _ fun x hx => ?_
  have : (2 : ℝ) ^ (mi k i 2 + s) * ((-1) ^ mi k i 0 * (-1 / 2) ^ mi k i 2 *
      (((x.1 + mi k i 0 - 1).choose x.1 : ℝ) * ((x.2 + mi k i 2 - 1).choose x.2 : ℝ) *
        (1 / 2) ^ x.2)) =
      (-1) ^ mi k i 0 * (-1) ^ mi k i 2 * 2 ^ x.1 * ((x.1 + mi k i 0 - 1).choose x.1 : ℝ) *
        ((x.2 + mi k i 2 - 1).choose x.2 : ℝ) := by
    rw [← mem_antidiagonal.mp hx, pow_add, pow_add, div_pow, div_pow]
    field_simp; simp
  rw [this]
  exact ((((IsInt.neg_one_pow _).mul (IsInt.neg_one_pow _)).mul ((IsInt.natCast 2).pow _)).mul
    (IsInt.natCast _)).mul (IsInt.natCast _) |> fun h => by simpa using h

theorem isInt_gg2 (k : ℕ) (i : Fin 3) (s : ℕ) : IsInt (2 ^ (mi k i 1 + s) * gg k i 2 s) := by
  rw [gg2_eq, hh, mul_sum, mul_sum]
  refine IsInt.sum _ _ fun x hx => ?_
  have : (2 : ℝ) ^ (mi k i 1 + s) * ((-1) ^ s * (1 / 2) ^ mi k i 1 *
      (((x.1 + mi k i 0 - 1).choose x.1 : ℝ) * ((x.2 + mi k i 1 - 1).choose x.2 : ℝ) *
        (1 / 2) ^ x.2)) =
      (-1) ^ s * 2 ^ x.1 * ((x.1 + mi k i 0 - 1).choose x.1 : ℝ) *
        ((x.2 + mi k i 1 - 1).choose x.2 : ℝ) := by
    rw [← mem_antidiagonal.mp hx, pow_add, pow_add, div_pow, div_pow]
    field_simp; simp
  rw [this]
  exact (((IsInt.neg_one_pow _).mul ((IsInt.natCast 2).pow _)).mul
    (IsInt.natCast _)).mul (IsInt.natCast _) |> fun h => by simpa using h

theorem pow_split (k e w t : ℕ) (h : e + w + 2 * t = 3 * k) :
    (8 : ℝ) ^ k = 2 ^ e * 2 ^ w * 4 ^ t := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul,
    ← pow_add, ← pow_add, h]

theorem isInt_coef0 (k : ℕ) (i : Fin 3) (t : ℕ) (ht : t < mi k i 0) :
    IsInt (8 ^ k * (gg k i 0 (mi k i 0 - 1 - t) * bco k t)) := by
  have hle := mi_le k i 0
  rw [pow_split k (3 * k - 2 * t) 0 t (by omega), pow_zero, mul_one,
    show (2 : ℝ) ^ (3 * k - 2 * t) * 4 ^ t * (gg k i 0 (mi k i 0 - 1 - t) * bco k t) =
      2 ^ (3 * k - 2 * t) * gg k i 0 (mi k i 0 - 1 - t) * (4 ^ t * bco k t) by ring]
  exact (((IsInt.natCast 2).pow _).mul (isInt_gg0 k i _)).mul (isInt_four_pow_bco k t)
    |> fun h => by simpa using h

theorem isInt_coef1 (k : ℕ) (i : Fin 3) (t : ℕ) (ht : t < mi k i 1) :
    IsInt (8 ^ k * (gg k i 1 (mi k i 1 - 1 - t) * bco k t)) := by
  have hexp : mi k i 2 + (mi k i 1 - 1 - t) + 2 * t ≤ 3 * k := by
    fin_cases i <;> simp [mi] at ht ⊢ <;> omega
  rw [pow_split k (3 * k - (mi k i 2 + (mi k i 1 - 1 - t) + 2 * t)) (mi k i 2 + (mi k i 1 - 1 - t))
    t (by omega),
    show (2 : ℝ) ^ (3 * k - (mi k i 2 + (mi k i 1 - 1 - t) + 2 * t)) *
      2 ^ (mi k i 2 + (mi k i 1 - 1 - t)) * 4 ^ t * (gg k i 1 (mi k i 1 - 1 - t) * bco k t) =
      2 ^ (3 * k - (mi k i 2 + (mi k i 1 - 1 - t) + 2 * t)) *
      (2 ^ (mi k i 2 + (mi k i 1 - 1 - t)) * gg k i 1 (mi k i 1 - 1 - t)) *
      (4 ^ t * bco k t) by ring]
  exact (((IsInt.natCast 2).pow _).mul (isInt_gg1 k i _)).mul (isInt_four_pow_bco k t)
    |> fun h => by simpa using h

theorem isInt_coef2 (k : ℕ) (i : Fin 3) (t : ℕ) (ht : t < mi k i 2) :
    IsInt (8 ^ k * (gg k i 2 (mi k i 2 - 1 - t) * bco k t)) := by
  have hexp : mi k i 1 + (mi k i 2 - 1 - t) + 2 * t ≤ 3 * k := by
    fin_cases i <;> simp [mi] at ht ⊢ <;> omega
  rw [pow_split k (3 * k - (mi k i 1 + (mi k i 2 - 1 - t) + 2 * t)) (mi k i 1 + (mi k i 2 - 1 - t))
    t (by omega),
    show (2 : ℝ) ^ (3 * k - (mi k i 1 + (mi k i 2 - 1 - t) + 2 * t)) *
      2 ^ (mi k i 1 + (mi k i 2 - 1 - t)) * 4 ^ t * (gg k i 2 (mi k i 2 - 1 - t) * bco k t) =
      2 ^ (3 * k - (mi k i 1 + (mi k i 2 - 1 - t) + 2 * t)) *
      (2 ^ (mi k i 1 + (mi k i 2 - 1 - t)) * gg k i 2 (mi k i 2 - 1 - t)) *
      (4 ^ t * bco k t) by ring]
  exact (((IsInt.natCast 2).pow _).mul (isInt_gg2 k i _)).mul (isInt_four_pow_bco k t)
    |> fun h => by simpa using h

/-- `8^k g_{l, m_l - 1 - t} b_t` is an integer. -/
theorem isInt_coef (k : ℕ) (i l : Fin 3) (t : ℕ) (ht : t < mi k i l) :
    IsInt (8 ^ k * (gg k i l (mi k i l - 1 - t) * bco k t)) := by
  fin_cases l
  · exact isInt_coef0 k i t ht
  · exact isInt_coef1 k i t ht
  · exact isInt_coef2 k i t ht

/-! ### The constant-term determinant -/

theorem hh_nonneg (α β s : ℕ) : 0 ≤ hh α β s :=
  sum_nonneg fun _ _ => by positivity

theorem hh_pos (α β s : ℕ) (hβ : 1 ≤ β) : 0 < hh α β s := by
  unfold hh
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun x : ℕ × ℕ =>
    ((x.1 + α - 1).choose x.1 : ℝ) * ((x.2 + β - 1).choose x.2 : ℝ) * (1 / 2) ^ x.2)
    (fun _ _ => by positivity) (a := (0, s)) (mem_antidiagonal.mpr (by simp)))
  have : 0 < (s + β - 1).choose s := Nat.choose_pos (by omega)
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  positivity

theorem choose_succ_le_two (j k : ℕ) (hk : 1 ≤ k) (hj : j ≤ k) :
    (j + k).choose j ≤ 2 * (j + k - 1).choose j := by
  have h := Nat.add_one_mul_choose_eq (j + k - 1) (k - 1)
  rw [show j + k - 1 + 1 = j + k by omega, show k - 1 + 1 = k by omega] at h
  have e1 : (j + k).choose j = (j + k).choose k := Nat.choose_symm_add
  have e2 : (j + k - 1).choose j = (j + k - 1).choose (k - 1) := by
    rw [show j + k - 1 = j + (k - 1) by omega]; exact Nat.choose_symm_add
  rw [e1, e2]
  have : (j + k).choose k * k ≤ 2 * (j + k - 1).choose (k - 1) * k := by
    rw [← h]; nlinarith
  exact Nat.le_of_mul_le_mul_right this (by omega)

theorem hh_le (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : hh k (k + 1) s ≤ 2 * hh (k + 1) k s := by
  unfold hh
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hx' := mem_antidiagonal.mp hx
  have c1 : ((x.1 + k - 1).choose x.1 : ℝ) ≤ ((x.1 + (k + 1) - 1).choose x.1 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose _ (by omega)
  have c2 : ((x.2 + (k + 1) - 1).choose x.2 : ℝ) ≤ 2 * ((x.2 + k - 1).choose x.2 : ℝ) := by
    rw [show x.2 + (k + 1) - 1 = x.2 + k by omega]
    exact_mod_cast choose_succ_le_two x.2 k hk (by omega)
  have p1 : (0 : ℝ) ≤ ((x.1 + k - 1).choose x.1 : ℝ) := by positivity
  have p2 : (0 : ℝ) ≤ ((x.2 + (k + 1) - 1).choose x.2 : ℝ) := by positivity
  have p3 : (0 : ℝ) ≤ (1 / 2) ^ x.2 := by positivity
  calc ((x.1 + k - 1).choose x.1 : ℝ) * ((x.2 + (k + 1) - 1).choose x.2 : ℝ) * (1 / 2) ^ x.2
      ≤ ((x.1 + (k + 1) - 1).choose x.1 : ℝ) * (2 * ((x.2 + k - 1).choose x.2 : ℝ)) * (1 / 2) ^ x.2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul c1 c2 p2 (by positivity)) p3
    _ = _ := by ring

/-- Constant term of `p_{il}`. -/
def P0 (k : ℕ) (i l : Fin 3) : ℝ := gg k i l (mi k i l - 1)

theorem eval_zero_ppol (k : ℕ) (hk : 1 ≤ k) (i l : Fin 3) : (ppol k i l).eval 0 = P0 k i l := by
  unfold ppol P0
  rw [eval_finsetSum, sum_eq_single 0]
  · simp [bco_zero]
  · intro t _ ht
    simp [ht]
  · intro h; exact absurd (mem_range.mpr (one_le_mi hk i l)) h

/-- The constant-term determinant. -/
def D0 (k : ℕ) : ℝ :=
  Matrix.det !![1, P0 k 0 1, P0 k 0 2; 1, P0 k 1 1, P0 k 1 2; 1, P0 k 2 1, P0 k 2 2]

theorem D0_ne_zero (k : ℕ) (hk : 1 ≤ k) : D0 k ≠ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  set H1 := (1 / 2 : ℝ) ^ (j + 1) * hh (j + 2) (j + 1) j with hH1
  set H2 := (1 / 2 : ℝ) ^ (j + 1) * hh (j + 1) (j + 1) (j + 1) with hH2
  set H3 := (1 / 2 : ℝ) ^ (j + 2) * hh (j + 1) (j + 2) j with hH3
  have e01 : P0 (j + 1) 0 1 = (-1) ^ (j + 2) * (-1 / 2) ^ (j + 1) * hh (j + 2) (j + 1) j := by
    simp [P0, gg1_eq, mi]
  have e02 : P0 (j + 1) 0 2 = (-1) ^ j * (1 / 2) ^ (j + 1) * hh (j + 2) (j + 1) j := by
    simp [P0, gg2_eq, mi]
  have e11 : P0 (j + 1) 1 1 = (-1) ^ (j + 1) * (-1 / 2) ^ (j + 1) * hh (j + 1) (j + 1) (j + 1) := by
    simp [P0, gg1_eq, mi]
  have e12 : P0 (j + 1) 1 2 = (-1) ^ j * (1 / 2) ^ (j + 2) * hh (j + 1) (j + 2) j := by
    simp [P0, gg2_eq, mi]
  have e21 : P0 (j + 1) 2 1 = (-1) ^ (j + 1) * (-1 / 2) ^ (j + 2) * hh (j + 1) (j + 2) j := by
    simp [P0, gg1_eq, mi]
  have e22 : P0 (j + 1) 2 2 = (-1) ^ (j + 1) * (1 / 2) ^ (j + 1) * hh (j + 1) (j + 1) (j + 1) := by
    simp [P0, gg2_eq, mi]
  have hD : D0 (j + 1) = (-1) ^ (j + 1) * (H2 + H3) * (H2 - H3 + 2 * H1) := by
    unfold D0
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.head_fin_const, Matrix.tail_cons]
    rw [e01, e02, e11, e12, e21, e22, hH1, hH2, hH3]
    have hn : ∀ n : ℕ, (-1 / 2 : ℝ) ^ n = (-1) ^ n * (1 / 2) ^ n := fun n => by
      rw [← mul_pow]; norm_num
    simp only [hn]
    rcases neg_one_pow_eq_or ℝ j with h | h <;>
      simp only [pow_succ, h] <;> ring
  rw [hD]
  have h1 : 0 < H1 := mul_pos (by positivity) (hh_pos _ _ _ (by omega))
  have h2 : 0 < H2 := mul_pos (by positivity) (hh_pos _ _ _ (by omega))
  have h3 : H3 ≤ H1 := by
    rw [hH3, hH1, pow_succ]
    have := hh_le (j + 1) j (by omega) (by omega)
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ (j + 1) := by positivity
    nlinarith
  have h3' : 0 ≤ H3 := mul_nonneg (by positivity) (hh_nonneg _ _ _)
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by linarith)) (by linarith)

end

end TriangularDnQuadruples
