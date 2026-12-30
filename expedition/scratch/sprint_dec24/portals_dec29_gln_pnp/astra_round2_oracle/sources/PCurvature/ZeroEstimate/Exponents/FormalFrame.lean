import PCurvature.Basic.FundamentalMatrix
import PCurvature.ZeroEstimate.Exponents.DividedDerivatives
import PCurvature.ZeroEstimate.Exponents.Expansions

noncomputable section
namespace PCurvatureTheory.Zero.Expo
open Polynomial Finset
open HahnSeries (single ofPowerSeries)
open scoped PowerSeries LaurentSeries

variable {R F ι : Type} [CommRing R] [Field F] [CharZero F] [Fintype ι] [DecidableEq ι]

def scale (β : ℤ → R) : R⸨X⸩ →+ R⸨X⸩ :=
  .mk' (fun x => ⟨fun n => β n * x.coeff n, x.isPWO_support.mono fun _ => right_ne_zero_of_mul⟩) fun x y => by ext; simp [mul_add]

@[simp] theorem coeff_scale (β : ℤ → R) (x : R⸨X⸩) (n : ℤ) : (scale β x).coeff n = β n * x.coeff n := rfl

def theta (s : Option R) : R⸨X⸩ →+ R⸨X⸩ := scale fun n => sgn s * n

theorem theta_mul (s : Option R) (x y : R⸨X⸩) : theta s (x * y) = x * theta s y + y * theta s x := by
  have sub (x : R⸨X⸩) : (theta s x).support ⊆ x.support := fun _ => right_ne_zero_of_mul
  ext n
  rw [mul_comm y, HahnSeries.coeff_add, HahnSeries.coeff_mul_right' y.isPWO_support (sub y),
    HahnSeries.coeff_mul_left' x.isPWO_support (sub x), ← sum_add_distrib]
  simp only [theta, coeff_scale, HahnSeries.coeff_mul, Finset.mul_sum]
  refine sum_congr rfl fun a ha => ?_
  obtain rfl : a.1 + a.2 = n := by simp at ha; exact ha.2.2
  push_cast; ring

theorem theta_single (s : Option R) (n : ℤ) (a : R) : theta s (single n a) = single n (sgn s * n * a) := by
  ext k; by_cases h : k = n <;> simp [theta, h]

theorem theta_par (s : Option R) : theta s (germ s (par s)) = germ s (par s) := by
  cases s <;> simp [germ_par, theta_single, sgn]

theorem theta_germ (s : Option R) (f : R[X]) : theta s (germ s f) = germ s (par s) * germ s (derivative f) := by
  have e : theta s (germ s X) = germ s (par s) := by rw [← theta_par]; simp [par, germ_C, theta_single]
  induction f using Polynomial.induction_on with
  | C a => simp [germ_C, theta_single]
  | add f g a b => simp [a, b, mul_add]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, theta_mul, h, e, derivative_mul (g := X)]
    simp only [map_add, map_mul, derivative_X, map_one]; ring

theorem theta_coe (s : Option R) (u : R⟦X⟧) :
    theta s (ofPowerSeries ℤ R u) = sgn s • ofPowerSeries ℤ R (PowerSeries.X * PowerSeries.derivative u) := by
  ext n
  simp only [theta, coeff_scale, HahnSeries.coeff_smul, PowerSeries.coeff_coe]
  obtain (_ | n) | n := n
  · simp
  · simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast, (Int.natCast_nonneg _).not_gt]
    simp [PowerSeries.coeff_derivative]; ring
  · simp

def Column (S : Sys F ι) (s : Option F) (y : ι → F⸨X⸩) (e : F) : Prop :=
  ∀ a, germ s S.q * (theta s (y a) + HahnSeries.C e * y a) = germ s (par s) * ∑ k, germ s (S.A a k) * y k

variable {S : Sys F ι}

theorem exists_frame (tame : S.Tame) (s : Option F) :
    ∃ (H : Matrix ι ι F⟦X⟧) (e : ι → ℚ), H.det ≠ 0 ∧ ∀ b, Column S s (fun a => ofPowerSeries ℤ F (H a b)) (e b) := by
  have rat (e : ℚ) : ofPowerSeries ℤ F (algebraMap ℚ F⟦X⟧ e) = HahnSeries.C (e : F) := by
    rw [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]; rfl
  cases s with
  | none =>
    obtain ⟨H, e, det, h⟩ := tame.2.2
    refine ⟨H, -e, det, fun b a => ?_⟩
    have le (k) : (X * S.A a k).natDegree ≤ S.deg := natDegree_mul_le.trans (by have := S.natDegree_A_lt a k; simp; omega)
    have h := congr(ofPowerSeries ℤ F ($h a b))
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal] at h
    simp only [Matrix.mul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_add, map_sum, rat, Polynomial.coe_neg, map_neg,
      germ_none S.natDegree_q_lt.le, germ_none (le _), neg_mul, mul_assoc, sum_neg_distrib, ← Finset.mul_sum] at h
    apply mul_left_cancel₀ (a := single (S.deg : ℤ) (1 : F)) (by simp)
    simp only [theta_coe, sgn, Option.elim, par, Option.getD, map_zero, sub_zero, Pi.neg_apply, Rat.cast_neg, map_neg, map_mul]
    linear_combination -h
  | some s =>
    obtain ⟨H, e, det, h⟩ := tame.2.1 s
    refine ⟨H, e, det, fun b a => ?_⟩
    have h := congr(ofPowerSeries ℤ F ($h a b))
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal] at h
    simp only [Matrix.mul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_add, map_sum, rat, Polynomial.coe_mul, coe_X,
      germ_some, mul_assoc, ← Finset.mul_sum, theta_coe, germ_par, sgn, Option.elim, HahnSeries.ofPowerSeries_X] at h ⊢
    linear_combination h

def step (S : Sys F ι) (i : ℕ) : Matrix ι ι F[X] := (i.factorial : F)⁻¹ • higher S.q S.A i

theorem step_succ (S : Sys F ι) (i : ℕ) (a b : ι) : (i + 1) * step S (i + 1) a b =
    S.q * derivative (step S i a b) - i * derivative S.q * step S i a b + ∑ k, step S i a k * S.A k b := by
  have : (i + 1 : F[X]) * C ((i + 1).factorial : F)⁻¹ = C (i.factorial : F)⁻¹ := by
    rw [← Nat.cast_succ, ← C_eq_natCast, ← C_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_inv_cancel_left₀ (by norm_cast)]
  simp only [step, Matrix.smul_apply, smul_eq_C_mul, derivative_C_mul]
  rw [← mul_assoc, this, Fund.higher_succ_apply]
  simp only [mul_assoc, ← Finset.mul_sum]; ring

theorem divided_succ (S : Sys F ι) (i : ℕ) (h : ι → F[X]) (b : ι) : (i + 1) * divided S.q (step S) (i + 1) h b =
    S.q * derivative (divided S.q (step S) i h b) - i * derivative S.q * divided S.q (step S) i h b +
      ∑ k, divided S.q (step S) i h k * S.A k b := by
  have split (f : ℕ × ℕ → F[X]) : (i + 1) * ∑ k ∈ antidiagonal (i + 1), f k =
      ∑ k ∈ antidiagonal i, ((k.1 + 1) * f (k.1 + 1, k.2) + (k.2 + 1) * f (k.1, k.2 + 1)) := by
    trans ∑ k ∈ antidiagonal (i + 1), (k.1 * f k + k.2 * f k)
    · rw [Finset.mul_sum]
      exact sum_congr rfl fun k hk => by rw [← add_mul]; norm_cast; rw [show k.1 + k.2 = i + 1 by simpa using hk]
    · rw [sum_add_distrib, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']; simp [sum_add_distrib]
  simp only [divided_apply, split]
  simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm (s := univ), ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun ⟨k, l⟩ hk => ?_
  obtain rfl : k + l = i := by simpa using hk
  rw [sum_comm, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have e1 : derivative (hasseDeriv k (h a)) = (k + 1) * hasseDeriv (k + 1) (h a) := by
    simpa [add_comm 1 k, add_mul] using congr($(hasseDeriv_comp 1 k) (h a))
  have e2 := Fund.leibniz_pow derivative (fun a b : F[X] => by rw [derivative_mul]; ring) S.q k
  simp only [mul_assoc, ← Finset.mul_sum, derivative_mul, e1, Nat.cast_add]
  linear_combination S.q ^ k * hasseDeriv k (h a) * step_succ S l a b - hasseDeriv k (h a) * step S l a b * e2

theorem Column.divided {s : Option F} {y : ι → F⸨X⸩} {e : F} (H : Column S s y e) (h : ι → F[X]) (i : ℕ) :
    ∑ a, germ s (par s ^ i * divided S.q (step S) i h a) * y a =
      germ s (S.q ^ i) * scale (fun n => (descPochhammer F i).eval (sgn s * n + e) / i.factorial) (∑ a, germ s (h a) * y a) := by
  let Φ (i : ℕ) := ∑ a, germ s (Expo.divided S.q (step S) i h a) * y a
  let Ψ (i : ℕ) := scale (fun n => (descPochhammer F i).eval (sgn s * n + e) / i.factorial) (∑ a, germ s (h a) * y a)
  simp only [map_mul, map_pow, mul_assoc, ← Finset.mul_sum]
  change _ * Φ i = _ * Ψ i
  induction i with
  | zero => ext n; simp [Φ, Ψ, Expo.divided, step, higher]
  | succ i ih =>
    have a : (i + 1 : F⸨X⸩) * germ s (par s) * Φ (i + 1) =
        germ s S.q * theta s (Φ i) + (germ s S.q * HahnSeries.C e - (i : F⸨X⸩) * theta s (germ s S.q)) * Φ i := by
      have a := sum_congr rfl fun b (_ : b ∈ univ) => congr(germ s (par s) * germ s ($(divided_succ S i h b)) * y b)
      simp only [map_add, map_sum, mul_add, add_mul, sum_add_distrib, Finset.mul_sum, Finset.sum_mul] at a
      rw [sum_comm] at a
      rw [← sub_eq_zero] at a ⊢
      simp only [Φ, map_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib] at a ⊢
      refine (sum_congr rfl fun b _ => ?_).trans a
      simp only [map_mul, map_sub, map_natCast, map_one, theta_mul, theta_germ, mul_assoc, ← Finset.mul_sum]
      linear_combination -germ s (Expo.divided S.q (step S) i h b) * H b
    have b : HahnSeries.C (i + 1 : F) * Ψ (i + 1) = theta s (Ψ i) + HahnSeries.C (e - i) * Ψ i := by
      ext n
      simp only [HahnSeries.C_apply, HahnSeries.coeff_add, HahnSeries.coeff_single_zero_mul, Ψ, theta, coeff_scale,
        descPochhammer_succ_eval, Nat.factorial_succ]
      have := Nat.cast_add_one_ne_zero (R := F) i
      push_cast; field_simp; ring
    apply mul_left_cancel₀ (HahnSeries.C_ne_zero (Nat.cast_add_one_ne_zero (R := F) i))
    have c := congrArg (theta s) ih
    have d : theta s (germ s (par s) ^ i) = i * germ s (par s) ^ i := by
      apply mul_left_cancel₀ (a := germ s (par s)) (by simp [germ_par])
      rw [Fund.leibniz_pow _ (theta_mul s), theta_par, mul_comm]
    simp only [theta_mul, d, map_add, map_sub, map_natCast, map_one] at b c ⊢
    linear_combination germ s (par s) ^ i * a - germ s S.q ^ (i + 1) * b + germ s S.q * c +
      (germ s S.q * (HahnSeries.C e - i) - i * theta s (germ s S.q)) * ih + Ψ i * Fund.leibniz_pow _ (theta_mul s) (germ s S.q) i

end PCurvatureTheory.Zero.Expo
