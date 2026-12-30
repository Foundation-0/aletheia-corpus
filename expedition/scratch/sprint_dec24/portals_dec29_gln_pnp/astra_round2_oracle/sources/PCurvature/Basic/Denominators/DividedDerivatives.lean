import PCurvature.Basic.FundamentalMatrix
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section
namespace PCurvatureTheory.Den
open PowerSeries Finset
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

def hasse (m : ℕ) (y : R⟦X⟧) : R⟦X⟧ := .mk fun k => (k + m).choose m * coeff (k + m) y

theorem iterate_eq_hasse (m : ℕ) (y : R⟦X⟧) : (derivative (R := R))^[m] y = m.factorial • hasse m y := by
  ext k
  rw [coeff_iterate_derivative, map_nsmul, Nat.ascFactorial_eq_factorial_mul_choose]
  simp [hasse, mul_assoc]

theorem leibniz {B : Type*} [Ring B] (D : B → B) (N : B →+ B) (h : ∀ a b, N (a * b) = a * N b + D a * b) (a b : B) (n : ℕ) :
    N^[n] (a * b) = ∑ i ∈ antidiagonal n, n.choose i.1 • (D^[i.1] a * N^[i.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => D^[i] a * N^[j] b), Function.iterate_succ_apply', ih, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [map_nsmul, h, smul_add, Function.iterate_succ_apply', Function.iterate_succ_apply',
      Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hi).symm]

theorem pow_dvd_higher (S : Sys R ι) {p : ℕ} (hp : p.Prime) (h : ZeroCurvature S.q S.A p) (n : ℕ) (i j : ι) (k : ℕ) :
    (p : R) ^ (n / p) ∣ (higher S.q S.A n i j).coeff k := by
  obtain ⟨u, hu⟩ := (isUnit_iff_constantCoeff (φ := (S.q : R⟦X⟧)).2 (by simpa using S.unit)).exists_left_inv
  let D (H : Matrix ι ι R⟦X⟧) := H.map (derivative (R := R))
  let N : Matrix ι ι R⟦X⟧ →+ Matrix ι ι R⟦X⟧ := (derivative (R := R)).toAddMonoidHom.mapMatrix +
    .mulRight (u • S.A.map fun a : Polynomial R => (a : R⟦X⟧))
  have hN (H) : N H = D H + H * u • S.A.map fun a : Polynomial R => (a : R⟦X⟧) := rfl
  have eq (n i j) : (higher S.q S.A n i j : R⟦X⟧) = (S.q : R⟦X⟧) ^ n * N^[n] 1 i j := by
    induction n generalizing j with
    | zero => by_cases e : i = j <;> simp [higher, Matrix.one_apply, e]
    | succ n ih =>
      have e1 : (((higher S.q S.A n * S.A) i j : Polynomial R) : R⟦X⟧) =
          (S.q : R⟦X⟧) ^ n * (N^[n] 1 * S.A.map fun a : Polynomial R => (a : R⟦X⟧)) i j := by
        rw [Matrix.mul_apply, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
        simp [ih, Matrix.mul_apply, mul_sum, mul_assoc]
      have e2 : (S.q : R⟦X⟧) * derivative ((S.q : R⟦X⟧) ^ n) = n * derivative (S.q : R⟦X⟧) * (S.q : R⟦X⟧) ^ n := by
        cases n
        · simp
        · simp; ring
      have e3 : ((n : Polynomial R) : R⟦X⟧) = n := map_natCast Polynomial.coeToPowerSeries.ringHom n
      simp only [higher, Function.iterate_succ_apply', hN, D, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, ← derivative_coe, ih, e1, e3, Matrix.mul_smul, Derivation.leibniz]
      linear_combination N^[n] 1 i j * e2 - (S.q : R⟦X⟧) ^ n * (N^[n] 1 * S.A.map fun a : Polynomial R => (a : R⟦X⟧)) i j * hu
  have entries (H : Matrix ι ι R⟦X⟧) (h : ∀ i j, (p : R⟦X⟧) ∣ H i j) : (p : Matrix ι ι R⟦X⟧) ∣ H := by
    choose c hc using h
    exact ⟨.of c, by rw [← nsmul_eq_mul]; exact Matrix.ext fun i j => by rw [hc, Matrix.smul_apply]; simp⟩
  obtain ⟨G, hG⟩ := entries (N^[p] 1) fun i j => by
    choose c hc using h i j
    have : (higher S.q S.A p i j : R⟦X⟧) = p • PowerSeries.mk c := by ext k; rw [map_nsmul]; simp [hc]
    rw [eq, nsmul_eq_mul] at this
    exact ⟨u ^ p * .mk c, by rw [mul_left_comm, ← this, ← mul_assoc, ← mul_pow, hu]; simp⟩
  have step (H) : (p : Matrix ι ι R⟦X⟧) ∣ N^[p] H := by
    rw [← mul_one H, leibniz D N]
    · refine dvd_sum fun ⟨a, b⟩ hab => ?_
      simp only [mem_antidiagonal] at hab
      by_cases ha : a = 0
      · exact ⟨H * G, by simp [ha, show b = p by omega, hG, ← mul_assoc, Nat.cast_comm p H]⟩
      by_cases hb : b = 0
      · suffices (p : Matrix ι ι R⟦X⟧) ∣ D^[p] H by simpa [hb, show a = p by omega]
        have (m : ℕ) (i j : ι) : D^[m] H i j = (derivative (R := R))^[m] (H i j) := by
          induction m with
          | zero => rfl
          | succ m ih => simp only [Function.iterate_succ_apply', ← ih]; rfl
        refine entries _ fun i j => ?_
        rw [this, iterate_eq_hasse, nsmul_eq_mul]
        exact (Nat.cast_dvd_cast (Nat.dvd_factorial hp.pos le_rfl)).mul_right _
      rw [nsmul_eq_mul]
      exact (Nat.cast_dvd_cast (hp.dvd_choose_self ha (by omega))).mul_right _
    · intro a b
      have : D (a * b) = a * D b + D a * b := Matrix.ext fun i j => by simp [D, Matrix.mul_apply, sum_add_distrib, mul_comm]
      rw [hN, hN, this, mul_add, mul_assoc]; abel
  have (m : ℕ) (H : Matrix ι ι R⟦X⟧) : ∃ G, N^[p * m] H = p ^ m • G := by
    induction m generalizing H with
    | zero => exact ⟨H, by simp⟩
    | succ m ih =>
      obtain ⟨G, hG⟩ := step H
      obtain ⟨G', hG'⟩ := ih G
      exact ⟨G', by rw [Nat.mul_succ, Function.iterate_add_apply, hG, ← nsmul_eq_mul, iterate_map_nsmul, hG', pow_succ', mul_smul]⟩
  obtain ⟨G, hG⟩ := this (n / p) (N^[n % p] 1)
  rw [← Function.iterate_add_apply, Nat.div_add_mod] at hG
  rw [← Polynomial.coeff_coe, eq, hG, Matrix.smul_apply, mul_smul_comm, map_nsmul]
  simp

variable {K : Type*} [Field K] [CharZero K]

def divided (S : Sys K ι) (m : ℕ) : Matrix ι ι K⟦X⟧ := .of fun i j => .mk fun k => (higher S.q S.A m i j).coeff k / m.factorial

theorem divided_mul (S : Sys K ι) (m : ℕ) : divided S m * S.fund = (S.q : K⟦X⟧) ^ m • S.fund.map (hasse m) := by
  have e : divided S m = (m.factorial : K)⁻¹ • (higher S.q S.A m).map fun a : Polynomial K => (a : K⟦X⟧) := by
    ext; simp [divided, div_eq_inv_mul]
  rw [e, Matrix.smul_mul, ← S.solves_fund.higher]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.smul_apply, Matrix.map_apply, iterate_eq_hasse, ← Nat.cast_smul_eq_nsmul K, smul_eq_mul, mul_smul_comm]
  exact inv_smul_smul₀ (by simp [Nat.factorial_ne_zero]) _

end PCurvatureTheory.Den
