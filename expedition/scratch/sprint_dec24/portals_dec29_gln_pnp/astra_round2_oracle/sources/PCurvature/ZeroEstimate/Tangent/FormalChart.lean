import PCurvature.Basic.LinearDescent
import PCurvature.ZeroEstimate.Tangent.Laurent
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.Expand

noncomputable section

namespace PCurvatureTheory.Zero.Tangent

open Polynomial
open HahnSeries (single)
open scoped LaurentSeries PowerSeries

variable {F R ι : Type} [Field F] [CharZero F] [CommRing R] [Fintype ι] [DecidableEq ι] {e : ℤ}

theorem exists_root (he : e ≠ 0) (hu : IsUnit (e : R)) : ∃ l : R⟦X⟧ˣ, PowerSeries.constantCoeff l.val = 1 ∧ (l ^ e).val = 1 + PowerSeries.X := by
  have root (u : R⟦X⟧ˣ) (h : PowerSeries.constantCoeff u.val = 1) : ∃ l : R⟦X⟧ˣ, PowerSeries.constantCoeff l.val = 1 ∧ l ^ e.natAbs = u := by
    have hu : IsUnit (e.natAbs : R) := isUnit_of_dvd_unit (by simpa using map_dvd (Int.castRingHom R) (Int.natAbs_dvd.2 (dvd_refl e))) hu
    obtain ⟨l, h1, h2⟩ := HenselianRing.is_henselian (I := Ideal.span {(PowerSeries.X : R⟦X⟧)}) (X ^ e.natAbs - C u.val)
      (monic_X_pow_sub_C _ (by omega)) 1 (by simp [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, h])
      (IsUnit.map _ (by simpa [derivative_X_pow, -Nat.cast_natAbs] using hu.map PowerSeries.C))
    have h2 : PowerSeries.constantCoeff l = 1 := by simpa [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, sub_eq_zero] using h2
    exact ⟨(PowerSeries.isUnit_iff_constantCoeff.2 (h2 ▸ isUnit_one)).unit, h2, Units.ext (by simpa [sub_eq_zero] using h1)⟩
  obtain ⟨u, h⟩ : IsUnit (1 + PowerSeries.X : R⟦X⟧) := by simp [PowerSeries.isUnit_iff_constantCoeff]
  obtain ⟨l, h1, h2⟩ := root u (by simp [h])
  rcases Int.natAbs_eq e with h' | h'
  · exact ⟨l, h1, by rw [h', zpow_natCast, h2, h]⟩
  · refine ⟨l⁻¹, ?_, by rw [h', inv_zpow', neg_neg, zpow_natCast, h2, h]⟩
    simpa only [map_mul, h1, one_mul, map_one] using congr_arg PowerSeries.constantCoeff l.mul_inv

variable [Algebra ℚ R]

def theta (e : ℤ) : R⸨X⸩ →+ R⸨X⸩ := twist (.id R) fun n => algebraMap ℚ R (n / e)

theorem coeff_theta (y : R⸨X⸩) (n : ℤ) : (theta e y).coeff n = algebraMap ℚ R (n / e) * y.coeff n := rfl

theorem theta_single (n : ℤ) (c : R) : theta e (single n c) = single n (algebraMap ℚ R (n / e) * c) := twist_single ..

theorem theta_mul (y z : R⸨X⸩) : theta e (y * z) = y * theta e z + z * theta e y := by
  ext n
  rw [mul_comm z, HahnSeries.coeff_add, theta, (van_order y).coeff_mul ((van_order z).twist _ _),
    ((van_order y).twist _ _).coeff_mul (van_order z), coeff_twist, (van_order y).coeff_mul (van_order z), RingHom.id_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coeff_twist, RingHom.id_apply, Int.cast_sub, sub_div, map_sub]
  ring

theorem theta_loc (he : e ≠ 0) (s : R) (P : R[X]) : theta e (loc s e P) = single e 1 * loc s e (derivative P) := by
  induction P using Polynomial.induction_on with
  | C c => simp [theta_single]
  | add P Q hP hQ => simp only [map_add, hP, hQ, mul_add]
  | monomial n c ih =>
    have : theta e (loc s e X) = single e 1 := by simp [theta_single, he]
    rw [pow_succ, ← mul_assoc, map_mul, theta_mul, ih, this, derivative_mul (g := X), derivative_X, mul_one, map_add, map_mul _ _ X]
    ring

variable {s : R} {q : R[X]} {A : Matrix ι ι R[X]} {ρ : R⸨X⸩} {H : Matrix ι ι R⸨X⸩}

theorem higher_step (he : e ≠ 0) (hρ : ρ * loc s e q = single e 1) (i : ℕ) :
    letI K i := ρ ^ i • (higher q A i).map (loc s e)
    K (i + 1) * H = (K i * H).map (theta e) - i • (K i * H) + K i * (ρ • A.map (loc s e) * H - H.map (theta e)) := by
  have h1 : theta e ρ = ρ - ρ ^ 2 * loc s e (derivative q) := by
    have h := congr_arg (theta e) hρ
    rw [theta_mul, theta_loc he, show theta e (single e (1 : R)) = single e 1 by simp [theta_single, he]] at h
    refine (IsUnit.of_mul_eq_one (a := single e (1 : R)) (single (-e) 1) (by simp)).mul_left_cancel ?_
    linear_combination ρ * h - theta e ρ * hρ
  have h2 : theta e (ρ ^ i) = i * ρ ^ i * (1 - ρ * loc s e (derivative q)) := by
    induction i with
    | zero => simpa using theta_loc he s 1
    | succ i ih => rw [pow_succ, theta_mul, ih, h1]; push_cast; ring
  have h3 : ρ ^ (i + 1) • (higher q A (i + 1)).map (loc s e) = (ρ ^ i • (higher q A i).map (loc s e)).map (theta e) -
      i • ρ ^ i • (higher q A i).map (loc s e) + ρ ^ i • (higher q A i).map (loc s e) * ρ • A.map (loc s e) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul]
    refine Matrix.ext fun a b => ?_
    simp only [higher, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_add, map_sub, map_mul,
      map_natCast, theta_mul, h2, theta_loc he, ← hρ]
    ring
  beta_reduce
  rw [h3, Fund.leibniz_mul _ theta_mul]
  generalize ρ ^ i • (higher q A i).map (loc s e) = K
  generalize ρ • A.map (loc s e) = A'
  simp only [add_mul, sub_mul, mul_sub, mul_assoc, Matrix.smul_mul]
  abel

theorem higher_solution (he : e ≠ 0) (hρ : ρ * loc s e q = single e 1) (hH : ρ • A.map (loc s e) * H = H.map (theta e)) {l : R⟦X⟧ˣ}
    (h0 : PowerSeries.constantCoeff l.val = 1) (hl : (l ^ e).val = 1 + PowerSeries.X) (i : ℕ) :
    ρ ^ i • (higher q A i).map (loc s e) * H = i.factorial • H.map (twist (.id R) fun n => PowerSeries.coeff i (l ^ n).val) := by
  have h1 (n : ℤ) : PowerSeries.derivative (l ^ n).val * l.val = n * (l ^ n).val * PowerSeries.derivative l.val := by
    have (n : ℤ) : PowerSeries.derivative (l ^ (n + 1)).val * l.val = ((n + 1 : ℤ) : R⟦X⟧) * (l ^ (n + 1)).val * PowerSeries.derivative l.val ↔
        PowerSeries.derivative (l ^ n).val * l.val = n * (l ^ n).val * PowerSeries.derivative l.val := by
      simp only [zpow_add_one, Units.val_mul, Derivation.leibniz, smul_eq_mul, Int.cast_add, Int.cast_one]
      exact ⟨fun h => l.isUnit.mul_left_cancel (by linear_combination h), fun h => by linear_combination l.val * h⟩
    induction n with
    | zero => simp
    | succ n ih => exact (this n).2 ih
    | pred n ih => exact (this _).1 (by rwa [sub_add_cancel])
  have h2 (n : ℤ) : (1 + PowerSeries.X) * PowerSeries.derivative (l ^ n).val = PowerSeries.C (algebraMap ℚ R (n / e)) * (l ^ n).val := by
    have h := h1 e
    have hn : PowerSeries.C (algebraMap ℚ R (n / e)) * e = n := by
      simpa using congr_arg (PowerSeries.C.comp (algebraMap ℚ R)) (div_mul_cancel₀ (n : ℚ) (Int.cast_ne_zero.2 he))
    simp only [hl, map_add, Derivation.map_one_eq_zero, PowerSeries.derivative_X] at h
    refine l.isUnit.mul_left_cancel ?_
    linear_combination (1 + PowerSeries.X) * h1 n - PowerSeries.C (algebraMap ℚ R (n / e)) * (l ^ n).val * h -
      (1 + PowerSeries.X) * (l ^ n).val * PowerSeries.derivative l.val * hn
  induction i with
  | zero =>
    have (n : ℤ) : PowerSeries.constantCoeff (l ^ n).val = 1 :=
      congr_arg Units.val (show Units.map (PowerSeries.constantCoeff (R := R)).toMonoidHom (l ^ n) = 1 by
        rw [map_zpow, show Units.map _ l = 1 from Units.ext h0, one_zpow])
    ext a b n
    simp [higher, this]
  | succ i ih =>
    have := higher_step (A := A) (H := H) he hρ i
    beta_reduce at this
    rw [this, ih, hH, sub_self, mul_zero, add_zero]
    ext a b n
    have h := congr_arg (PowerSeries.coeff i) (h2 n)
    have hX (y : R⟦X⟧) : PowerSeries.coeff i (PowerSeries.X * PowerSeries.derivative y) = PowerSeries.coeff i y * i := by
      cases i <;> simp [PowerSeries.coeff_derivative]
    rw [add_mul, one_mul, map_add, hX, PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul] at h
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, HahnSeries.coeff_sub, coeff_theta, HahnSeries.coeff_smul, coeff_twist]
    simp only [nsmul_eq_mul, Nat.factorial_succ, RingHom.id_apply, Nat.cast_mul, Nat.cast_succ]
    linear_combination -(i.factorial * (H a b).coeff n) * h

theorem nearly_logarithmic (he : e ≠ 0) (hρ : ρ * loc s e q = single e 1) {J : Matrix ι ι R⸨X⸩} (hJ : H * J = 1) {I : Ideal R}
    (hE : ∀ a b n, ((ρ • A.map (loc s e) * H - H.map (theta e) : Matrix ι ι R⸨X⸩) a b).coeff n ∈ I) (k : ℕ) :
    ∃ C : ℕ, ∀ i a b, ∀ j < -(C : ℤ), (ρ ^ i * loc s e (higher q A i a b)).coeff j ∈ I ^ k := by
  have mul {I I' : Ideal R} {M N : Matrix ι ι R⸨X⸩} {m n : ℤ} (hM : ∀ a b, ∀ j < m, (M a b).coeff j ∈ I) (hN : Ord n N)
      (h : ∀ a b j, (N a b).coeff j ∈ I') (a b j) (hj : j < m + n) : ((M * N) a b).coeff j ∈ I * I' := by
    rw [Matrix.mul_apply, HahnSeries.coeff_sum]
    refine sum_mem fun c _ => ?_
    rw [(van_order _).coeff_mul (hN c b)]
    exact sum_mem fun i hi => Ideal.mul_mem_mul (hM _ _ _ (by simp at hi; omega)) (h ..)
  obtain ⟨c₁, h₁⟩ := exists_ord H
  obtain ⟨c₂, h₂⟩ := exists_ord J
  obtain ⟨c₃, h₃⟩ := exists_ord (ρ • A.map (loc s e) * H - H.map (theta e))
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    have (i : ℕ) (a b j) (hj : j < -(C + c₁ + c₃ : ℤ)) : ((ρ ^ i • (higher q A i).map (loc s e) * H) a b).coeff j ∈ I ^ (k + 1) := by
      induction i with
      | zero => simp [higher, h₁ a b j (by omega)]
      | succ i ih =>
        have := higher_step (A := A) (H := H) he hρ i
        beta_reduce at this
        rw [this, Matrix.add_apply, Matrix.sub_apply, HahnSeries.coeff_add, HahnSeries.coeff_sub]
        exact add_mem (sub_mem (Ideal.mul_mem_left _ _ ih) (nsmul_mem ih i))
          (mul (M := ρ ^ i • (higher q A i).map (loc s e)) (hC i) h₃ hE a b j (by omega))
    refine ⟨C + c₁ + c₂ + c₃, fun i a b j hj => ?_⟩
    have := mul (I' := ⊤) (this i) h₂ (by simp) a b j (by omega)
    rwa [mul_assoc, hJ, mul_one, Ideal.mul_top] at this

theorem solution_of_puiseux {u : F[X]} {B : Matrix ι ι F[X]} (h : Puiseux u B) : ∃ e > 0, ∃ H : Matrix ι ι F⸨X⸩, H.det ≠ 0 ∧
    ∀ a b, loc 0 e u * theta e (H a b) = ∑ c, loc 0 e (B a c) * H c b := by
  obtain ⟨H, r, hH, h⟩ := PCurvatureTheory.puiseux_iff.1 h
  obtain ⟨m, hm, hr⟩ : ∃ m : ℕ, m ≠ 0 ∧ ∀ b, ∃ n : ℤ, n = r b * m := ⟨∏ b, (r b).den, by simp [Finset.prod_eq_zero_iff], fun b => by
    obtain ⟨n, hn⟩ := Finset.dvd_prod_of_mem (fun b => (r b).den) (Finset.mem_univ b)
    exact ⟨(r b).num * n, by simp [hn, ← mul_assoc]⟩⟩
  choose n hn using hr
  let ψ : F⟦X⟧ →+* F⸨X⸩ := (HahnSeries.ofPowerSeries ℤ F).comp (PowerSeries.expand m hm).toRingHom
  have hψ (y : F⟦X⟧) (j : ℤ) : (ψ y).coeff j = if j < 0 then 0 else if m ∣ j.natAbs then PowerSeries.coeff (j.natAbs / m) y else 0 := by
    simp [ψ, PowerSeries.coeff_coe, PowerSeries.coeff_expand]
  have h1 (P : F[X]) : ψ P = loc 0 m P :=
    RingHom.congr_fun (ringHom_ext (by simp [ψ, PowerSeries.expand_C]) (by simp [ψ]) : ψ.comp coeToPowerSeries.ringHom = loc 0 m) P
  have h2 (y : F⟦X⟧) : theta m (ψ y) = ψ (PowerSeries.X * PowerSeries.derivative y) := by
    ext j
    rw [coeff_theta, hψ, hψ]
    split_ifs with h0 h
    · simp
    · lift j to ℕ using not_lt.1 h0
      obtain ⟨i, rfl⟩ : m ∣ j := h
      rw [Int.natAbs_natCast, Nat.mul_div_cancel_left _ (by omega)]
      cases i <;> simp [PowerSeries.coeff_derivative, hm, mul_comm]
    · simp
  refine ⟨m, by omega, H.map ψ * .diagonal fun b => single (n b) 1, ?_, fun a b => ?_⟩
  · rw [Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    refine mul_ne_zero (fun h => hH (PowerSeries.ext fun i => ?_)) (by simp [Finset.prod_eq_zero_iff])
    have := hψ H.det (m * i : ℕ)
    rw [ite_eq_right (by omega), Int.natAbs_natCast, h] at this
    simpa [hm] using this.symm
  · have h3 : theta m (single (n b) (1 : F)) = ψ (PowerSeries.C (r b : F)) * single (n b) 1 := by
      rw [← Polynomial.coe_C, h1, theta_single, hn]; simp [hm]
    have := congr_arg ψ (h a b)
    simp only [map_mul, map_add, map_sum, h1] at this
    simp only [Matrix.mul_diagonal, Matrix.map_apply, theta_mul, h2, h3, ← mul_assoc, ← Finset.sum_mul, ← this, map_mul]
    ring

def Solved (S : Sys F ι) (s : F) (e : ℤ) : Prop :=
  ∃ H : Matrix ι ι F⸨X⸩, H.det ≠ 0 ∧ ∀ a b, loc s e S.q * theta e (H a b) = single e 1 * ∑ c, loc s e (S.A a c) * H c b

variable {S : Sys F ι}

theorem solved_finite (h : S.Tame) (s : F) : ∃ e > 0, Solved S s e := by
  obtain ⟨e, he, H, h0, h⟩ := solution_of_puiseux (h.2.1 s)
  exact ⟨e, he, H, h0, fun a b => by simpa [loc_taylor, Finset.mul_sum, mul_assoc] using h a b⟩

theorem solved_infinity (h : S.Tame) : ∃ e < 0, Solved S 0 e := by
  obtain ⟨e, he, H, h0, h⟩ := solution_of_puiseux h.2.2
  refine ⟨-e, by omega, H, h0, fun a b => ?_⟩
  let _ : Invertible (single (-e) (1 : F)) := ⟨single e 1, by simp, by simp⟩
  have h1 {P : F[X]} (hP : P.natDegree ≤ S.deg) : loc 0 (-e) P = loc 0 e (reflect S.deg P) * single (-e) 1 ^ S.deg := by
    simp only [loc, map_zero, add_zero]
    exact (eval₂_reflect_mul_pow HahnSeries.C (single (-e) (1 : F)) _ P hP).symm
  have h2 (y : F⸨X⸩) : theta (-e) y = -theta e y := by ext; simp [coeff_theta, div_neg]
  rw [h1 S.natDegree_q_lt.le, h2, mul_right_comm, mul_neg, h, ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have := h1 (P := X * S.A a c) ((natDegree_mul_le_of_le natDegree_X_le le_rfl).trans (by have := S.natDegree_A_lt a c; omega))
  simp only [map_mul, loc_X, map_zero, add_zero, Matrix.map_apply, map_neg] at this ⊢
  linear_combination -H c b * this

end PCurvatureTheory.Zero.Tangent
