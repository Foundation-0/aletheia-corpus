import AbcConjecture.NumberFields.CurveHeightBound.AffineAlgebraStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial

section
variable {K : Type} [Field K]

private theorem coeff_innerDerivative₂ (u : K[X][X]) (n : ℕ) : (dt u).coeff n = derivative (u.coeff n) := by
  classical
  simp only [dt, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    rw [h, derivative_zero]

private theorem deriv_t_add (u v : K[X][X]) : dt (u + v) = dt u + dt v :=
  Polynomial.ext fun n => by simp only [coeff_innerDerivative₂, coeff_add, derivative_add]

private theorem innerDerivative_sub (u v : K[X][X]) : dt (u - v) = dt u - dt v :=
  Polynomial.ext fun n => by simp only [coeff_innerDerivative₂, coeff_sub, derivative_sub]

private theorem derivT_mul_leibniz (u v : K[X][X]) : dt (u * v) = dt u * v + u * dt v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, coeff_innerDerivative₂, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

private theorem d0_add (G u v : K[X][X]) : d0 G (u + v) = d0 G u + d0 G v := by
  simp only [d0, deriv_t_add, derivative_add]; ring

private theorem d0_sub (G u v : K[X][X]) : d0 G (u - v) = d0 G u - d0 G v := by
  simp only [d0, innerDerivative_sub, derivative_sub]; ring

private theorem d0_mul (G u v : K[X][X]) : d0 G (u * v) = d0 G u * v + u * d0 G v := by
  simp only [d0, derivT_mul_leibniz, derivative_mul]; ring

private theorem d0_self (G : K[X][X]) : d0 G G = 0 := by
  simp only [d0]; ring

private theorem d0_pow_succ (G u : K[X][X]) (n : ℕ) :
    d0 G (u ^ (n + 1)) = ((n : K[X][X]) + 1) * u ^ n * d0 G u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, d0_mul, ih]; push_cast; ring

private theorem d0_pow_char (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) : d0 G (u ^ p) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  have hp : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
  rw [hn] at hp
  push_cast at hp
  rw [hn, d0_pow_succ, hp, zero_mul, zero_mul]

private theorem dvd_d0 {G x : K[X][X]} (h : G ∣ x) : G ∣ d0 G x := by
  obtain ⟨y, rfl⟩ := h
  rw [d0_mul, d0_self, zero_mul, zero_add]
  exact dvd_mul_right G _

theorem rep_d0 : RepDerivation := by
  intro K _ p _ _ a N G b c Δ h
  have hCp : d0 G (C (Δ ^ p)) = 0 := by rw [map_pow]; exact d0_pow_char p G _
  have hbp : d0 G (b ^ p) = 0 := d0_pow_char p G b
  have hgp : d0 G (dt G ^ p) = 0 := d0_pow_char p G (dt G)
  have hc : d0 G c = derivative G * dt G ^ p * tp p - dt G * derivative G ^ p * X ^ (p - 1) := by
    simp only [d0, h.cs, h.ct]; ring
  have hF : G ∣ C (Δ ^ p) - b ^ p * derivative G ^ p := by
    have e : C (Δ ^ p) - b ^ p * derivative G ^ p = (C Δ - b * derivative G) ^ p := by
      rw [sub_pow_char, mul_pow, map_pow]
    rw [e]
    exact dvd_pow h.hb (Fact.out : p.Prime).ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro q qs qt R R' ⟨hA, hB⟩
    constructor
    · have h1 := dvd_d0 hA
      have e1 : d0 G (C (Δ ^ p) * q - b ^ p * c * qs - R) =
          C (Δ ^ p) * d0 G q - b ^ p * (d0 G c * qs + c * d0 G qs) - d0 G R := by
        simp only [d0_sub, d0_mul, hCp, hbp]; ring
      have key : C (Δ ^ p) * (d0 G q - derivative G * tp p * qt + dt G * X ^ (p - 1) * qs) -
          b ^ p * c * d0 G qs - (d0 G R - derivative G * tp p * R') =
          d0 G (C (Δ ^ p) * q - b ^ p * c * qs - R) -
            derivative G * tp p * (C (Δ ^ p) * qt - b ^ p * dt G ^ p * qs - R') +
            dt G * X ^ (p - 1) * qs * (C (Δ ^ p) - b ^ p * derivative G ^ p) := by
        rw [e1, hc]; ring
      rw [key]
      exact dvd_add (dvd_sub h1 (dvd_mul_of_dvd_right hB _)) (dvd_mul_of_dvd_right hF _)
    · have h2 := dvd_d0 hB
      have e2 : d0 G (C (Δ ^ p) * qt - b ^ p * dt G ^ p * qs - R') =
          C (Δ ^ p) * d0 G qt - b ^ p * dt G ^ p * d0 G qs - d0 G R' := by
        simp only [d0_sub, d0_mul, hCp, hbp, hgp]; ring
      rwa [e2] at h2
  · rintro w q qs qt R R' ⟨hA, hB⟩
    constructor
    · convert dvd_mul_of_dvd_right hA w using 1; ring
    · convert dvd_mul_of_dvd_right hB w using 1; ring
  · rintro q qs qt R R' q₂ qs₂ qt₂ R₂ R₂' ⟨hA, hB⟩ ⟨hA₂, hB₂⟩
    constructor
    · convert dvd_add hA hA₂ using 1; ring
    · convert dvd_add hB hB₂ using 1; ring
  · constructor <;> simp

end

end AbcNumberFields.D
