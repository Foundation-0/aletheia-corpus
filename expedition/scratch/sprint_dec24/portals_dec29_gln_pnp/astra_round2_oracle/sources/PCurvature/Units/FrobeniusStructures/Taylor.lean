import PCurvature.Frobenius.Overconvergent.FixedPoint
import Mathlib.RingTheory.PowerSeries.PiTopology

noncomputable section
namespace PCurvatureTheory.Diag.Lift
open PowerSeries PowerSeries.WithPiTopology Matrix
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {L M N g h E E₁ : Matrix ι ι ℂ_[p]⟦X⟧} {u δ : ℂ_[p]⟦X⟧}

def Hor (M N g : Matrix ι ι ℂ_[p]⟦X⟧) : Prop := g.map (derivative (R := ℂ_[p])) = M * g - g * N

theorem Hor.mul (a : Hor L M g) (b : Hor M N h) : Hor L N (g * h) := by
  rw [Hor, Fund.deriv_mul, a, b]; noncomm_ring

theorem Hor.inv (a : Hor M N g) (e : g * h = 1) : Hor N M h := by
  have e' : h * g = 1 := mul_eq_one_comm.1 e
  have z : (1 : Matrix ι ι ℂ_[p]⟦X⟧).map (derivative (R := ℂ_[p])) = 0 := by simpa using Fund.deriv_const (1 : Matrix ι ι ℂ_[p])
  have d := congr(h * $(Fund.deriv_mul g h))
  rw [e, z, a, mul_add, sub_mul, mul_sub, mul_assoc M, e] at d
  simp only [← mul_assoc, e', one_mul, mul_one, mul_zero] at d
  rw [Hor, ← sub_eq_zero, d]; abel

theorem Hor.unique (a : Hor M 0 g) (b : Hor M 0 h) (e : h.map constantCoeff = 1) : g = h * (g.map constantCoeff).map C := by
  have u : h * h⁻¹ = 1 := mul_nonsing_inv _ (by rw [isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, e]; simp)
  have c : h⁻¹ * g = ((h⁻¹ * g).map constantCoeff).map C := Matrix.ext fun i j =>
    derivative.ext (by simpa [-Matrix.map_mul] using congr($((b.inv u).mul a) i j)) (by simp [-Matrix.map_mul])
  have z : g = h * (h⁻¹ * g) := by rw [← mul_assoc, u, one_mul]
  generalize h⁻¹ * g = k at c z
  rw [z, Matrix.map_mul, e, one_mul, ← c]

variable (T : Sys ℤ_[p] ι)

def conn (u : ℂ_[p]⟦X⟧) : Matrix ι ι ℂ_[p]⟦X⟧ := .of fun i j => derivative u * Ring.inverse (Polynomial.aeval u T.q) * Polynomial.aeval u (T.A i j)

def jet (u : ℂ_[p]⟦X⟧) (n : ℕ) (i j : ι) : ℂ_[p]⟦X⟧ := Ring.inverse (Polynomial.aeval u T.q) ^ n * Polynomial.aeval u (higher T.q T.A n i j)

def dp (δ : ℂ_[p]⟦X⟧) (n : ℕ) : ℂ_[p]⟦X⟧ := (n.factorial : ℚ)⁻¹ • δ ^ n

theorem succ_mul_smul (n : ℕ) (a : ℂ_[p]⟦X⟧) : (((n + 1).factorial : ℚ)⁻¹ • a) * (n + 1) = (n.factorial : ℚ)⁻¹ • a := by
  rw [← Nat.cast_succ, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.factorial_succ]
  congr 1; push_cast; field_simp

theorem derivative_dp (n : ℕ) : derivative (dp δ (n + 1)) = derivative δ * dp δ n := by
  rw [dp, dp, map_rat_smul, derivative_pow, ← succ_mul_smul n, smul_mul_assoc, mul_smul_comm]
  congr 1; push_cast; ring

theorem derivative_aeval (P : Polynomial ℤ_[p]) : derivative (Polynomial.aeval u P) = Polynomial.aeval u P.derivative * derivative u :=
  ((derivative (R := ℂ_[p])).restrictScalars ℤ_[p]).map_aeval P u

theorem derivative_jet (hu : IsUnit (Polynomial.aeval u T.q)) (n i j) :
    derivative (jet T u n i j) = derivative u * jet T u (n + 1) i j - ∑ k, jet T u n i k * conn T u k j := by
  have e := Ring.inverse_mul_cancel _ hu
  simp only [jet, conn, of_apply, Fund.higher_succ_apply, map_add, map_sub, map_mul, map_sum, map_natCast]
  generalize Ring.inverse (Polynomial.aeval u T.q) = w at e ⊢
  have d : derivative (w ^ n) = -n * w ^ (n + 1) * derivative (Polynomial.aeval u T.q) := by
    rw [derivative_pow, derivative.leibniz_of_mul_eq_one e]; cases n <;> simp [-Derivation.map_aeval]; ring
  have s : ∑ k, w ^ n * Polynomial.aeval u (higher T.q T.A n i k) * (derivative u * w * Polynomial.aeval u (T.A k j)) =
      derivative u * w ^ (n + 1) * ∑ k, Polynomial.aeval u (higher T.q T.A n i k) * Polynomial.aeval u (T.A k j) := by
    rw [Finset.mul_sum]; congr! 1; ring
  simp only [Derivation.leibniz, d, s, derivative_aeval, smul_eq_mul]
  linear_combination (-derivative u * w ^ n * Polynomial.aeval u (higher T.q T.A n i j).derivative) * e

theorem hasSum_coe_mul {f : ℂ_[p]⟦X⟧⟦X⟧} {a} (h : HasSum (fun n => coeff n f * δ ^ n) a) (P : Polynomial ℂ_[p]⟦X⟧) :
    HasSum (fun n => coeff n ((P : ℂ_[p]⟦X⟧⟦X⟧) * f) * δ ^ n) (P.eval δ * a) := by
  induction P using Polynomial.induction_on with
  | C c => simpa [mul_assoc] using h.mul_left c
  | add P Q a b => simpa [add_mul] using a.add b
  | monomial m c ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X]
    generalize Polynomial.C c * Polynomial.X ^ m = P at ih ⊢
    rw [← hasSum_nat_add_iff' 1]
    convert ih.mul_left δ using 1
    · ext1 n; simp only [Polynomial.coe_mul, Polynomial.coe_X, mul_assoc, coeff_succ_X_mul]; ring
    · simp [mul_assoc]

theorem horizontal_taylor (hu : IsUnit (Polynomial.aeval u T.q)) (hv : IsUnit (Polynomial.aeval (δ + u) T.q))
    (h0 : ∀ i j, HasSum (fun n => dp δ n * jet T u n i j) (E i j)) (h1 : ∀ i j, HasSum (fun n => dp δ n * jet T u (n + 1) i j) (E₁ i j)) :
    Hor (conn T (δ + u)) (conn T u) E := Matrix.ext fun i j => by
  let S := (T.map (algebraMap ℤ_[p] ℂ_[p]⟦X⟧)).shift u (by simpa [Sys.map] using hu)
  have c (n i j) : coeff n (S.fund i j) = (n.factorial : ℚ)⁻¹ • jet T u n i j := by
    simp only [Sys.fund, S, Sys.shift, Sys.map, higher_taylor, higher_map]; simp [jet]
  have a : Polynomial.aeval (δ + u) T.q * E₁ i j = ∑ k, Polynomial.aeval (δ + u) (T.A i k) * E k j := by
    have l := hasSum_coe_mul (δ := δ) (f := derivative (S.fund i j)) (a := E₁ i j)
      (by convert h1 i j using 2 with n; rw [coeff_derivative, c, succ_mul_smul, dp, smul_mul_assoc, smul_mul_assoc, mul_comm]) S.q
    have r := hasSum_sum (s := .univ) fun k _ => hasSum_coe_mul (δ := δ) (f := S.fund k j) (a := E k j)
      (by convert h0 k j using 2 with n; rw [c, dp, smul_mul_assoc, smul_mul_assoc, mul_comm]) (S.A i k)
    simp only [Sys.solves_iff.1 S.solves_fund, map_sum, Finset.sum_mul] at l
    simpa [S, Sys.shift, Sys.map, Polynomial.taylor_eval] using l.unique r
  have d : HasSum (fun n => derivative (dp δ n * jet T u n i j)) (derivative (E i j)) := (hasSum_iff_hasSum_coeff _).2 fun d => by
    simpa only [coeff_derivative] using ((hasSum_iff_hasSum_coeff _).1 (h0 i j) (d + 1)).mul_right ((d : ℂ_[p]) + 1)
  have s : HasSum (fun n => derivative (dp δ n) * jet T u n i j) (derivative δ * E₁ i j) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [derivative_dp, mul_assoc, show dp δ 0 = 1 by simp [dp]] using (h1 i j).mul_left (derivative δ)
  have b := (s.add (((h1 i j).mul_left (derivative u)).sub (hasSum_sum (s := .univ) fun k _ => (h0 i k).mul_right (conn T u k j)))).unique
    (a₂ := derivative (E i j)) (by
      convert d using 2 with n
      simp only [Derivation.leibniz, derivative_jet T hu, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring)
  have m : (conn T (δ + u) * E) i j = derivative (δ + u) * E₁ i j := by
    simp only [mul_apply, conn, of_apply, mul_assoc, ← Finset.mul_sum, ← a, Ring.inverse_mul_cancel_left _ _ hv]
  rw [map_apply, Matrix.sub_apply, m, ← b, mul_apply, map_add]; ring

end PCurvatureTheory.Diag.Lift
