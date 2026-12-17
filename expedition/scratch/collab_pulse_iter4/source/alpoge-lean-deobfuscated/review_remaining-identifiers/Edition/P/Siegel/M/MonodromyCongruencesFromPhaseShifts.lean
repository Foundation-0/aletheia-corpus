/- Reading edition
Derives integrality of exponents from exponential asymptotics under shifts, checks
symplectic congruence conditions modulo odd primes, and assembles these to prove a
unipotent monodromy congruence statement.
-/

import P.Siegel.A.AlgebraicityAndIntegralityOfThetaValues

set_option autoImplicit false
noncomputable section
namespace Siegel2.FrobeniusInputs
open Matrix Complex Siegel2.CongruenceAndGaloisLifting
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open Siegel2.uniformHeightOrSubspace Filter Topology
open Siegel2.AnalyticUniformization (upperHalf)

theorem ex_add (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, ex, ex, mul_add, exp_add]
theorem exists_int_of_ex_eq_one2 {x : ℚ} (h : ex x = 1) : ∃ n : ℤ, x = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  rw [mul_comm] at hn
  exact ⟨n, by exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero hn⟩
theorem exp_asymptotic_shift_integrality {f : ℂ → ℂ} {ρ w : ℚ} {T : ℕ} (h : hasExpAsymptotic f ρ) (e : ∀ u ∈ upperHalf, f u = ex w * f (u + T)) :
    ∃ n : ℤ, ρ * T + w = n := by
  obtain ⟨c, c0, hc⟩ := h
  have : (comap im atTop).NeBot := atTop_neBot.comap_of_surj im_surjective
  have t : Tendsto (fun u : ℂ => u + T) (comap im atTop) (comap im atTop) :=
    tendsto_comap_iff.2 (tendsto_comap.congr fun u => by simp)
  have := tendsto_nhds_unique (((hc.comp t).const_mul (ex (ρ * T + w : ℚ))).congr' (by
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))] with u hu
    have a := ex_ne_zero (ρ * u)
    have b := ex_ne_zero (ρ * T)
    rw [e u hu, Function.comp, mul_add]
    push_cast
    rw [ex_add, ex_add]
    field_simp)) hc
  exact exists_int_of_ex_eq_one2 ((mul_eq_right₀ c0).1 this)
theorem divides_of_symplectic_form_divides {l : ℕ} (lp : l.Prime) (hNotDvdTwo : ¬ l ∣ 2) {X : MatrixFamily g ℤ} (s : placeDividesInt l (Xᵀ * J (Fin g) ℤ + J (Fin g) ℤ * X))
    (h : ∀ a, (l : ℤ) ∣ toFamily2 (X *ᵥ a) a) : placeDividesInt l X := by
  have hAlternatingDiffDvd : ∀ a b, (l : ℤ) ∣ toFamily2 (X *ᵥ a) b - toFamily2 (X *ᵥ b) a := fun a b => by
    have : toFamily2 (X *ᵥ a) b - toFamily2 (X *ᵥ b) a = a ⬝ᵥ (Xᵀ * J (Fin g) ℤ + J (Fin g) ℤ * X) *ᵥ b := by
      rw [ValuationGaloisDescent.pairing_antisymm a, sub_neg_eq_add, toFamily2, toFamily2, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec a Xᵀ, vecMul_transpose]
    rw [this]
    exact Finset.dvd_sum (s := Finset.univ) fun i _ =>
      (Finset.dvd_sum (s := Finset.univ) fun j _ => (s i j).mul_right (b j)).mul_left (a i)
  intro i j
  have := ValuationGaloisDescent.dvd_of_dvd_symplectic_pairing (l := l) (d := X *ᵥ Pi.single j 1) (fun n => by
    have k := dvd_add (dvd_sub (dvd_sub (h (Pi.single j 1 + n)) (h n)) (h (Pi.single j 1))) (hAlternatingDiffDvd (Pi.single j 1) n)
    rw [ValuationGaloisDescent.pairing_antisymm, dvd_neg]
    refine ((Nat.prime_iff_prime_int.1 lp).dvd_or_dvd (a := 2) ?_).resolve_left fun e => hNotDvdTwo (by exact_mod_cast e)
    convert k using 1
    simp only [mulVec_add, ValuationGaloisDescent.pairing_add_left4, ValuationGaloisDescent.pairing_add_right2]
    ring) i
  simpa using this

theorem unipotent_monodromy_congruence (ac : BoundedThetaActionMatrices) (sys : AdaptedProfileScheme) : UnipotentMonodromyCongruence := by
  intro g M lv c₀ τ z R e l s₀ N s lp lt e0 hR slotLabels sq sk hu az hAuxCondition h
  obtain ⟨𝒯, ⟨M0, ⟨q, hq⟩, -⟩, -⟩ := lv.2.1
  have hLPos := lp.pos
  have hLNotDvdM : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd M0 e; omega
  have hNotDvdTwo : ¬ l ∣ 2 := fun e => hLNotDvdM (e.trans ⟨2 * q, by omega⟩)
  have hIntPrime := Nat.prime_iff_prime_int.1 lp
  obtain ⟨-, κ, hκ⟩ := ac g M lv c₀ R hR slotLabels
  obtain ⟨m, hm⟩ := exp_asymptotic_shift_integrality (w := 0) az fun u a => by rw [(hu u a).2.2.2, ← Int.cast_zero, Rat.cast_intCast, ex_intCast, one_mul]
  obtain ⟨ν, hν⟩ : ∃ ν, R.1 = 1 + ν := ⟨R.1 - 1, by abel⟩
  rw [hν, add_sub_cancel_left] at sq sk ⊢
  have up : ∀ n : ℕ, ∀ u ∈ upperHalf, u + n ∈ upperHalf := fun n u a => by
    change 0 < (u + n).im
    rw [add_im, natCast_im, add_zero]; exact a
  have it : ∀ (n : ℕ) x, ∀ u ∈ upperHalf, modular_uniform_below_budget l c₀ (τ u) x =
      (ex (1 / (8 * M ^ 2)) ^ κ) ^ n * modular_uniform_below_budget l c₀ (τ (u + (n * e : ℕ))) (x + (n : ℤ) • ν *ᵥ x) := fun n x u a => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨b1, b2, hUpCondition, -⟩ := hu _ (up (n * e) u a)
      rw [ih, ((hκ _ b1 b2).2.2 l hLPos).1, ← hUpCondition, ← mul_assoc, ← pow_succ, hν]
      congr 2
      · congr 1; push_cast; ring
      · rw [add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, sq, zero_mulVec]
        push_cast; module
  have hExPowEqOne : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    exact_mod_cast (isPrimitiveRoot_ex_inv (show 0 < 8 * M ^ 2 by positivity)).pow_eq_one
  refine ⟨-2 * m, divides_of_symplectic_form_divides lp hNotDvdTwo (fun i j => ?_) fun a => ?_⟩
  · rw [show (s • ν - (-2 * m) • N)ᵀ * J (Fin g) ℤ + J (Fin g) ℤ * (s • ν - (-2 * m) • N) =
      s • (νᵀ * J (Fin g) ℤ + J (Fin g) ℤ * ν) + (2 * m) • (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) by
        simp only [transpose_sub, transpose_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module,
      show νᵀ * J (Fin g) ℤ + J (Fin g) ℤ * ν = 0 from sk, smul_zero, zero_add]
    exact (hAuxCondition i j).mul_left _
  obtain ⟨η, D, k, ρ, hRhoCondition, hDPos4, e1, b, t, ht, e2⟩ := h a
  generalize hx : (4 : ℤ) • a + (2 * l : ℤ) • η = x at hDPos4
  have l1 : (l : ℂ) ≠ 0 := by exact_mod_cast hLPos.ne'
  obtain ⟨c, hc⟩ := exp_asymptotic_shift_integrality (w := (4 * q ^ 2 * toFamily2 (ν *ᵥ x) x : ℤ) / l) (T := 8 * M ^ 2 * l * e) hDPos4 fun u a => by
    obtain ⟨b1, b2, -⟩ := hu _ (up (8 * M ^ 2 * l * e) u a)
    rw [it (8 * M ^ 2 * l) x u a, pow_right_comm, pow_mul, hExPowEqOne, one_pow, one_pow, one_mul,
      show ((8 * M ^ 2 * l : ℕ) : ℤ) • ν *ᵥ x = (4 * (2 * l) : ℤ) • ((M : ℤ) ^ 2) • ν *ᵥ x by push_cast; module,
      ValuationGaloisDescent.apply_add_four_mul_smul (theta_scheme_and_arithmetic sys hLPos b1 b2).1, ValuationGaloisDescent.pairing_smul_left4, intToComplex]
    congr 2
    rw [hq]; push_cast; field_simp; ring
  have hScaledKEq : 8 * M ^ 2 * m * l ^ 2 * k = D * (l * c - 4 * q ^ 2 * toFamily2 (ν *ᵥ x) x) := by
    have l1 : (l : ℚ) ≠ 0 := by positivity
    field_simp at hc
    rw [← Int.cast_inj (α := ℚ)]
    push_cast at hc ⊢
    linear_combination D * hc - 8 * M ^ 2 * l ^ 2 * e * e1 - 8 * M ^ 2 * l ^ 2 * k * hm
  have hScaledQuadraticEq : t * s * (l * c - 4 * q ^ 2 * toFamily2 (ν *ᵥ x) x) = 8 * M ^ 2 * m * (t * toFamily2 (N *ᵥ a) a + l * b) :=
    mul_left_cancel₀ (show (D : ℤ) ≠ 0 by positivity) (by linear_combination 8 * M ^ 2 * m * e2 - t * s * hScaledKEq)
  have hLDividesScaledForm : (l : ℤ) ∣ t * ((2 * M) ^ 2 * toFamily2 ((s • ν - (-2 * m) • N) *ᵥ a) a) := by
    refine ⟨t * s * c - 8 * M ^ 2 * m * b - t * s * 4 * q ^ 2 *
      (8 * toFamily2 (ν *ᵥ a) η + 8 * toFamily2 (ν *ᵥ η) a + 4 * l * toFamily2 (ν *ᵥ η) η), ?_⟩
    rw [← hx] at hScaledQuadraticEq
    simp only [sub_mulVec, smul_mulVec, mulVec_add, mulVec_smul, ValuationGaloisDescent.pairing_add_left4, ValuationGaloisDescent.pairing_add_right2, ValuationGaloisDescent.pairing_smul_left4, ValuationGaloisDescent.pairing_smul_right4,
      ValuationGaloisDescent.pairing_sub_left, hq] at hScaledQuadraticEq ⊢
    push_cast at hScaledQuadraticEq ⊢
    linear_combination -hScaledQuadraticEq
  exact (hIntPrime.dvd_or_dvd ((hIntPrime.dvd_or_dvd hLDividesScaledForm).resolve_left ht)).resolve_left fun d =>
    lp.not_dvd_mul hNotDvdTwo hLNotDvdM (by exact_mod_cast hIntPrime.dvd_of_dvd_pow d)

end Siegel2.FrobeniusInputs
