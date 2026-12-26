/- Reading edition
Extends a genus g period matrix by a vector z and scalar w, expands the theta series in q
= e^{-πl}, and extracts its constant coefficient as a twisted genus g theta sum.
-/

import P.SpecialSubvarieties.T.ThetaParametrizationAndCountingInputs
import P.AdditionalResults.E.ExponentialGrowthLatticeThetaSeries
import P.AdditionalResults.C.CharacteristicReductionBySums
import P.AdditionalResults.H.HermiteMomentGrowthBounds

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.C.LocalIntegrality2
open Siegel2 Matrix Complex Siegel2.GaloisActionOnDomainPoints GrowthBounds.P
open Siegel2.AnalyticUniformization (Point3 sym heightSubmodule)
open GrowthBounds.P.M (ofRealVec shiftedLattice quadraticExponentFunctional apply2 lattice_theta_sum_eq twistedKillingForm)
open Fin (last)
variable {g : ℕ}

def hCount5 {α : Type} (n : Fin g → α) (k : α) : Fin (g + 1) → α := Fin.snoc (α := fun _ => α) n k
theorem snocVec_last {α : Type} (n : Fin g → α) (k : α) : hCount5 n k (last g) = k := Fin.snoc_last ..
theorem snocVec_castSucc {α : Type} (n : Fin g → α) (k : α) (i : Fin g) : hCount5 n k i.castSucc = n i := Fin.snoc_castSucc ..

theorem quadForm_extend_eq (exists_int_lift_of_reduction : BoundedResidueBasisDegree) (τ : Point3 g) (z : sameValueAt g) (w : ℂ) (u : sameValueAt (g + 1)) : u ⬝ᵥ sym (ignoreExtra τ z w) *ᵥ u =
    (fun i => u i.castSucc) ⬝ᵥ sym τ *ᵥ (fun i => u i.castSucc) + 2 * u (last g) * ((fun i => u i.castSucc) ⬝ᵥ z) +
      u (last g) ^ 2 * w := by
  obtain ⟨e1, e2⟩ := (exists_int_lift_of_reduction g τ z w 0).1
  have hFactorLast : ∑ i, u i.castSucc * (z i * u (last g)) = u (last g) * ∑ i, u i.castSucc * z i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hSumMulComm : ∑ i, z i * u i.castSucc = ∑ i, u i.castSucc * z i := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, e1, e2, mul_add, Finset.sum_add_distrib]
  rw [hFactorLast, hSumMulComm]; ring

theorem scaledTheta_shift_char (Λ : ℕ) (a : Fin g → ℝ) {b b' : Fin g → ℝ} {w : sameValueAt g}
    (h : ∀ j, 2 * Real.pi * I * b' j = 2 * Real.pi * I * b j + w j) (F : sameValueAt g → ℂ) (v : Point3 g) :
    scaleChain Λ a b' F v = scaleChain Λ a b (fun u => F u * expDot w u) v := by
  rw [lattice_theta_sum_eq, lattice_theta_sum_eq]
  refine tsum_congr fun n => ?_
  generalize ofRealVec (shiftedLattice Λ a n) = u
  rw [mul_assoc (F u) (expDot w u), expDot, ex, ex, ← exp_add]
  congr 3
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by linear_combination u j * h j

def lastSquareDifferenceExponent (Λ : ℕ) (k : ℤ) (n : Fin (g + 1) → ℤ) : ℕ := ((Λ : ℤ) ^ 2 * (n (last g) ^ 2 - k ^ 2)).toNat
def shiftedThetaSeries (Λ : ℕ) (A B : Fin (g + 1) → ℝ) (G : sameValueAt (g + 1) → ℂ) (k : ℤ) (p : Point3 (g + 1) × ℂ) : ℂ :=
  ∑' n, G (ofRealVec (shiftedLattice Λ A n)) * ex (ofRealVec (shiftedLattice Λ A n) ⬝ᵥ ofRealVec B) * exp (quadraticExponentFunctional (ofRealVec (shiftedLattice Λ A n)) p.1) * p.2 ^ lastSquareDifferenceExponent Λ k n

section
variable (exists_int_lift_of_reduction : BoundedResidueBasisDegree) {Λ : ℕ} {A : Fin (g + 1) → ℝ} (hA : A (last g) = 0)
include hA
theorem upperUnit_last_coord (n : Fin (g + 1) → ℤ) : ofRealVec (shiftedLattice Λ A n) (last g) = Λ * n (last g) := by simp [ofRealVec, shiftedLattice, hA]
include exists_int_lift_of_reduction
theorem term {k : ℤ} {n : Fin (g + 1) → ℤ} (h : n (last g) = k ∨ k ^ 2 < n (last g) ^ 2) (τ : Point3 g) (z : sameValueAt g) (w : ℂ) (l : ℝ) :
    exp (quadraticExponentFunctional (ofRealVec (shiftedLattice Λ A n)) (ignoreExtra τ z w)) * (Real.exp (-(Real.pi * l)) : ℂ) ^ lastSquareDifferenceExponent Λ k n =
      Real.exp (Real.pi * l * (Λ * k) ^ 2) * exp (quadraticExponentFunctional (ofRealVec (shiftedLattice Λ A n)) (ignoreExtra τ z (w + l * I))) := by
  have e : ((lastSquareDifferenceExponent Λ k n : ℕ) : ℤ) = (Λ : ℤ) ^ 2 * (n (last g) ^ 2 - k ^ 2) :=
    Int.toNat_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 (h.elim (fun e => by rw [e]) le_of_lt)))
  have e' : ((lastSquareDifferenceExponent Λ k n : ℕ) : ℂ) = (Λ : ℂ) ^ 2 * (n (last g) ^ 2 - k ^ 2) := by exact_mod_cast e
  rw [ofReal_exp, ofReal_exp, ← exp_nat_mul, ← exp_add, ← exp_add, apply2, apply2, quadForm_extend_eq exists_int_lift_of_reduction, quadForm_extend_eq exists_int_lift_of_reduction, upperUnit_last_coord hA, e']
  congr 1
  generalize (fun i : Fin g => ofRealVec (shiftedLattice Λ A n) i.castSucc) = u
  push_cast
  linear_combination (-(Real.pi * l * Λ ^ 2 * n (last g) ^ 2) : ℂ) * I_sq
variable (B : Fin (g + 1) → ℝ) {G : sameValueAt (g + 1) → ℂ} {k : ℤ}
  (hG : ∀ n, G (ofRealVec (shiftedLattice Λ A n)) ≠ 0 → n (last g) = k ∨ k ^ 2 < n (last g) ^ 2) (τ : Point3 g) (z : sameValueAt g) (w : ℂ)
include hG
theorem shifted_theta_series_at_exp_neg_pi_mul (l : ℝ) : shiftedThetaSeries Λ A B G k (ignoreExtra τ z w, Real.exp (-(Real.pi * l))) =
    Real.exp (Real.pi * l * (Λ * k) ^ 2) * scaleChain Λ A B G (ignoreExtra τ z (w + l * I)) := by
  rw [shiftedThetaSeries, lattice_theta_sum_eq, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases h : G (ofRealVec (shiftedLattice Λ A n)) = 0
  · simp only [h, zero_mul, mul_zero]
  · rw [mul_assoc, term exists_int_lift_of_reduction hA (hG n h), mul_left_comm]
theorem productCoeff_contDiffAt (qs : ContDiffExponentialPowerSeries) (hΛ : 0 < Λ) (t : HasExpGrowthOnReals G) {l : ℝ} (hWitness : ignoreExtra τ z (w + l * I) ∈ heightSubmodule (g + 1)) :
    ContDiffAt ℂ 1 (shiftedThetaSeries Λ A B G k) (ignoreExtra τ z w, 0) := by
  obtain ⟨r, hr, s⟩ := twistedKillingForm A B hΛ t hWitness
  refine qs _ _ _ _ _ _ r _ hr (Real.exp_pos (-(Real.pi * l)))
    ((s.mul_left (Real.exp (Real.pi * l * (Λ * k) ^ 2))).congr fun n => ?_)
  by_cases h : G (ofRealVec (shiftedLattice Λ A n)) = 0
  · simp only [h, zero_mul, mul_zero, norm_zero]
  · have e := congrArg norm (term exists_int_lift_of_reduction (Λ := Λ) hA (hG n h) τ z w l)
    rw [norm_mul, norm_mul, norm_pow, norm_exp, norm_exp, norm_real, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le] at e
    rw [Real.exp_add, Real.exp_add]
    linear_combination (-(‖G (ofRealVec (shiftedLattice Λ A n)) * ex (ofRealVec (shiftedLattice Λ A n) ⬝ᵥ ofRealVec B)‖ * Real.exp (r * ‖quadraticExponentFunctional (ofRealVec (shiftedLattice Λ A n))‖))) * e
theorem shifted_theta_series_at_zero (hΛ : 0 < Λ) (hB : B (last g) = 0) {a b : Fin g → ℝ} (ha : ∀ i, A i.castSucc = a i)
    (hb : ∀ i, B i.castSucc = b i) {F : sameValueAt g → ℂ} (hF : ∀ u : sameValueAt (g + 1), u (last g) = Λ * k → G u = F fun i => u i.castSucc) :
    shiftedThetaSeries Λ A B G k (ignoreExtra τ z w, 0) =
      ex ((Λ * k) ^ 2 * w / 2) * scaleChain Λ a b (fun u => F u * expDot ((2 * Real.pi * I * (Λ * k)) • z) u) τ := by
  have inj : Function.Injective fun n : Fin g → ℤ => hCount5 n k := fun n n' h => funext fun i => by
    simpa only [snocVec_castSucc] using congrFun h i.castSucc
  rw [shiftedThetaSeries, lattice_theta_sum_eq, ← tsum_mul_left]
  refine (inj.tsum_eq fun n hn => ?_).symm.trans (tsum_congr fun n => ?_)
  · have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have h2 := right_ne_zero_of_mul hn
    refine (hG n h1).elim (fun e => ⟨fun i => n i.castSucc, funext fun i => ?_⟩) fun e => (h2 (zero_pow ?_)).elim
    · induction i using Fin.lastCases <;> simp only [snocVec_last, snocVec_castSucc, e]
    · exact fun e' => (mul_pos (by positivity) (sub_pos.2 e)).not_ge (Int.toNat_eq_zero.1 e')
  · have e1 : ofRealVec (shiftedLattice Λ A (hCount5 n k)) (last g) = Λ * k := by rw [upperUnit_last_coord hA, snocVec_last]
    have e2 : (fun i : Fin g => ofRealVec (shiftedLattice Λ A (hCount5 n k)) i.castSucc) = ofRealVec (shiftedLattice Λ a n) := funext fun i => by
      simp only [ofRealVec, shiftedLattice, ha, snocVec_castSucc]
    have hDotProductEq : ofRealVec (shiftedLattice Λ A (hCount5 n k)) ⬝ᵥ ofRealVec B = ofRealVec (shiftedLattice Λ a n) ⬝ᵥ ofRealVec b := by
      rw [← e2]
      simp only [dotProduct, Fin.sum_univ_castSucc, ofRealVec, hB,          hb, ofReal_zero, mul_zero, add_zero]
    have hIndexZero : lastSquareDifferenceExponent Λ k (hCount5 n k) = 0 := by rw [lastSquareDifferenceExponent, snocVec_last, sub_self, mul_zero, Int.toNat_zero]
    beta_reduce
    rw [hIndexZero, pow_zero, mul_one, hF _ e1, hDotProductEq, apply2, quadForm_extend_eq    exists_int_lift_of_reduction, e1, e2, apply2, expDot, dotProduct_smul, smul_eq_mul]
    generalize ofRealVec (shiftedLattice Λ a n) = u
    have hExpFactor : exp (Real.pi * I * (u ⬝ᵥ sym τ *ᵥ u + 2 * (Λ           * k) * (u ⬝ᵥ z) + (Λ * k) ^ 2 * w)) = ex ((Λ * k) ^ 2 * w / 2) *
        exp (2 * Real.pi * I * (Λ * k) * (u ⬝ᵥ z)) * exp (Real.pi         * I * (u ⬝ᵥ sym τ *ᵥ u)) := by
      rw [ex, ← exp_add, ← exp_add]; congr 1; ring
    rw [hExpFactor]; ring
end

theorem coordGenerator_admissible (profileMoment : ThetaAnalyticFoundations) (i : Option (Fin g)) : HasExpGrowthOnReals (optionalCoordinate i) := by
  cases i
  exacts [exp_growth_const profileMoment 1, exp_growth_coord profileMoment _]
theorem combinedGenerator_map_castSucc (i : Option (Fin g)) (u : sameValueAt (g + 1)) : optionalCoordinate (i.map Fin.castSucc) u = optionalCoordinate i fun i => u i.castSucc := by
  cases i <;> rfl
theorem eq_or_sq_lt_of_dvd_sub {M K : ℕ} (h : 2 * K < M) {m : ℤ} (d : (M : ℤ) ∣ m - K) : m = K ∨ (K : ℤ) ^ 2 < m ^ 2 := by
  refine (eq_or_ne (m - K) 0).imp sub_eq_zero.1 fun e => sq_lt_sq.2 ?_
  have := Int.le_of_dvd (abs_pos.2 e) ((dvd_abs _ _).2 d)
  have := abs_sub m K
  rw [Nat.abs_cast] at *
  omega

theorem fourierJacobi_coefficient_proof (qs : ContDiffExponentialPowerSeries) (exists_int_lift_of_reduction : BoundedResidueBasisDegree) (profileMoment : ThetaAnalyticFoundations) (auxInput5 : NormalizedThetaEstimates) : LocalIntegrality2 := by
  intro g M K hM hK a
  have M0 : 0 < M := by omega
  have hCastMNeZero : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have M2 : 0 < M / 2 := by have := Nat.le_of_dvd M0 hM.2; omega
  have hg : BoxInputIndex g M := ⟨(GrowthBounds.tower_mono_base 3 (by omega)).trans hM.1, hM.2⟩
  let D : Fin M → LayeredIndex (g + 1) M := fun β => Sum.elim (hCount5 (fun j => a.1 (.inl j)) β) (hCount5 (fun j => a.1 (.inr j)) ⟨0, M0⟩)
  let A : Fin (g + 1) → ℝ := fun j => -(((hCount5 (fun j => a.1 (.inr j)) ⟨0, M0⟩ j : Fin M) : ℕ) : ℝ) / M
  let B : Fin (g + 1) → ℝ := fun j => (((hCount5 (fun j => a.1 (.inl j)) ⟨0, M0⟩ j : Fin M) : ℕ) : ℝ) / M
  let W : Fin M → sameValueAt (g + 1) := fun β => Pi.single (last g) (2 * Real.pi * I * ((β : ℕ) / M))
  let y : Fin M → ℂ := fun β => ex (-(K * ((β : ℕ) / M))) / M
  let F : sameValueAt (g + 1) → ℂ := fun u => optionalCoordinate (a.2.1.map Fin.castSucc) u * optionalCoordinate (a.2.2.map Fin.castSucc) u * expDot 0 u
  let G : sameValueAt (g + 1) → ℂ := fun u => ∑ β, y β * (F u * expDot (W β) u)
  have hWeightedF : ∀ β, HasExpGrowthOnReals fun u => F u * expDot (W β) u := fun β =>
    exp_growth_mul profileMoment (exp_growth_mul profileMoment (exp_growth_mul profileMoment (coordGenerator_admissible profileMoment _) (coordGenerator_admissible profileMoment _)) (exp_growth_associated_function profileMoment _)) (exp_growth_associated_function profileMoment _)
  have hGProperty : HasExpGrowthOnReals G := exp_growth_sum profileMoment _ fun β => exp_growth_mul profileMoment (exp_growth_const profileMoment _) (hWeightedF β)
  have hA : A (last g) = 0 := by simp only [A, snocVec_last, Nat.cast_zero, neg_zero, zero_div]
  have hB : B (last g) = 0 := by simp only [B, snocVec_last, Nat.cast_zero, zero_div]
  have hT : ∀ β, ∃ p, ∀ v, InputCodeIndex M (D β) F v = ex p * scaleChain 1 A B (fun u => F u * expDot (W β) u) v := fun β =>
    ⟨_, fun v => congrArg _ (scaledTheta_shift_char 1 A (fun j => by
      induction j using Fin.lastCases
      · simp [D, B, W, snocVec_last]
      · simp [D, B, W, snocVec_castSucc]) F v)⟩
  choose p hp using hT
  let a₀ : Fin g → ℝ := fun j => -((a.1 (.inr j) : ℕ) : ℝ) / M
  let b₀ : Fin g → ℝ := fun j => ((a.1 (.inl j) : ℕ) : ℝ) / M
  have ha : ∀ i, A i.castSucc = a₀ i := fun i => by simp only [A, a₀, snocVec_castSucc]
  have hb : ∀ i, B i.castSucc = b₀ i := fun i => by simp only [B, b₀, snocVec_castSucc]
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ F v, InputCodeIndex M a.1 F v = κ * scaleChain 1 a₀ b₀ F v := ⟨_, fun _ _ => rfl⟩
  obtain ⟨c, -, hc⟩ := exists_pushforward_coeffs (κ := ThetaMomentIndex (g + 1) M) (fun β => (D β, a.2.1.map Fin.castSucc, a.2.2.map Fin.castSucc))
    fun β => κ * y β * ex (-p β)
  have ch : ∀ (u : sameValueAt (g + 1)) (m : ℤ), u (last g) = (1 : ℕ) * m →
      G u = F u * ((∑ β : Fin M, ex ((m - K : ℤ) * ((β : ℕ) / M))) / M) := fun u m h => by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [y, W, expDot, ex, dotProduct_single, h]
    rw [mul_left_comm, div_mul_eq_mul_div, ← exp_add]
    congr 3
    push_cast; ring
  have hG : ∀ n, G (ofRealVec (shiftedLattice 1 A n)) ≠ 0 → n (last g) = K ∨ (K : ℤ) ^ 2 < n (last g) ^ 2 := fun n h =>
    eq_or_sq_lt_of_dvd_sub hK (by_contra fun d => h (by rw [ch _ _ (upperUnit_last_coord hA n), sum_roots_of_unity_eq_zero M0 d, zero_div, mul_zero]))
  have hF : ∀ u : sameValueAt (g + 1), u (last g) = (1 : ℕ) * (K : ℤ) →
      G u = (fun u => optionalCoordinate a.2.1 u * optionalCoordinate a.2.2 u) fun i => u i.castSucc := fun u h => by
    rw [ch u K h]
    simp [F, combinedGenerator_map_castSucc, expDot, ex_zero, M0.ne']
  have h0 : ∀ {g} (v : Point3 g), zeroCharTheta M v = scaleChain (M / 2) 0 0 1 v := fun v => by
    rw [GrowthBounds.P.zeroCharTheta, thetaChar]; congr 1 <;> funext j <;> simp
  have hLastZeroOrSqPos : ∀ n, (1 : sameValueAt (g + 1) → ℂ) (ofRealVec (shiftedLattice (M / 2) 0 n)) ≠ 0 → n (last g) = 0 ∨ (0 : ℤ) ^ 2 < n (last g) ^ 2 :=
    fun n _ => (eq_or_ne _ 0).imp_right fun e => by rw [zero_pow two_ne_zero]; positivity
  refine ⟨fun q => κ * shiftedThetaSeries 1 A B G K (q.1, q.2) / shiftedThetaSeries (M / 2) 0 0 1 0 (q.1, q.2), c, fun τ z w => ⟨?_, fun l hl => ?_⟩⟩
  · rintro hτ ⟨l, hl⟩
    have d0 : shiftedThetaSeries (M / 2) 0 0 1 0 (ignoreExtra τ z w, 0) = zeroCharTheta M τ := by
      rw [shifted_theta_series_at_zero exists_int_lift_of_reduction rfl 0 hLastZeroOrSqPos τ z w M2 rfl (a := 0) (b := 0) (fun _ => rfl) (fun _ => rfl) (F := 1) fun _ _ => rfl, h0]
      simp only [Int.cast_zero, mul_zero, zero_smul, zero_pow two_ne_zero, zero_mul, zero_div, ex_zero, one_mul, expDot,
        dotProduct_zero, exp_zero, mul_one]
    have cd : ContDiffAt ℂ 1 (fun q => κ * shiftedThetaSeries 1 A B G K q / shiftedThetaSeries (M / 2) 0 0 1 0 q) (ignoreExtra τ z w, 0) :=
      (contDiffAt_const.mul (productCoeff_contDiffAt exists_int_lift_of_reduction hA B hG τ z w qs one_pos hGProperty hl)).div
        (productCoeff_contDiffAt exists_int_lift_of_reduction rfl 0 hLastZeroOrSqPos τ z w qs M2 (exp_growth_one profileMoment) hl) (d0 ▸ theta_char_ne_zero auxInput5 hg hτ 0)
    refine ⟨ContDiffAt.comp (f := fun q : Point3 (g + 1) × ℝ => (q.1, (q.2 : ℂ))) (ignoreExtra τ z w, 0) (cd.restrict_scalars ℝ)
      (contDiff_fst.prodMk (ofRealCLM.contDiff.comp contDiff_snd)).contDiffAt, ?_⟩
    simp only [ofReal_zero]
    rw [d0, shifted_theta_series_at_zero exists_int_lift_of_reduction hA B hG τ z w one_pos hB ha hb (F := fun u => optionalCoordinate a.2.1 u * optionalCoordinate a.2.2 u) hF, normExponent, hκ]
    simp only [Nat.cast_one, one_mul, Int.cast_natCast]
    ring
  · beta_reduce
    rw [shifted_theta_series_at_exp_neg_pi_mul exists_int_lift_of_reduction hA B hG, shifted_theta_series_at_exp_neg_pi_mul exists_int_lift_of_reduction rfl 0 hLastZeroOrSqPos, ← h0, hc,
      HeatEquationFunctional.sum2 profileMoment ((profileMoment (g + 1)).2.2.2.2.2.2.1 1 A B one_pos) hl Finset.univ y hWeightedF]
    simp only [Int.cast_zero, mul_zero, zero_pow two_ne_zero, Real.exp_zero, ofReal_one, Nat.cast_one, one_mul,
      Int.cast_natCast, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun β _ => ?_
    have e : ex (-p β) * ex (p β) = 1 := by rw [← ex_add, neg_add_cancel, ex_zero]
    rw [normExponent, show InputCodeIndex M _ _ _ = _ from hp β _]
    linear_combination (-(Real.exp (Real.pi * l * K ^ 2) * κ * y β *
      scaleChain 1 A B (fun u => F u * expDot (W β) u) (ignoreExtra τ z (w + l * I)) / zeroCharTheta M (ignoreExtra τ z (w + l * I))) : ℂ) * e

end ZilberPink3.C.LocalIntegrality2
