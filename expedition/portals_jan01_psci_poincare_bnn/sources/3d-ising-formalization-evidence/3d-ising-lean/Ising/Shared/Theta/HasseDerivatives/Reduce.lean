import Ising.Shared.Theta.HasseDerivatives.Definitions
import Ising.Shared.Theta.HasseDerivatives.Sat

/-!
# Linear rank cannot increase under reduction modulo a prime

A finite family of integral power series `v_i ∈ ℤ⟦z⟧` that is linearly dependent over `ℚ[z]`
(equivalently over `ℚ(z)`) has reductions `v̄_i ∈ F_p⟦z⟧ ⊆ F_p⸨z⸩` that are linearly dependent
over `F_p(z)`: clear the rational denominators to get a relation with coefficients in `ℤ[z]`,
divide by `p` as long as all coefficients are divisible by `p`, and reduce the resulting
relation, which has a coefficient polynomial that is nonzero modulo `p`.

* `hasseObs_int_relation`: clearing denominators.
* `hasseObs_primitive_relation`: making the relation nonzero modulo `p`.
* `hasseObs_reduction`: the reductions are not linearly independent over `RatFunc (ZMod p)`.

The field `(ZMod p)⸨z⸩` of Laurent series is an algebra over `RatFunc (ZMod p)` through
`hasseObsLaurentAlgebra`, the instance declared in `HasseObsDefs.lean`.
-/

noncomputable section

open scoped Polynomial PowerSeries

namespace Ising3D

/-- A change of coefficients commutes with the action of polynomials on power series. -/
theorem hasseObs_map_smul {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (c : A[X])
    (x : A⟦X⟧) : PowerSeries.map φ (c • x) = c.map φ • PowerSeries.map φ x := by
  rw [hasseObs_smul_eq_mul, hasseObs_smul_eq_mul, map_mul, Polynomial.polynomial_map_coe]

/-- A rational polynomial has a nonzero integer multiple with integer coefficients. -/
theorem hasseObs_exists_int_multiple (q : ℚ[X]) :
    ∃ (n : ℤ) (P : ℤ[X]), n ≠ 0 ∧ P.map (Int.castRingHom ℚ) = (n : ℚ[X]) * q := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
  refine ⟨b, IsLocalization.integerNormalization (nonZeroDivisors ℤ) q,
    nonZeroDivisors.ne_zero hb, ?_⟩
  rw [← zsmul_eq_mul, ← h, algebraMap_int_eq]

/-- A finite family of rational polynomials has a common nonzero integer multiplier making all
of them integral. -/
theorem hasseObs_exists_int_family {ι : Type*} [Fintype ι] (q : ι → ℚ[X]) :
    ∃ (n : ℤ) (P : ι → ℤ[X]), n ≠ 0 ∧
      ∀ i, (P i).map (Int.castRingHom ℚ) = (n : ℚ[X]) * q i := by
  classical
  choose b P hb hP using fun i ↦ hasseObs_exists_int_multiple (q i)
  refine ⟨∏ i, b i, fun i ↦ Polynomial.C (∏ j ∈ Finset.univ.erase i, b j) * P i,
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb i, fun i ↦ ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C, hP,
    ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i), eq_intCast,
    Polynomial.C_eq_intCast, Int.cast_mul]
  ring

/-- **Clearing denominators.** A nontrivial relation with coefficients in `ℚ[z]` between the
images in `ℚ⟦z⟧` of integral power series gives a nontrivial relation with coefficients in
`ℤ[z]` between the integral series themselves. -/
theorem hasseObs_int_relation {ι : Type*} [Fintype ι] (v : ι → ℤ⟦X⟧) (q : ι → ℚ[X])
    (hq : q ≠ 0) (h : ∑ i, q i • PowerSeries.map (Int.castRingHom ℚ) (v i) = 0) :
    ∃ Q : ι → ℤ[X], Q ≠ 0 ∧ ∑ i, Q i • v i = 0 := by
  obtain ⟨n, P, hn, hP⟩ := hasseObs_exists_int_family q
  have hn' : (n : ℚ[X]) ≠ 0 := Int.cast_ne_zero.mpr hn
  refine ⟨P, fun h0 ↦ hq ?_, ?_⟩
  · funext i
    have h1 := hP i
    rw [h0, Pi.zero_apply, Polynomial.map_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hn'
  · apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_sum, map_zero]
    calc ∑ i, PowerSeries.map (Int.castRingHom ℚ) (P i • v i)
        = ∑ i, (n : ℚ[X]) • (q i • PowerSeries.map (Int.castRingHom ℚ) (v i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hasseObs_map_smul, hP, mul_smul]
      _ = 0 := by rw [← Finset.smul_sum, h, smul_zero]

/-- **Primitive relations.** A nontrivial relation `Σ_i Q_i v_i = 0` with `Q_i ∈ ℤ[z]` between
integral power series can be replaced by one in which some `Q_i` is nonzero modulo `p`: divide by
`p` as long as every coefficient is divisible by `p`. The induction is on the absolute value `N`
of a fixed nonzero coefficient. -/
theorem hasseObs_primitive_relation (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι]
    (v : ι → ℤ⟦X⟧) (N : ℕ) :
    ∀ (Q : ι → ℤ[X]) (i₀ : ι) (n₀ : ℕ), ((Q i₀).coeff n₀).natAbs = N → (Q i₀).coeff n₀ ≠ 0 →
      ∑ i, Q i • v i = 0 →
      ∃ Q' : ι → ℤ[X], (∃ i, (Q' i).map (Int.castRingHom (ZMod p)) ≠ 0) ∧
        ∑ i, Q' i • v i = 0 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro Q i₀ n₀ hN hne hrel
    by_cases hex : ∃ i, (Q i).map (Int.castRingHom (ZMod p)) ≠ 0
    · exact ⟨Q, hex, hrel⟩
    · push Not at hex
      have hdvd : ∀ i, Polynomial.C (p : ℤ) ∣ Q i := by
        intro i
        rw [Polynomial.C_dvd_iff_dvd_coeff]
        intro k
        have h1 := congrArg (fun P ↦ P.coeff k) (hex i)
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at h1
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h1
      choose Q' hQ' using hdvd
      have hp0 : ((Polynomial.C (p : ℤ) : ℤ[X]) : ℤ⟦X⟧) ≠ 0 := by
        rw [Ne, Polynomial.coe_eq_zero_iff, Polynomial.C_eq_zero]
        exact_mod_cast (Fact.out : p.Prime).ne_zero
      have hrel' : ∑ i, Q' i • v i = 0 := by
        have h1 : Polynomial.C (p : ℤ) • ∑ i, Q' i • v i = 0 := by
          rw [Finset.smul_sum, ← hrel]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hQ' i, mul_smul]
        rw [hasseObs_smul_eq_mul] at h1
        exact (mul_eq_zero.mp h1).resolve_left hp0
      have hc : (Q i₀).coeff n₀ = p * (Q' i₀).coeff n₀ := by
        rw [hQ' i₀, Polynomial.coeff_C_mul]
      have hne' : (Q' i₀).coeff n₀ ≠ 0 := fun h0 ↦ hne (by rw [hc, h0, mul_zero])
      refine ih ((Q' i₀).coeff n₀).natAbs ?_ Q' i₀ n₀ rfl hne' hrel'
      rw [← hN, hc, Int.natAbs_mul, Int.natAbs_natCast]
      have hp2 := (Fact.out : p.Prime).two_le
      have hpos : 0 < ((Q' i₀).coeff n₀).natAbs := Int.natAbs_pos.mpr hne'
      nlinarith

/-- The action of a polynomial, viewed as a rational function, on a power series viewed as a
Laurent series is the action of the polynomial on the power series. -/
theorem hasseObs_ratFunc_smul (p : ℕ) [Fact p.Prime] (P : (ZMod p)[X]) (x : (ZMod p)⟦X⟧) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) P • HahnSeries.ofPowerSeries ℤ (ZMod p) x =
      HahnSeries.ofPowerSeries ℤ (ZMod p) (P • x) := by
  rw [hasseObs_smul_eq_mul, map_mul, Algebra.smul_def, RatFunc.coe_coe]
  rfl

/-- **Linear rank cannot increase under reduction** (the reduction lemma of the all-orders
linear obstruction). If integral power series `v_i` satisfy a nontrivial linear relation with
coefficients in `ℚ[z]`, then their reductions modulo `p` are linearly dependent over
`F_p(z)` inside `F_p⸨z⸩`. -/
theorem hasseObs_reduction (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] (v : ι → ℤ⟦X⟧)
    (q : ι → ℚ[X]) (hq : q ≠ 0)
    (h : ∑ i, q i • PowerSeries.map (Int.castRingHom ℚ) (v i) = 0) :
    ¬ LinearIndependent (RatFunc (ZMod p)) fun i ↦
      HahnSeries.ofPowerSeries ℤ (ZMod p) (PowerSeries.map (Int.castRingHom (ZMod p)) (v i)) := by
  obtain ⟨Q, hQ, hrel⟩ := hasseObs_int_relation v q hq h
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hQ
  have hi₀' : Q i₀ ≠ 0 := hi₀
  obtain ⟨n₀, hn₀⟩ : ∃ n, (Q i₀).coeff n ≠ 0 :=
    ⟨(Q i₀).natDegree, Polynomial.leadingCoeff_ne_zero.mpr hi₀'⟩
  obtain ⟨Q', ⟨i₁, hi₁⟩, hrel'⟩ := hasseObs_primitive_relation p v _ Q i₀ n₀ rfl hn₀ hrel
  rw [Fintype.not_linearIndependent_iff]
  refine ⟨fun i ↦ algebraMap (ZMod p)[X] (RatFunc (ZMod p))
    ((Q' i).map (Int.castRingHom (ZMod p))), ?_, i₁, fun h0 ↦ hi₁ ?_⟩
  · have h1 := congrArg (fun y ↦ HahnSeries.ofPowerSeries ℤ (ZMod p)
      (PowerSeries.map (Int.castRingHom (ZMod p)) y)) hrel'
    simp only [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hasseObs_ratFunc_smul, hasseObs_map_smul]
  · exact RatFunc.algebraMap_injective (ZMod p) (h0.trans (map_zero _).symm)

end Ising3D
