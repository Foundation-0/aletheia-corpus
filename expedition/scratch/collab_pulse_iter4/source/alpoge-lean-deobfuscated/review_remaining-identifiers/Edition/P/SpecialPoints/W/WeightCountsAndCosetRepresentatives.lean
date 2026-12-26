/- Reading edition
Bounds the number of weight configurations by nⁿ, controls invariant polynomials through
evaluation estimates, and finds a finite set of height-bounded rational matrices
representing cosets.
-/

import P.PureShimura.W.WeylOrbitPolynomialsAndWeightPairing
import P.PureShimura.R.ReductionModPFrameworkForThetaCoordinates
import P.SpecialPoints.C.CoefficientBoundsFromSupNorms
import P.SpecialPoints.P.PrimeThresholdsForIntegralModels

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FiniteGrowthAlgebra
open Matrix PureShimura2 PureShimura2.L PureShimura2.FiniteGrowthAlgebra AlgebraicHeight MvPolynomial
open Transfer4 (WeightedLieData)
variable {n l R : ℕ} {H : WeightedLieData n l} (σ : Std H) (s : Sc R H.L)
include σ
theorem card_weight_set_le : (σ.weylGroup_finite (Λ := ⊤)).toFinset.card ≤ n ^ n := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin n => Finset.univ.image H.wt) (fun ω b => ω (H.wt b))
    (fun ω u => by simpa using fun b => (σ.weyl_preserves_weights_and_lattice (σ.weylGroup_finite.mem_toFinset.1 u)).1 _ ⟨b, rfl⟩) fun _ _ _ _ e => (Pi.basisFun ℤ _).ext fun k => by
      obtain ⟨b, f⟩ := σ.base.1 k; rw [Pi.basisFun_apply, ← f]; exact congrFun e b).trans ?_
  simpa using Nat.pow_le_pow_left ((Finset.card_image_le (f := H.wt)).trans_eq (Finset.card_fin n)) n
include s
theorem norm_weight_le {y : Vec2 n ℂ} {t ρ} (h : ConjugateToCartanPlusPositive H y t) (r : ∀ i, ‖y i‖ = ρ) (a) : ‖weightEval (H.wt a) t‖ ≤ R ^ 3 * ρ := by
  have γ := (FrobeniusChartsAndTransfer.coordDiff.exists_factorial_bound2 σ).1.toTaggedIndex
  obtain ⟨g, g1, p, -, p2, hP2⟩ := h
  obtain ⟨g', -, g2, -⟩ := γ.G_le_units g1
  have h1 := ad_mem_graded_of_support p2
  rw [ad_sub, hP2] at h1
  have h2 := congrArg (fun M => (g * M * g') a a) (aeval_self_charpoly (ad H.L ℂ y))
  simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    fun i => (SemiconjBy.pow_right ((γ.G_le_heightSubmodule g1).1 y) i).eq, mul_assoc _ g, g2, mul_one, Matrix.sum_apply, Matrix.smul_apply,
    fun i => sub_eq_zero.1 (pow_sub_diagonal_pow_mem_positive h1 i a a (by simp [positiveHalfspace])), diagonal_pow, diagonal_apply_eq, mul_zero, zero_mul] at h2
  obtain ⟨k, e⟩ := eigenvalue_mem_ball (A := ad H.L ℂ y) (μ := weightEval (H.wt a) t) ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (by
    rw [charpoly_toLin', Polynomial.IsRoot, Polynomial.eval_eq_sum_range]; exact h2))
  have hRhoNonneg : 0 ≤ ρ := r a ▸ norm_nonneg _
  have nR : (n : ℝ) ≤ R := Nat.cast_le.2 s.1
  have hSumLe : ∀ (f : Fin n → ℝ) (B : ℝ), 0 ≤ B → (∀ i, f i ≤ B) → ∑ i, f i ≤ R * B := fun f B b c =>
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => c i).trans (by simpa using mul_le_mul_of_nonneg_right nR b)
  refine (norm_le_of_mem_closedBall e).trans ((Finset.add_sum_erase _ (‖ad H.L ℂ y k ·‖) (Finset.mem_univ k)).le.trans
    ((hSumLe _ (R * (ρ * R)) (by positivity) fun j => ?_).trans_eq (by ring)))
  rw [ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (hSumLe _ _ (by positivity) fun i => ?_)
  rw [Matrix.smul_apply, norm_smul, r, map_apply, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast s.2 i k j) hRhoNonneg
theorem invariant_poly_coeff_bounds (b : ScaleAtLeast65536 R) {Ψ : MvPolynomial (Option (Fin l)) (MvPolynomial (Fin n) ℤ)} (ex : ∀ y : Vec2 n ℂ, ∃ t, ConjugateToCartanPlusPositive H y t)
    (key : ∀ (y : Vec2 n ℂ) t, ConjugateToCartanPlusPositive H y t → MvPolynomial.map (eval₂Hom (Int.castRingHom ℂ) y) Ψ = weylOrbitPolynomial (σ.weylGroup_finite (Λ := ⊤)).toFinset t) :
    ∀ Q ∈ Ψ.coeffs, Q.totalDegree ≤ PowerOfTwoConstraints R 3 ∧ ∀ m, |Q.coeff m| ≤ PowerOfTwoConstraints R 3 := fun Q u => by
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 u
  have h := ninety_nine_le_of_large b
  have c := ((card_weight_set_le σ).trans (lie_dimension_and_power_scale_bounds b s).2.2.2.2.1).trans (tower_le_level_two h)
  have w := fun ω (u : ω ∈ (σ.weylGroup_finite (Λ := ⊤)).toFinset) k => (σ.weyl_preserves_weights_and_lattice (σ.weylGroup_finite.mem_toFinset.1 u)).1 _ (σ.base.1 k)
  generalize (σ.weylGroup_finite (Λ := ⊤)).toFinset = S at *
  have hRGe99 : (99 : ℝ) ≤ R := by exact_mod_cast h
  have lR : (l : ℝ) ≤ R := Nat.cast_le.2 ((rank_le_dim σ).trans s.1)
  obtain ⟨p, q⟩ := tagCoordMap (Q := MvPolynomial.map (Int.castRingHom ℂ) (Ψ.coeff m)) (C := (R ^ 5) ^ S.card) (d := S.card) fun ρ r y e => by
    obtain ⟨t, f⟩ := ex y
    rw [eval_map, ← coe_eval₂Hom, ← coeff_map, key y t f, ← mul_pow]
    by_cases z : m ∈ (weylOrbitPolynomial S t).support
    swap
    · rw [notMem_support_iff.1 z, norm_zero]; positivity
    refine le_trans (by simp) (norm_coeff_mul_le zero_le_one (fun x a => ?_) z)
    rw [weylOrbitPolynomial, map_prod, norm_prod, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ω u => ?_
    rw [map_sub, map_sum, eval_X]
    refine (norm_sub_le _ _).trans ((add_le_add (a _).le ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ (R ^ 3 * ρ) fun k _ => ?_))).trans ?_)
    · obtain ⟨i, v⟩ := w ω u k
      simpa [a, ← v] using norm_weight_le σ s f e i
    have : (1 : ℝ) ≤ R ^ 3 * ρ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) r
    rw [Finset.card_fin, nsmul_eq_mul, show (R : ℝ) ^ 5 * ρ = R * R * (R ^ 3 * ρ) by ring]
    nlinarith [mul_le_mul_of_nonneg_right (show (l : ℝ) + 1 ≤ R * R by nlinarith) (zero_le_one.trans this)]
  rw [totalDegree, support_map_of_injective _ Int.cast_injective] at p
  rw [support_map_of_injective _ Int.cast_injective] at q
  refine ⟨p.trans (c.trans (iterated_scale_mono (by omega) R)), fun k => (em (k ∈ (Ψ.coeff m).support)).elim (fun z => ?_) fun z => by simp [notMem_support_iff.1 z]⟩
  have := q k z
  rw [coeff_map, eq_intCast, Complex.norm_intCast] at this
  exact le_trans (b := (((R ^ 5) ^ S.card : ℕ) : ℤ)) (by exact_mod_cast this) (Nat.cast_le.2 ((twice_pow_le (((twice_pow_le (a := R) (b := 5) le_self_add (by omega)).trans (tensorPow_le 1)).trans
    le_self_add) (c.trans le_self_add)).trans (tensorPow_powerOfTwo 2).le))
theorem exists_finite_coset_reps3 (h : 99 ≤ R) : ∃ S : Finset (SquareMatrix n ℚ), (∀ δ ∈ S, ∀ i j, flagWeightsSatisfy (PowerOfTwoConstraints R 6) (δ i j)) ∧
    ∀ g, Lie.isAutomorphismMatrix H.L g → ∃ δ ∈ S, ∃ k ∈ G H ⊤ ⊤, g = k * normProduct.ratMatrixToComplex δ := by
  classical
  choose D δ a1 a2 a3 using den σ s s h
  have r : 2 ≤ PowerOfTwoConstraints R 2 := le_trans (by omega) (ground_le_iterated_scale 2 R)
  have k : ∀ {z}, AbsLePow R (R ^ 5) z → flagWeightsSatisfy (PowerOfTwoConstraints R 2) (z : ℚ) := fun a =>
    of_int_cast_abs_le (by rw [Int.abs_eq_natAbs]; exact Nat.cast_le.2 (le_trans a (tower_le_level_two h (k := 5)))) (one_le_two.trans r)
  refine ⟨Finset.univ.image fun r => of fun i j => (D r : ℚ)⁻¹ * δ r i j, fun _ u i j => ?_, fun g u => ?_⟩
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 u
    exact iterate_tower_level_add 4 2 ▸ bounded_mul6 (K.EqualityExpansion.bounded_inv (k (a1 t))) (k (a2 t i j)) r
  obtain ⟨γ, γ', μ⟩ := structure_of_factorial_unit σ s h le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨g', e⟩ := u.1.exists_right_inv
  obtain ⟨w, d, t, t', q, m⟩ := γ.exists_weyl_representative_of_homogeneous γ' μ (L.harm.inv2 u.2 e) (mul_eq_one_comm.1 e)
  choose r hr using d.1
  obtain ⟨c1, c2⟩ := a3 r ℂ t' (plane_norm_of_weight_perm σ (fun v => by rw [← d.2.2, w.apply_symm_apply]) (matched_symm σ d.2.2 q) γ' fun a => by
    rw [hr, w.symm_apply_apply])
  obtain ⟨x, x1, hXEq⟩ := SecondAuxIndex.G_le_units γ.toTaggedIndex m
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ r), x, x1, ?_⟩
  rw [show normProduct.ratMatrixToComplex (of fun i j => (D r : ℚ)⁻¹ * δ r i j) = t' from Matrix.ext fun i j => by
    simp [normProduct.ratMatrixToComplex, show (δ r i j : ℂ) = D r * t' i j from congrFun₂ c2 i j, c1], ← mul_one (x * t'), ← mul_eq_one_comm.1 e, ← mul_assoc,
    mul_assoc x, mul_eq_one_comm.1 hXEq, one_mul]

end PureShimuraBounds2.FiniteGrowthAlgebra
