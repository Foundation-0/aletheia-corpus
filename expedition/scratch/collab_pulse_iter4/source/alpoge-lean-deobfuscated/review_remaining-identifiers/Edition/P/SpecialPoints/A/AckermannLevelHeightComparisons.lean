/- Reading edition
Compares height bounds across Ackermann-style levels A k R, showing doubling is absorbed
by the next level and that A is monotone in its level index.
-/

import P.SpecialPoints.Q.QuantitativeReductionStatementShapes
import P.SpecialPoints.P.PowerSeriesCoefficientHeightPropagation
import P.SpecialPoints.E.ExplicitTowerExponentInequalities
import P.SpecialPoints.I.IteratedGrowthBoundInstances

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.QuantitativeReduction
open Matrix Finset PureShimura2 PureShimura2.LatticeModel PureShimura2.TangentSymplecticCorrespondence PureShimura2.TangentSymplecticCorrespondence.AuxiliaryHypothesis

theorem mul_pow_add_one_le_pow2 {X : ℝ} (h : 2 ≤ X) {a b c : ℕ} (e : a + b ≤ c) : a * X ^ b + 1 ≤ X ^ c :=
  (scale2 h a b).trans (pow_le_pow_right₀ (by linarith) (by omega))
theorem add_one_le_pow_of_le {X : ℝ} (h : 2 ≤ X) {m c : ℕ} (e : m ≤ c) : m + 1 ≤ X ^ c := by simpa using mul_pow_add_one_le_pow2 h (a := m) (b := 0) e
theorem Q.outputMatrix {X : ℝ} (h : 2 ≤ X) {m j b c : ℕ} {z} (u : Q m (X ^ b) j z) (e : (2 * m + 3) ^ j + b ≤ c) : HasBoundedDenominator2 (X ^ c) z :=
  uniformGaloisWitnessDegree_mono u (by have := mul_pow_add_one_le_pow2 h e; push_cast at this; linarith)
theorem Q.of_dist_le2 {X : ℝ} (h : 2 ≤ X) {m b c : ℕ} {z} (u : HasBoundedDenominator2 (X ^ b) z) (e : b ≤ c) : Q m (X ^ c) 0 z :=
  uniformGaloisWitnessDegree_mono u (by rw [pow_zero, one_mul]; exact pow_le_pow_right₀ (by linarith) e)
theorem galois_witness_degree_of_height_bound {R : ℕ} {z : ℂ} (h : flagWeightsSatisfy R z) : HasBoundedDenominator2 (R + 1) z := by
  obtain ⟨P, p0, -, c, e⟩ := h
  refine bounded_alg_root_of_int_coeffs ((Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).2 p0) (fun i => ?_) ((Polynomial.eval_map_algebraMap P z).trans e)
  rw [Polynomial.coeff_map]
  refine ⟨isIntegral_algebraMap, fun σ => ?_⟩
  rw [eq_intCast, map_intCast, Complex.norm_intCast]
  have : |(P.coeff i : ℝ)| ≤ R := by exact_mod_cast c i
  linarith [Real.add_one_le_exp (R : ℝ)]
theorem tower_bounds_le_A_one {R : ℕ} (b : ScaleAtLeast65536 R) : R + 1 ≤ 2 ^ R ^ 3 ∧ 2 ^ R ^ 3 ≤ 2 ^ R ^ 7 ∧ 4 * 2 ^ R ^ 7 ≤ A 1 R :=
  ⟨(tower_bound_chain b).1, (tower_bound_chain b).2.1, (tower_bound_chain b).2.2.trans (PureShimuraBounds2.N.hundred_le_lam R)⟩
theorem two_mul_A_le_A_succ (k R : ℕ) : 2 * A k R ≤ A (k + 1) R := ((two_mul_le_double_pow _).trans (PureShimuraBounds2.N.hundred_le_lam _)).trans_eq (Function.iterate_succ_apply' _ k R).symm
theorem A_monotone_level (R : ℕ) : Monotone (A · R) := monotone_nat_of_le_succ fun k => (Nat.le_mul_of_pos_left _ two_pos).trans (two_mul_A_le_A_succ k R)
theorem reindexRat : BoundedDescendedSections := fun σ τ _ _ R x z X b c h hx hCond i => by
  obtain ⟨P, hPSpec, e, t, n⟩ := hCond (i, ())
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, hPowLe45⟩ := tower_bounds_le_A_one b
  have := ad_cube_zero_real_cast b
  have F := scaled_family_admissible_of_le (add_one_le_pow_of_le h (le_refl (2 ^ R ^ 3)))
  have U := truncation_complexityClosure (σ := Unit) (k := R + 1) F (pow_le_two_pow_cube b (by omega) le_rfl)
  let y : σ × Unit ⊕ Unit → Polynomial ℂ := Sum.elim (fun a => .C (x a.1)) fun _ => .X
  have ev : ∀ t, (P.eval₂ Polynomial.C y).eval t = PureShimuraBounds2.ev (x, t) P := fun t =>
    (MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) _ _ _).trans (MvPolynomial.eval₂Hom_congr (RingHom.ext fun _ => Polynomial.eval_C)
      (funext (Sum.forall.2 ⟨fun _ => Polynomial.eval_C, fun _ => Polynomial.eval_X⟩)) rfl)
  have k := U.ev (j := 0) (PowerSeries.C (R := ℂ)) (x := Polynomial.coeToPowerSeries.ringHom ∘ y) hPSpec.1 (pow_le_two_pow_cube b le_rfl (by
    simpa [FiniteCoords.ι] using c)) (fun μ => monomial_truncation F 0 (.of_dist_le2 h (uniformGaloisWitnessDegree_mono (galois_witness_degree_of_height_bound (hPSpec.2 μ)) (add_one_le_pow_of_le h le_rfl)) (by omega))) (Sum.forall.2
      ⟨fun a => (congrArg (T _ _ _) (Polynomial.coe_C (x a.1))).mpr (monomial_truncation F 0 (.of_dist_le2 (b := 1) h ((pow_one X).symm ▸ hx _) (by omega))),
        fun _ => (congrArg (T _ _ _) Polynomial.coe_X).mpr (monomial_truncation F _ F.one2)⟩)
  rw [← show Polynomial.coeToPowerSeries.ringHom.comp Polynomial.C = PowerSeries.C from RingHom.ext Polynomial.coe_C,
    ← MvPolynomial.eval₂_comp_left] at k
  have n1 := pow_le_two_pow_pow_seven b le_rfl (show 2 * (0 + 2 * R + 1) ≤ R ^ 3 by omega)
  refine uniformGaloisWitnessDegree_mono (exists_root_of_pow_eq (P := P.eval₂ Polynomial.C y) (n := R + 1) (fun q => n (by rw [← ev, q, Polynomial.eval_zero])) (Nat.lt_succ_of_le
    ((MvPolynomial.aeval_natDegree_le P hPSpec.1 y (Sum.forall.2 ⟨fun _ => (Polynomial.natDegree_C _).trans_le zero_le_one,
      fun _ => Polynomial.natDegree_X_le⟩)).trans_eq (mul_one R))) (fun l => (congrArg (HasBoundedDenominator2 _) (Polynomial.coeff_coe _ l.1)).mp
        ((k _ ((Finsupp.degree_single _ _).trans_lt l.2)).outputMatrix h le_rfl))
    ((ev _).trans e)) (mul_pow_add_one_le_pow2 h ?_)
  omega
theorem embedding6 (periodPoints2 : DomainPointsHaveHermitianLifts) : LiftCoeffHeightBound := fun D C s K N g R fd b c scaleChain d J ⟨n, υ, _, hDataSpec, _, _, hPairSpec, pr⟩ _ l X x ψ W h _ f hf i ν e => by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, hPowLe45⟩ := tower_bounds_le_A_one b
  have := ad_cube_zero_real_cast b
  have n1 := pow_le_two_pow_pow_seven b le_rfl (show 2 * ((J + 2) * (2 * R + 13)) ≤ R ^ 3 by
    have := Nat.mul_le_mul (show J + 2 ≤ 3 * R by omega) (show 2 * R + 13 ≤ 3 * R by omega)
    rw [mul_mul_mul_comm] at this; omega)
  have : A 1 R ≤ A 4 R ∧ A 4 R ≤ A 5 R ∧ 2 * A 5 R ≤ A 7 R := ⟨A_monotone_level R (by omega), A_monotone_level R (by omega), (two_mul_A_le_A_succ 5 R).trans (A_monotone_level R (by omega))⟩
  refine (series_coeff_bound_of_generators (J := J) (scaled_family_admissible_of_le (add_one_le_pow_of_le h (show 2 ^ R ^ 3 ≤ A 5 R by omega))) (fun _ _ => bounded_alg_inv) ⟨by have := scaleChain.1; omega, fun i a b =>
    s.hH.2.1 ▸ (scaleChain.2 i a b).trans (by omega)⟩ ((Nat.factorial_le_pow _).trans (pow_le_two_pow_cube b (scaleChain.1.trans R.le_succ) (scaleChain.1.trans R.le_succ)))
    (pow_le_two_pow_cube b (by omega) (by omega)) (pow_le_two_pow_cube b le_rfl (by have := hDataSpec.1; rw [Fintype.card_fin] at this; omega)) scaleChain.1 (by omega) (fun _ => id) pr f
    (fun i => .of_dist_le2 h (reindexRat _ _ (A 4 R) _ _ X (show 65536 ≤ _ by omega) (by rw [Fintype.card_fin]; omega) h (fun j => (congrArg (HasBoundedDenominator2 X) (f.pt.1 _)).mp (hf j 0 (by simp)))
      (periodPoints2 D C s K N g R fd b c scaleChain n υ hDataSpec hPairSpec x) i) (Function.iterate_add_apply _ 1 4 R).ge)
    (fun j ν l => .of_dist_le2 (b := 1) h ((pow_one X).symm ▸ hf j ν (by omega)) (by omega)) i ν (by omega)).outputMatrix h (by omega)
theorem matrix_entry_bounds_of_series_coeff_bounds (s : TaggedSlotIndex) (d R : ℕ) (b : ScaleAtLeast65536 R) (scaleChain : Small2 s.s.L R) (X : ℝ) (W : Vec2 s.s.N (MvPowerSeries (Fin d) ℂ)) (h : 2 ≤ X)
    (u : ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → HasBoundedDenominator2 X ((W i).coeff ν)) : (∀ i j, HasBoundedDenominator2 (X ^ A 1 R) (M₁ W i j)) ∧ ∀ i j, HasBoundedDenominator2 (X ^ A 1 R) (M₂ W i j) := by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, hPowLe45⟩ := tower_bounds_le_A_one b
  have := ad_cube_zero_real_cast b
  have n1 := pow_le_two_pow_pow_seven (m := R) b (by omega) (show 18 ≤ R ^ 3 by omega)
  exact (small (scaled_family_admissible_of_le (add_one_le_pow_of_le h (le_refl R))) (fun _ _ => bounded_alg_inv) ⟨scaleChain.1, s.hH.2.1 ▸ scaleChain.2⟩ (by omega) fun i ν l =>
    .of_dist_le2 (b := 1) h ((pow_one X).symm ▸ u i ν (by omega)) (by omega)).imp (fun k i j => (k i j).outputMatrix h (by omega)) fun k i j => (k i j).outputMatrix h (by omega)

end PureShimuraBounds2.QuantitativeReduction
