/- Reading edition
Constructs bounded graded Lie data from compatible weights and structure constants, then
obtains such data with an associated model for each admissible datum.
-/

import P.PureShimura.F.FrameMatricesUnderBaseChange
import P.SpecialPoints.E.EffectiveChartAndFrameStatements
import P.PureShimura.P.PolynomialInvariantsAndGroupEquations
import P.SpecialPoints.B.BoundedBracketsAndGradedLieModels

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FiniteGrowthAlgebra
open Matrix PureShimura2 PureShimura2.L PureShimura2.FiniteGrowthAlgebra PureShimura2.matrixSubring2 AlgebraicHeight IsLocalRing
open FrobeniusChartsAndTransfer.coordDiff (bracket_morphism_iff_ad mul_diagonal_comm_iff)
open Transfer4 (WeightedLieData)
variable {R b : ℕ}

theorem bounded_graded_data_of_weights {s : normProduct.GradedPairingData} {l} {H : WeightedLieData s.N l} {μ} (d : s.L = H.L ∧ Std H ∧ ∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) (hR : ScaleAtLeast65536 R)
    (sz : Sc R H.L) (e : PowerOfTwoConstraints R 6 ≤ b) : ∃ 𝒬, C.BoundedGradedLieData b s H μ 𝒬 := by
  have σ := d.2.1
  have h := ninety_nine_le_of_large hR
  obtain ⟨c, c1, 𝒬, q, sep⟩ := group_defined_by_polynomials H σ hR sz
  obtain ⟨c', c2, hCoverBound⟩ := mem_centralizer_group H σ hR sz
  obtain ⟨c'', hCoverConstant, -, hUniformCover⟩ := frobeniusTwistedSurjectivity_bound _ l H σ R hR sz
  obtain ⟨S, s1, s2⟩ := exists_finite_coset_reps3 σ sz h
  have hRLeB : R ≤ b := (ground_le_iterated_scale 6 R).trans e
  have hTripleScaleLeB : PowerOfTwoConstraints R 3 ≤ b := (iterated_scale_mono (by omega) R).trans e
  have z : ∀ {x : ℤ}, AbsLePow R 1 x → |x| ≤ b := fun a => by rw [Int.abs_eq_natAbs]; exact Nat.cast_le.2 ((a.trans_eq (pow_one R)).trans hRLeB)
  refine ⟨𝒬, ⟨d, ⟨max c c', fun k _ _ ok g => ⟨sep k (withinBounds_mono3 (le_max_left _ _) ok) g, fun μ =>
    ⟨mem_top_and_level_of_mem_kernel ⊤ g, fun h => hCoverBound k (withinBounds_mono3 (le_max_right _ _) ok) μ g h.1 h.2⟩⟩⟩, ⟨S, s2⟩,
      truncatedExp_mem_group kernel_generators domain_automorphism_properties3 invariant_separation_holds SecondAuxIndex.bruhat_decomposition_holds PureShimura2.LatticeModel.Reduction25.fixed_points_in_group_alg_closed H σ⟩, ⟨d.1 ▸ ⟨sz.1.trans hRLeB, fun i j k => z (sz.c i j k)⟩,
    ((rank_le_dim σ).trans sz.1).trans hRLeB, fun i a => z (sz.wt σ i a), fun a => z ?_, fun Q u => ⟨(q Q u).1.trans hTripleScaleLeB, fun m =>
      ((q Q u).2 m).trans (Nat.cast_le.2 hTripleScaleLeB)⟩⟩, ⟨S, fun δ u i j => alg_bound_mono (s1 δ u i j) e, s2⟩, fun p n k _ _ _ hp lt n0 g a1 a2 a3 => ?_⟩
  · obtain ⟨i, f⟩ := σ.base.1 a
    have := d.2.2 i
    have := (s.w i).2
    rw [f, single_one_dotProduct] at *
    rw [AbsLePow, pow_one]; omega
  have un : ∀ c ≤ AuxiliaryBounds R 7, IsUnit (c.factorial : k) := fun c u => Ne.isUnit fun o => (hp.dvd_factorial.1 ((CharP.cast_eq_zero_iff k p _).1 o)).not_gt
    (((u.trans (tower_le_level_two h)).trans ((iterated_scale_mono (by omega) R).trans e)).trans_lt lt)
  have h2 : (2 : k) ≠ 0 := by simpa using (un 2 (le_trans (by omega) (exponent_le_slotDegree h))).ne_zero
  have w : ∀ u : SquareMatrix s.N k, Commute u (intervalGrading s k) ↔ isLevelPreserving H μ u := fun u => (commutes_grading_iff h2 u).trans
    (forall₃_congr fun i j _ => by have := d.2.2 i; have := d.2.2 j; omega)
  replace sep := sep k (SecondAuxIndex.withinBounds_top_of_factorial (un c c1))
  obtain ⟨g', g1, g2⟩ := SecondAuxIndex.G_le_units (structure_of_factorial_unit σ sz h le_rfl k (un _ (fieldConstruction_mono h (by omega)))).1.toTaggedIndex
    (hCoverBound k (SecondAuxIndex.withinBounds_top_of_factorial (un c' (c2.trans (fieldConstruction_mono h (by omega))))) μ g ((sep g).2 ⟨a1, a3⟩) ((w g).1 a2))
  haveI : ExpChar k p := .prime hp
  haveI : IsAdicComplete (maximalIdeal k) k := by rw [maximalIdeal_eq_bot]; infer_instance
  haveI : IsAlgClosed (ResidueField k) := .of_ringEquiv k _ (.ofBijective (residue k) ⟨(residue k).injective, Ideal.Quotient.mk_surjective⟩)
  obtain ⟨u, u1, hUMulBound⟩ := hUniformCover (hPrimeCase ⊤ μ) k (iterateFrobenius k p n) (p ^ n) 1 (hp.two_le.trans (Nat.le_self_pow n0.ne' p))
    (SecondAuxIndex.withinBounds_top_of_factorial (un c'' (hCoverConstant.trans (fieldConstruction_mono h (by omega))))) (fun a => by simp [iterateFrobenius_def]) ⟨isUnit_one, fun y => by simp⟩
    (fun i j o => by rw [not_not.1 (mt one_apply_ne o)]) g' g1
  obtain ⟨hUCondition, u4⟩ := mem_top_and_level_of_mem_kernel ⊤ u u1
  rw [mul_one, one_mul] at hUMulBound
  exact ⟨u, ((sep u).1 hUCondition).1, (w u).2 u4, ((sep u).1 hUCondition).2, (congrArg (· * g) hUMulBound.symm).trans (by rw [mul_assoc, mul_eq_one_comm.1 g2, mul_one])⟩
theorem exists_bounded_graded_lie_model (o : RectangleKernelExistence) (D : Datum2) (hR : ScaleAtLeast65536 R) (c : D.n ≤ R) (e : A 1 R ≤ b) :
    ∃ (s : normProduct.GradedPairingData) (l : ℕ) (H : WeightedLieData s.N l), ∃ ν 𝒬 E₀, C.BoundedGradedLieData b s H ν 𝒬 ∧ CompatibleData D s E₀ := by
  obtain ⟨s, l, H, ν, -, E, ⟨⟨d1, σ, d2⟩, -⟩, hESpec, ⟨f1, f2, hFamilyBound, hFamilyConstraint, hFamilySpec⟩, hOutputBound⟩ := o D
  have h := ninety_nine_le_of_large hR
  obtain ⟨H', w, σ', sz, β, u, sh, hm⟩ := exists_conjugate_standard_model σ ((f1 ▸ E.rank_le_width).trans c) h
  obtain ⟨β', i⟩ := u.exists_right_inv
  have u' := isUnit_det_of_left_inverse i
  have t : ∀ a j, β' a j ≠ 0 → s.w j = s.w a := fun a j z => Fin.ext (Int.natCast_inj.1 (by
    rw [d2, d2, not_not.1 (mt (SecondAuxIndex.WittMultiIndex.inv2 (H := H) (w := .refl _) (fun i j r => sh i j (sub_ne_zero.2 r)) i a j) z)]; rfl))
  have k : ∀ a (M M' : Matrix (Fin s.N) (Fin D.n) ℂ), (∀ j, s.w j = s.w a → M j = M' j) → (β' * M) a = (β' * M') a := fun a M M' z =>
    funext fun x => by
      rw [mul_apply, mul_apply]
      exact Finset.sum_congr rfl fun j _ => (em (β' a j = 0)).elim (fun r => by rw [r, zero_mul, zero_mul]) fun r => by rw [z j (t a j r)]
  rw [← w] at d2
  have inducedMap : ∀ a j k, H'.L.c a k j ≠ 0 → (s.w k : ℕ) + 1 = s.w a + s.w j := fun a j k z => by
    have := d2 k
    rw [H'.inducedMap _ _ _ z, add_dotProduct] at this
    have := d2 a
    have := d2 j
    omega
  obtain ⟨𝒬, q⟩ := bounded_graded_data_of_weights (s := ⟨s.N, H'.L, s.w, inducedMap, s.m, s.low⟩) ⟨rfl, σ', d2⟩ (hR.trans (exponent_le_slotDegree h)) sz (((tensor_pow_monotone.iterate 6 (tower_le_level_two h)).trans ((iterate_tower_level_add 6 2).le.trans (iterate_le_A_one_of_large hR))).trans e)
  refine ⟨⟨s.N, H'.L, s.w, inducedMap, s.m, s.low⟩, l, H', ν, 𝒬, β' * E, q, hESpec, ⟨(rank_mul_eq_right_of_isUnit_det _ _ u').trans f1, bracket_morphism_iff_ad.1 (((bracket_morphism_iff_ad.2 hm).inv2 i).mul (bracket_morphism_iff_ad.2 (d1 ▸ f2))),
    fun x => by rw [← hFamilyBound, ← mulVec_mulVec, (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 u')).eq_iff' (mulVec_zero _)],
    by rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ u', hFamilyConstraint], fun a => ⟨fun z => ?_, fun z => ?_⟩⟩, ?_⟩
  · exact (congrFun (Matrix.mul_assoc β' E _) a).trans ((k a (E * D.bracket2 D.y₀) 0 fun j r => (hFamilySpec j).1 (r.trans_ne z)).trans (congrFun (Matrix.mul_zero β') a))
  · exact (congrFun (Matrix.mul_assoc β' E _) a).trans (k a (E * D.pm D.y₀) E fun j r => (hFamilySpec j).2 (r.trans z))
  · change β' * E * (-Complex.I • D.complexAdjoint D.y₀) = intervalGrading s ℂ * (β' * E)
    rw [Matrix.mul_assoc, hOutputBound, ← Matrix.mul_assoc, ← Matrix.mul_assoc, intervalGrading, mul_diagonal_comm_iff.2 fun a j z => by rw [t a j z]]

end PureShimuraBounds2.FiniteGrowthAlgebra
