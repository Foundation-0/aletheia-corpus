/- Reading edition
Constructs a holomorphic section whose squared norm times a Gram factor equals a power of
the imaginary-part determinant, and proves an integrality statement for skew matrices with
cubic relation.
-/

import P.SpecialPoints.C.CoreStatementInterfaces
import P.PureShimura.A.AutomorphyFactorsAndProjectorDeterminants

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.R
open Matrix Complex PureShimura2.L
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient periodGraphInclusion toR intToRat intMatrixToReal2 IsInfinitesimallySymplectic conjugateTauMatrix complex_structure_properties gram_bounds)
open Siegel2.GaloisActionOnDomainPoints (local_rules)
open W (IsBoundedAlgebraic HasBoundedRepresentative IsTrivialOn realSquareMatrix reindexRat IsReduced2 isIrreducibleDatum hasBoundedDenominator)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix)
open Siegel2.ThetaAndLieBounds.T (intMatrixToReal_mul3)
variable {D : Datum2} {g B : ℕ} {q : ℚ} {l : SquareMatrix D.n ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {y : Vec2 D.n ℝ}

theorem exists_holomorphic_det_section (k : ModelDimensionFormula) (h : ApproximableFamily D l r τ B q) (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) {p b : ℕ} (e : (2 * q : ℝ) * b = p) :
    ∃ 𝒥, D.IsHolomorphicAtIdentity 𝒥 ∧ ∀ x ∈ IsTrivialOn D (realSquareMatrix l), ‖𝒥 x‖ ^ 2 * blockMinGram D x ^ p = ((τ x).map im).det ^ b := by
  obtain ⟨f, f1, f2⟩ := hKer h k (conjugateTauMatrix (τ y))
  have hPointwiseSpec := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(blockMinGram D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.idx5 (tensor2 D y) x ^ p,
    EntrywiseAnalyticAt.P.holomorphic_div_pow ((HasLocalProductExpansion.holomorphic D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((HasLocalProductExpansion.holomorphic D).pow_mem f1 b)) (hVarMem _) hPointwiseSpec p, fun x hx => ?_⟩
  obtain ⟨ρ, hRhoSpec, -, n1, hRhoEq⟩ := exists_scale_relating_det_and_gram h hx hy
  have hDetPos := (signMatrix h hy).2.det_pos
  have hYCondition := fourPermutations hy.1
  have hNormPos := norm_pos_iff.2 (hPointwiseSpec x hx.1)
  replace hRhoEq := congrArg (· ^ b) hRhoEq
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast hRhoSpec.le, e, Real.rpow_natCast] at n1 hRhoEq
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.idx5 (tensor2 D y) x‖ ^ 2) ^ p * hRhoEq - (‖(τ x - conjugateTauMatrix (τ y)).det‖ ^ 2) ^ b * n1
theorem integral_of_cubic_skew (sp : ComplexStructureAlgebraicBound) {ι : Type} [Fintype ι] [DecidableEq ι] {Q A : Matrix ι ι ℝ} {U : Set (Matrix ι ι ℤ)} (hQ : Q.PosDef)
    (hA : A ^ 3 = -A) (hs : A ∈ Submodule.span ℝ (intMatrixToReal2 '' U))
    (hU : ∀ u ∈ U, (∀ u' ∈ U, u * u' = u' * u) ∧ (intMatrixToReal2 u)ᵀ * Q = -(Q * intMatrixToReal2 u)) : IsSeparatelyHolomorphic genericFiberMap.toSubring (I • local_rules A) := by
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (intMatrixToReal2 '' U)
  choose V v1 v2 using f1
  obtain ⟨T, hT⟩ := (Set.finite_range fun p : _ × ι × ι => |(V p.1 p.2.1 p.2.2 : ℝ)|).bddAbove
  refine ((exists_height_bound_reduction sp _).choose_spec ι Q A (Set.range V) 1 1 (max T 2) le_rfl (le_max_right _ _) (mul_one _) hQ hA (by
    rwa [← Set.range_comp, show intMatrixToReal2 ∘ V = f from funext v2, f2]) ?_).1
  rintro _ ⟨k, rfl⟩
  exact ⟨fun i j => by rw [one_mul, mul_one]; exact le_max_of_le_left (hT ⟨(k, i, j), rfl⟩),
    Set.forall_mem_range.2 fun k' => (hU _ (v1 k)).1 _ (v1 k'), (hU _ (v1 k)).2⟩
theorem transfer_statement (k : ModelDimensionFormula) (sp : ComplexStructureAlgebraicBound) : PureShimuraBounds2.B.ThetaCharacterExists := fun D g r τ B q y u h ⟨hy, u1, hUSpec2⟩ => by
  have fx : ∀ v : Vec2 D.n ℝ, realSquareMatrix 1 *ᵥ v = v := fun v => by rw [show realSquareMatrix 1 = 1 from realMatrix_one, one_mulVec]
  replace hy : y ∈ IsTrivialOn D (realSquareMatrix 1) := ⟨hy, fx y⟩
  obtain ⟨𝒥, a, e⟩ := exists_holomorphic_det_section k h hy (p := 2 * q) (b := 1) (by simp)
  replace e := fun x hx => (e x hx).trans (one_mul _).symm
  refine ⟨𝒥, ⟨a, holomorphic h k⟩, ⟨1, one_pos, e⟩, fun γ m δ c1 c2 hDeltaSpec x hx => ?_⟩
  obtain ⟨B₀, hB⟩ := EntrywiseAnalyticAt.P.eventual_base_mem (D := D)
  obtain ⟨C', P⟩ := exists_compatible_forms_of_norm_identity h hB k a one_pos e
  obtain ⟨A, hA⟩ := T.clear (α := of u) fun i j => Finset.dvd_prod_of_mem (fun p : Fin D.n × Fin D.n => (u p.1 p.2).den)
    (Finset.mem_univ (i, j))
  have hDenProdNeZero : ((∏ p : Fin D.n × Fin D.n, (u p.1 p.2).den : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_pos fun _ _ => Rat.den_pos _).ne'
  generalize ∏ p : Fin D.n × Fin D.n, (u p.1 p.2).den = N at hA hDenProdNeZero
  have z : ∀ k, frameZeroSet (A k) = (N : ℝ) • countable_algebraicClosure_rat (u k) := fun k => funext fun i => by
    simpa [frameZeroSet, countable_algebraicClosure_rat, matrixCentralizer] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hA k) i)
  have hAdPairZero : ∀ k l, ad D.L ℝ (frameZeroSet (A k)) *ᵥ frameZeroSet (A l) = 0 := fun k l => by
    rw [z, z, ad_smul, smul_mulVec, mulVec_smul, ad_cast_mulVec_cast, u1]; ext; simp [countable_algebraicClosure_rat]
  have hYMemSpan : y ∈ Submodule.span ℝ (frameZeroSet '' Set.range A) := Submodule.span_le.2 (by
    rintro _ ⟨k, rfl⟩
    exact (Submodule.smul_mem_iff _ hDenProdNeZero).1 (Submodule.subset_span ⟨_, ⟨k, rfl⟩, z k⟩)) hUSpec2
  have hAdYZero : ∀ k, ad D.L ℝ y *ᵥ frameZeroSet (A k) = 0 := fun k => by
    rw [ad_mul_vec_antisymm, neg_eq_zero]
    exact LinearMap.mem_ker (f := (ad D.L ℝ (frameZeroSet (A k))).mulVecLin).1 (Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact hAdPairZero k l) hYMemSpan)
  obtain ⟨m', V, R, hVRSpec, -⟩ := exists_bounded_data h
  obtain ⟨T, hT⟩ := (Set.finite_range fun k => hPolar D y (frameZeroSet (A k))).bddAbove
  obtain ⟨U', hUSpec, hUBound⟩ := exists_commuting_span_bounded_height h hVRSpec hy (T := max (max T 2) (max m' (B + ((q : ℚ) : ℝ)))) (k := 1) (U := Set.range A) ⟨hYMemSpan, by
    rintro _ ⟨k, rfl⟩
    exact ⟨fx _, hAdYZero k, (hT ⟨k, rfl⟩).trans (by simp), Set.forall_mem_range.2 (hAdPairZero k)⟩⟩ (by simp) (by simp) (by simp)
  obtain ⟨tauWitness, -, hTauWitnessSpec, -⟩ := (complex_structure_properties g).1 _ (signMatrix h hy)
  refine automorphy_factor_transform h hB P hy ?_ (integral_of_cubic_skew sp hTauWitnessSpec (by rw [pow_three, tauWitness, mul_neg_one]) hUSpec fun A a => ⟨(hUBound A a).2.2.2, ?_⟩) ⟨(γ, δ), m, c1, c2, hDeltaSpec⟩ hx
  · rw [iSmulAd, ad_complexify]
    refine integral_of_cubic_skew sp (U := ad D.L ℤ '' Set.range A) (hodgeMetric_posDef2 (mem_periods_of_mem_domain hy.1)) (mem_periods_of_mem_domain hy.1).1
      (Submodule.mem_comap (f := adLinear D.L ℝ).1 (Submodule.span_le.2 ?_ hYMemSpan)) ?_
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (ad_cast2 a).symm⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact intCast_matrix_injective (by rw [intMatrixToReal_mul3, intMatrixToReal_mul3, ← ad_cast2, ← ad_cast2, ← sub_eq_zero, ← ad_bracket_eq_commutator, hAdPairZero, ad_zero])
    · have := ad_bracket_eq_commutator (L := D.L) y (frameZeroSet (A k))
      rw [hAdYZero, ad_zero] at this
      rw [← ad_cast2, PureShimura2.L.extendModuli, twistMatrix]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (killingMatrix2 D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        ad_transpose_killing (L := D.L) (frameZeroSet (A k)) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have : _ = _ := (hUBound A a).1
    rw [Siegel2.extendModuli]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * hcLe2 (τ y) - J (Fin g) ℝ * (hUBound A a).2.1

end PureShimura2.SubdataAndModularForms.R
