/- Reading edition
Proves injectivity of integer matrix casts and shows that small torsion vector families
yield commuting symplectic integer matrices of bounded height spanning the period matrix,
then assembles the torsion branch.
-/

import P.PureShimura.T.TraceFormAndKillingPairBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.R
open Matrix Complex PureShimura2.L
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient periodGraphInclusion toR intToRat intMatrixToReal2 IsInfinitesimallySymplectic conjugateTauMatrix complex_structure_properties gram_bounds)
open Siegel2.GaloisActionOnDomainPoints (local_rules)
open W (IsBoundedAlgebraic HasBoundedRepresentative IsTrivialOn realSquareMatrix reindexRat IsReduced2 isIrreducibleDatum hasBoundedDenominator)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix)
open Siegel2.ThetaAndLieBounds.T (intMatrixToReal_mul3 intMatrixToReal_inv_mul toR_intCast2 up)
open W (SubFamily)
open PureShimura2.SubdataAndModularForms.T (doubleCoverPoly clear)
variable {D : Datum2} {g B : ℕ} {q : ℚ} {l : SquareMatrix D.n ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {x y v : Vec2 D.n ℝ} {T : ℝ}
  {m : ℕ} {V : SquareMatrix D.n ℤ} {R : Fin D.n → MatrixFamily g ℤ}

theorem intCast_matrix_injective {κ : Type} {A A' : Matrix κ κ ℤ} (h : intMatrixToReal2 A = intMatrixToReal2 A') : A = A' :=
  Matrix.ext fun i j => Int.cast_injective (α := ℝ) (congrFun (congrFun h i) j)
theorem castVector_sum_smul {a : ℕ} {κ : Type} [Fintype κ] (c : κ → ℤ) (b : κ → Vec2 a ℤ) : frameZeroSet (∑ i, c i • b i) = ∑ i, (c i : ℝ) • frameZeroSet (b i) :=
  funext fun j => by simp [frameZeroSet, countable_algebraicClosure_rat, matrixCentralizer]
theorem global_construction_of_inputs {U : RationalSubspace D.n} (a : D.IsAdmissibleExtension U y) (b : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.partner y) (s : D.sd y = 0) :
    ∀ u ∈ project2 U, ∀ u' ∈ project2 U, ad D.L ℝ u *ᵥ u' = 0 := by
  have c := bracket_mem_of_generators (L := D.L) fun x m x' m' => cast_mem_realSpan (b x m x' m')
  have z : project2 (D.partner y) ⊓ D.pp y = ⊥ := Submodule.finrank_eq_zero.1 ((finrank_inf_pp_eq_two_mul (compatible_of_admissible (admissible_minimal_subspace a.1))).trans (congrArg (2 * ·) s))
  have k : ∀ u ∈ project2 U, ad D.L ℝ y *ᵥ u = 0 := fun u m => z.le ⟨c y a.2.2 u m, u, rfl⟩
  have e : D.partner y ≤ D.lieCenter U := sInf_le ⟨fun x m x' m' => mem_centralizer_iff2.2 fun w n => by
    rw [base_scale_input, mem_centralizer_iff2.1 m w n, mem_centralizer_iff2.1 m' w n, ad_zero, zero_mulVec, mulVec_zero, add_zero],
    mem_realSpan_centralizer_iff.2 fun u m => by rw [ad_mul_vec_antisymm, k u m, neg_zero]⟩
  refine fun u m u' m' => eq_zero_of_domainPairMatrix_eq_zero a.1 ?_
  rw [domainPairMatrix_eq_neg_killing (k (ad D.L ℝ u *ᵥ u') (realSpan_isSub a.2.1 u m u' m')), killing_ad_mulVec_left, mem_realSpan_centralizer_iff.1 (realSpan_le_realSpan_iff.2 e (c u m u' m')) u m, mulVec_zero, dotProduct_zero,
    neg_neg]
variable (D l) in
def DiagonalTorsion (y : Vec2 D.n ℝ) (T : ℝ) (U : Set (Vec2 D.n ℤ)) : Prop := y ∈ Submodule.span ℝ (frameZeroSet '' U) ∧ ∀ u ∈ U, realSquareMatrix l *ᵥ frameZeroSet u = frameZeroSet u ∧
  ad D.L ℝ y *ᵥ frameZeroSet u = 0 ∧ hPolar D y (frameZeroSet u) ≤ T ∧ ∀ u' ∈ U, ad D.L ℝ (frameZeroSet u) *ᵥ frameZeroSet u' = 0
theorem tor (nu : NumericalBounds) (periodInput2 : boundedIntegralKernelStatement) (n : ℕ) : ∃ c : ℕ, ∀ (D : Datum2) g l r τ B q m V R y (Z : ℕ) (T : ℝ) (P : IntGL D.n), D.n ≤ n →
    ApproximableFamily (g := g) D l r τ B q → residualTerm2 l r m V R → y ∈ IsTrivialOn D (realSquareMatrix l) → SubFamily D Z y → 2 ≤ T → D.n ≤ T → m ≤ T → Z ≤ T →
    (∀ i, hPolar D y (frameZeroSet (P.1ᵀ i)) ≤ T) → ∃ U, DiagonalTorsion D l y (T ^ c) U := by
  obtain ⟨c₀, periodInput2⟩ := exists_uniform_bound_le2 periodInput2 n
  obtain ⟨c₁, -, nu⟩ := nu n
  refine ⟨1 + (6 * c₀ + (1 + (6 * c₀ + 3))), fun D g l r τ B q m V R y Z T P n1 h z hy ⟨_, s, N, hNSpec, U, u1, hLeMul3, hThetaNorm, hMonodromy⟩ t t1 t2 hEstimate13 hP => ?_⟩
  obtain ⟨c, c1, periodInput2⟩ := periodInput2 D.n n1
  have cs := fun v w => ((nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2 v w).2
  have hCount := global_construction_of_inputs u1 hLeMul3 s
  choose b b1 b2 using fun i => hMonodromy (P.1ᵀ i)
  replace b1 : ∀ i, frameZeroSet (b i) ∈ project2 U := fun i => cast_mem_realSpan (b1 i)
  have hKerOrth : ∀ i, ∀ x ∈ project2 U, ((N : ℝ) • frameZeroSet (P.1ᵀ i) - frameZeroSet (b i)) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0 := fun i x m => LinearMap.mem_ker
    (f := dotProductBilin ℝ ℝ ((N : ℝ) • frameZeroSet (P.1ᵀ i) - frameZeroSet (b i)) ∘ₗ (killingMatrix2 D.L ℝ).mulVecLin).1 (realSpan_le_iff.2 (fun x m => by
      have := congrArg (Rat.cast : ℚ → ℝ) (b2 i x m)
      change ((N : ℝ) • frameZeroSet (P.1ᵀ i) - frameZeroSet (b i)) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat x = 0
      simpa [frameZeroSet, countable_algebraicClosure_rat, matrixCentralizer, dotProduct, mulVec, killingMatrix2] using this) m)
  have N2 : (N : ℝ) ≤ T := (Nat.cast_le.2 hNSpec).trans hEstimate13
  have hDeltaLe : ∀ i, hPolar D y (frameZeroSet (b i)) ≤ T ^ 3 := fun i => by
    have e := hKerOrth i _ (b1 i)
    have := cs (frameZeroSet (P.1ᵀ i)) (frameZeroSet (b i))
    rw [sub_dotProduct, smul_dotProduct, ← neg_eq_iff_eq_neg.2 (domainPairMatrix_eq_neg_killing (hCount y u1.2.2 _ (b1 i))), smul_eq_mul] at e
    refine (domainPairMatrix_nonneg2 hy.1 (frameZeroSet (b i))).eq_or_lt.elim (fun o => o ▸ by positivity) fun o => le_of_mul_le_mul_right ?_ o
    calc _ = N ^ 2 * (frameZeroSet (P.1ᵀ i) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ frameZeroSet (b i)) ^ 2 := by
          linear_combination (hPolar D y (frameZeroSet (b i)) - N * (frameZeroSet (P.1ᵀ i) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ frameZeroSet (b i))) * e
      _ ≤ T ^ 2 * (T * hPolar D y (frameZeroSet (b i))) := by
          gcongr
          exact this.trans (mul_le_mul_of_nonneg_right (hP i) o.le)
      _ = _ := by ring
  obtain ⟨ρ, e0⟩ : ∃ ρ : Fin D.n → Vec2 D.n ℤ, ∀ j i, (ρ j i : ℝ) = m * frameZeroSet (P.1ᵀ j) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ (realSquareMatrix l *ᵥ frameZeroSet (b i) - frameZeroSet (b i)) :=
    ⟨fun j i => P.1ᵀ j ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ V *ᵥ b i - 2 * m * P.1ᵀ j ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ b i, fun j i => by
      rw [Int.cast_sub, Int.cast_mul, ← killing_pairing_intCast, ← killing_pairing_intCast, castVec_mulVec2, show V.map _ = _ from z.hV]
      simp only [smul_mulVec, add_mulVec, one_mulVec, mulVec_smul, mulVec_add, mulVec_sub, dotProduct_smul, dotProduct_add,
        dotProduct_sub, smul_eq_mul]
      push_cast
      ring⟩
  have w : ∀ x : Vec2 D.n ℝ, (∀ s ∈ Set.range ρ, frameZeroSet s ⬝ᵥ x = 0) ↔ realSquareMatrix l *ᵥ ∑ i, x i • frameZeroSet (b i) = ∑ i, x i • frameZeroSet (b i) := fun x => by
    have : ∀ j, frameZeroSet (ρ j) ⬝ᵥ x = m * frameZeroSet (P.1ᵀ j) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ (realSquareMatrix l *ᵥ ∑ i, x i • frameZeroSet (b i) - ∑ i, x i • frameZeroSet (b i)) := fun j => by
      rw [mulVec_sum, ← Finset.sum_sub_distrib, mulVec_sum, dotProduct_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mulVec_smul, ← smul_sub, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_left_comm, ← e0, mul_comm, frameZeroSet, countable_algebraicClosure_rat, matrixCentralizer, Rat.cast_intCast]
    simp only [Set.forall_mem_range, this, mul_eq_zero_iff_left (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne')]
    refine ⟨fun k => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero _ fun v => ?_)),
      fun k j => by rw [k, sub_self, mulVec_zero, dotProduct_zero]⟩
    obtain ⟨c, rfl⟩ := exists_coords_in_basis P v
    rw [dotProduct_comm, sum_dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [smul_dotProduct, k, smul_zero]
  obtain ⟨v, v1, v2, -⟩ := periodInput2 ⌊T ^ 4⌋₊ (Set.range ρ) (by
    rintro _ ⟨j, rfl⟩ i
    have k : ∀ u, hPolar D y u ≤ T ^ 3 → |frameZeroSet (P.1ᵀ j) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ u| ≤ T ^ 2 := fun u h =>
      abs_le_pow_of_sq_le t ((cs _ _).trans (mul_le_pow_add8 (i := 1) (j := 3) t ((hP j).trans_eq (pow_one T).symm) h (domainPairMatrix_nonneg2 hy.1 u)))
    rw [Int.natCast_floor_eq_floor (by positivity), Int.le_floor, Int.cast_abs, e0, abs_mul, Nat.abs_cast, mulVec_sub, dotProduct_sub]
    exact mul_le_pow_add8 t (t2.trans_eq (pow_one T).symm) ((abs_sub _ _).trans ((add_le_add (k _ ((pair_form_invariant_of_fixed h hy _).trans_le (hDeltaLe i))) (k _ (hDeltaLe i))).trans
      (two_pow_mono t 2))) (abs_nonneg _))
  have v3 : ∀ j i, |(v j i : ℝ)| ≤ T ^ (6 * c₀) := fun j i => le_trans (by exact_mod_cast (v1 j).1 i)
    ((up t (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) c).trans (pow_le_pow_of_le6 t (by omega)))
  have hCombMem : ∀ j, frameZeroSet (∑ i, v j i • b i) ∈ project2 U := fun j => Set.mem_of_eq_of_mem (castVector_sum_smul (v j) b)
    (sum_mem fun i _ => Submodule.smul_mem _ _ (b1 i))
  have hCombEq : ∀ j, frameZeroSet (∑ i, v j i • b i) = ∑ i, frameZeroSet (v j) i • frameZeroSet (b i) := fun j => (castVector_sum_smul _ _).trans (by simp only [frameZeroSet, countable_algebraicClosure_rat, matrixCentralizer, Rat.cast_intCast])
  refine ⟨Set.range fun j => ∑ i, v j i • b i, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := exists_coords_in_basis P y
    have m1 := sub_mem (Submodule.smul_mem _ (N : ℝ) u1.2.2) (sum_mem (t := Finset.univ) fun i _ => Submodule.smul_mem _ (c i) (b1 i))
    have e : (N : ℝ) • y = ∑ i, c i • frameZeroSet (b i) := sub_eq_zero.1 (eq_zero_of_domainPairMatrix_eq_zero hy.1 (by
      rw [domainPairMatrix_eq_neg_killing (hCount y u1.2.2 _ m1), neg_eq_zero]
      nth_rw 1 [hc]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, hKerOrth i _ m1, smul_zero]))
    refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 hThetaNorm.ne')).1 (Set.mem_of_eq_of_mem e (Submodule.mem_comap
      (f := Fintype.linearCombination ℝ fun i => frameZeroSet (b i)).1 (Submodule.span_le.2 ?_ (v2 c ((w c).2 (by rw [← e, mulVec_smul, hy.2]))))))
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨j, rfl⟩, hCombEq j⟩
  rintro _ ⟨j, rfl⟩
  refine ⟨(hCombEq j).symm ▸ (w _).1 fun s hs => ?_, hCount y u1.2.2 _ (hCombMem j), ?_, Set.forall_mem_range.2 fun i => hCount _ (hCombMem j) _ (hCombMem i)⟩
  · simpa [frameZeroSet, countable_algebraicClosure_rat, matrixCentralizer, dotProduct] using congrArg (Int.cast : ℤ → ℝ) ((v1 j).2 s hs)
  have hSumBound : ∀ (f : Fin D.n → ℝ) k, (∀ i, |f i| ≤ T ^ k) → |∑ i, v j i * f i| ≤ T ^ (1 + (6 * c₀ + k)) := fun f k h =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (abs_mul _ _).trans_le
      (mul_le_pow_add8 t (v3 j i) (h i) (abs_nonneg _))).trans (by
        rw [nsmul_eq_mul, Finset.card_fin]; exact mul_le_pow_add8 t (t1.trans_eq (pow_one T).symm) le_rfl (by positivity)))
  rw [domainPairMatrix_eq_neg_killing (hCount y u1.2.2 _ (hCombMem j)), castVector_sum_smul]
  simp only [mulVec_sum, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  simp only [dotProduct_sum, mulVec_smul, dotProduct_smul, smul_eq_mul]
  exact (neg_le_abs _).trans (hSumBound _ _ fun i => hSumBound _ _ fun i' => abs_le_pow_of_sq_le t ((cs _ _).trans (mul_le_pow_add8 t (hDeltaLe i) (hDeltaLe i') (domainPairMatrix_nonneg2 hy.1 _))))
theorem exists_commuting_span_bounded_height (h : ApproximableFamily D l r τ B q) (z : residualTerm2 l r m V R) (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) {U : Set (Vec2 D.n ℤ)} {k : ℕ} (u : DiagonalTorsion D l y (T ^ k) U)
    (t : 2 ≤ T) (t1 : m ≤ T) (t2 : B + q ≤ T) : ∃ U' : Set (MatrixFamily g ℤ), hcLe2 (τ y) ∈ Submodule.span ℝ (intMatrixToReal2 '' U') ∧ ∀ A ∈ U',
      IsInfinitesimallySymplectic (intMatrixToReal2 A) ∧ hcLe2 (τ y) * intMatrixToReal2 A = intMatrixToReal2 A * hcLe2 (τ y) ∧ ((symplecticTrace A : ℤ) : ℝ) ≤ T ^ (1 + (2 + k)) ∧ ∀ A' ∈ U', A * A' = A' * A := by
  obtain ⟨Z, hTraceBounds, hZProp⟩ := lieCenter h
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  have k1_2 : ∀ a ∈ U, ∀ A ∈ Z, A * hControl5 R a = hControl5 R a * A := fun a m A m' => intCast_matrix_injective (by
    rw [intMatrixToReal_mul3, intMatrixToReal_mul3, z.hR, mul_smul_comm, smul_mul_assoc, (hTraceBounds A m').2.2.2 _ (u.2 a m).1])
  refine ⟨_, (hZProp y hy).2 m V R z U u.1, ?_⟩
  rintro A (⟨a, m, rfl⟩ | m)
  · obtain ⟨a1, a2, a3, hMemProp⟩ := u.2 a m
    obtain ⟨b1, b2⟩ := z.digitIndex h hy a1
    have c : hcLe2 (τ y) * intMatrixToReal2 (hControl5 R a) = intMatrixToReal2 (hControl5 R a) * hcLe2 (τ y) := by rw [z.hR, mul_smul_comm, smul_mul_assoc, commute_of_ad_zero h hy a1 a2]
    refine ⟨b1, c, (trace_form_eq_int_of_commute (signMatrix h hy) b1 c).ge.trans (b2.trans (mul_le_pow_add8 t (t2.trans_eq (pow_one T).symm) (mul_le_pow_add8 t (pow_le_pow_left₀
      (Nat.cast_nonneg _) t1 2) a3 (domainPairMatrix_nonneg2 hy.1 _)) (mul_nonneg (sq_nonneg _) (domainPairMatrix_nonneg2 hy.1 _)))), ?_⟩
    rintro A' (⟨a', m', rfl⟩ | m')
    · have := (h.lie _ _ a1 (u.2 a' m').1).2
      rw [hMemProp a' m', rho_linear_apply, rho_linear_apply, rho_linear_apply, map_zero, sub_eq_zero] at this
      exact intCast_matrix_injective (by rw [intMatrixToReal_mul3, intMatrixToReal_mul3, z.hR, z.hR, smul_mul_smul_comm, smul_mul_smul_comm, this])
    · exact (k1_2 a m A' m').symm
  · refine ⟨(hTraceBounds A m).2.1, (hZProp y hy).1 A m, le_trans (by exact_mod_cast (hTraceBounds A m).2.2.1) (le_trans (a := (B : ℝ)) (by linarith)
      (le_self_pow₀ (one_le_two.trans t) (by omega))), ?_⟩
    rintro A' (⟨a', m', rfl⟩ | m')
    exacts [k1_2 a' m' A m, (hTraceBounds A m).1 A' m']
theorem inj (h : ApproximableFamily D l r τ B q) : Set.InjOn τ (IsTrivialOn D (realSquareMatrix l)) := fun x hx y hy e => by
  have d := biquadratic_eval_difference_bounds h hx hy
  rw [e, sub_self, eq_comm, smul_eq_zero_iff_right two_ne_zero] at d
  have f : realSquareMatrix l *ᵥ (x - y) = x - y := by rw [mulVec_sub, hx.2, hy.2]
  have b := commutator_rhoLinear h hx f
  rw [d, mul_zero, zero_mul, sub_self, eq_comm, smul_eq_zero_iff_right two_ne_zero] at b
  have t := (h.trace_height_bound x hx _ (fixed_ad_mulVec h hx.2 f)).1 ⟨_, rfl⟩
  rw [rho_linear_apply, b, zero_pow two_ne_zero, trace_zero, eq_comm, mul_eq_zero_iff_left (by exact_mod_cast h.inv.2.2.2.2.ne')] at t
  replace t := eq_zero_of_domainPairMatrix_eq_zero hx.1 t
  rw [mulVec_sub, ad_mulVec_self, zero_sub, neg_eq_zero] at t
  exact coord_injective_on_domain hy.1 hx.1 hy.1 ((coeff_monomial_sum_of_not_mem t).trans (coeff_monomial_sum_of_not_mem (ad_mulVec_self y)).symm)

theorem torsion_branch_assembly (k : ModelDimensionFormula) : PeriodMapPropertiesAssembly := fun hCore nu hCoordDependence periodInput2 n g q => by
  obtain ⟨c, reduction_statement⟩ := reduction_statement hCore hCoordDependence n g q
  obtain ⟨c', tr⟩ := tor nu periodInput2 n
  refine ⟨c * (1 + (2 + c')), fun D l r τ B n1 s1 k1_2 h => ⟨holomorphic h k, inj h, fun y hy => ⟨fun x hx => ?_, fun Z hZMem => ?_⟩⟩⟩
  · have e := eq_mul_quotient_of_mul_zero ((Matrix.mul_assoc _ _ _).trans (period_transform_annihilated h hx hy))
    refine ⟨_, left_ne_zero_of_mul (b := (periodGraphQuotient (τ y) * ((1 - coordinateLinearMap r (D.co y x)) * fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g) :) :).det) ?_, e⟩
    rw [← det_mul, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + _),
      mul_eq_one_comm.1 (low h hy (coordinates_fixed h hx hy).1 (coordinates_fixed h hx hy).2).2, Matrix.one_mul, periodGraphQuotient, fromCols_mul_fromRows]
    simp
  obtain ⟨m, V, R, z, reduction_statement⟩ := reduction_statement D l r τ B n1 s1 k1_2 h
  obtain ⟨⟨t, t1, t2, hEstimate13, hTCond⟩, reduction_statement⟩ := reduction_statement Z
  obtain ⟨P, δ, reduction_statement⟩ := reduction_statement y hy hZMem
  refine ⟨⟨δ, fun i j => (reduction_statement.hIndexJ i j).trans ((le_self_pow₀ (one_le_two.trans t) (by omega)).trans_eq (pow_mul _ _ _).symm)⟩, fun s => ?_⟩
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 hEstimate13 reduction_statement.hP
  obtain ⟨U', u1, hLeMul3⟩ := exists_commuting_span_bounded_height h z hy u t t2 hTCond
  exact ⟨U', u1, fun A a => ⟨symplectic_cast_iff.1 (hLeMul3 A a).1, by exact_mod_cast (hLeMul3 A a).2.2.1.trans_eq (pow_mul _ _ _).symm, (hLeMul3 A a).2.2.2⟩⟩

end PureShimura2.SubdataAndModularForms.R
