/- Reading edition
Shows trace pairing nondegeneracy on spans of monoids, integrality and principal-level
criteria for congruence set elements from l-adic norms, and combines several hypotheses to
bound proper closed invariant subsets.
-/

import P.PureShimura.B.BoundedOrbitSubspacesPAdic

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers
open Matrix Filter Topology PureShimura2.L PureShimura2.E.TorsionApproximation PureShimura2.Z.logT
open PureShimura2.E (UniformResiduesBelowDepth FormAlgebra toPadicSquareMatrix)
open PureShimura2.Transfer4 (queryKey Lower2)
open PureShimura2.H (modularAction)
open PureShimura2.W (isIrreducibleDatum)
variable {n l M N : ℕ} {D : Datum2} {α β : SquareMatrix D.n ℚ}

theorem eq_zero_of_trace_mul_adjoint_eq_zero {H H' a : SquareMatrix n ℝ} (p : H.PosDef) (i : H * H' = 1) (e : (a * (H' * aᵀ * H)).trace = 0) : a = 0 := by
  obtain ⟨B, rfl⟩ : ∃ B : SquareMatrix n ℝ, H = Bᵀ * B := by
    open scoped MatrixOrder in exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.posSemidef.nonneg
  have hBHBt : B * H' * Bᵀ = 1 := mul_eq_one_comm.1 (by rwa [← mul_assoc])
  have hHBtB : H' * Bᵀ * B = 1 := by rw [mul_assoc]; exact mul_eq_one_comm.1 i
  have s : H'ᵀ = H' := left_inv_eq_right_inv (a := Bᵀ * B) (by
    rw [← transpose_one, ← i, transpose_mul, transpose_mul, transpose_transpose]) i
  have : B * a * (H' * Bᵀ) = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 (by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc,
      ← mul_assoc (H' * Bᵀ), ← mul_assoc (H' * Bᵀ), hHBtB, one_mul, mul_assoc, trace_mul_comm, ← e]
    simp only [mul_assoc])
  rw [← one_mul a, ← mul_one a, ← hHBtB, mul_assoc _ B, ← mul_assoc a, ← mul_assoc B, ← mul_assoc B, this, zero_mul, mul_zero]
theorem eq_zero_of_trace_orthogonal_span (S : Submonoid (SquareMatrix D.n ℚ)) (i : ∀ α ∈ S, D.EquivariantBasisChanges D α) (s : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ (S : Set (SquareMatrix D.n ℚ)))
    (m : α ∈ Submodule.span ℚ (S : Set (SquareMatrix D.n ℚ))) (e : ∀ β ∈ S, (α * β).trace = 0) : α = 0 := by
  obtain ⟨A, hA⟩ : ∃ A : Subalgebra ℚ (SquareMatrix D.n ℚ), ∀ a, a ∈ A ↔ a ∈ Submodule.span ℚ (S : Set (SquareMatrix D.n ℚ)) :=
    ⟨Algebra.adjoin ℚ S, fun a => by rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq]⟩
  have k := nonsing_inv_mul _ (killing_det_ne_zero (R := ℚ) D.mem).isUnit
  have m' : (killingMatrix2 D.L ℚ)⁻¹ * αᵀ * killingMatrix2 D.L ℚ ∈ A := by
    clear e
    induction m using Submodule.span_induction with
    | zero => simpa using zero_mem A
    | add a b _ _ p q => simpa only [transpose_add, mul_add, add_mul] using add_mem p q
    | smul c a _ p => simpa only [transpose_smul, mul_smul_comm, smul_mul_assoc] using A.smul_mem p c
    | mem a p =>
      have u : (killingMatrix2 D.L ℚ)⁻¹ * aᵀ * killingMatrix2 D.L ℚ * a = 1 := by rw [mul_assoc _ aᵀ, mul_assoc, transpose_killing_conj_eq (i a p), k]
      obtain ⟨b, hb⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (LinearMap.mulLeft ℚ
        (⟨a, (hA a).2 (Submodule.subset_span p)⟩ : A)) from fun x y z => Subtype.ext
          (((isUnit_iff_isUnit_det a).2 (isUnit_det_of_basisChange (i a p))).mul_left_cancel (congrArg Subtype.val z))) 1
      rw [left_inv_eq_right_inv u (congrArg Subtype.val hb)]
      exact b.2
  obtain ⟨A', a1, a2⟩ : ∃ A' : Subalgebra ℝ (SquareMatrix D.n ℝ), (∀ a ∈ A, ratMatrixCastHom ℝ a ∈ A') ∧ ∀ b ∈ A', (ratMatrixCastHom ℝ α * b).trace = 0 := by
    refine ⟨Algebra.adjoin ℝ (A.toSubmonoid.map (ratMatrixCastHom ℝ)), fun a p => Algebra.subset_adjoin ⟨a, p, rfl⟩, fun b p => ?_⟩
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at p
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ (ratMatrixCastHom ℝ α)))).2 ?_ p
    rintro _ ⟨a, q, rfl⟩
    have : (α * a).trace = 0 := (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ α))).2
      e ((hA a).1 q)
    exact (congrArg Matrix.trace (map_mul (ratMatrixCastHom ℝ) α a)).symm.trans ((map_sum (Rat.castHom ℝ) _ _).symm.trans
      ((congrArg _ this).trans (map_zero _)))
  have t : twistMatrix D.L D.y₀ ∈ A' := add_mem (one_mem _) (A'.smul_mem (pow_mem (show ad D.L ℝ D.y₀ ∈ A' by
    rw [ad_eq_ad_linear]
    exact (realSpan_le_iff (U := ⊤) (W := A'.toSubmodule.comap (adLinear D.L ℝ))).2 (fun x _ => show adLinear D.L ℝ (countable_algebraicClosure_rat x) ∈ A' by
      rw [← ad_eq_ad_linear, ad_rat_cast_real]; exact a1 _ ((hA _).2 (s x))) mem_realSpan_top) 2) 2)
  have e1 := a2 _ (mul_mem (mul_mem t (a1 _ m')) t)
  have hCriterion := congrArg (ratMatrixCastHom ℝ) (mul_eq_one_comm.1 k)
  rw [map_mul, map_mul, killingMatrix_mapMatrix] at e1
  rw [map_mul, map_one, killingMatrix_mapMatrix] at hCriterion
  refine Matrix.map_injective (f := Rat.castHom ℝ) Rat.cast_injective ((eq_zero_of_trace_mul_adjoint_eq_zero (H := -(killingMatrix2 D.L ℝ * twistMatrix D.L D.y₀))
    (H' := -(twistMatrix D.L D.y₀ * ratMatrixCastHom ℝ (killingMatrix2 D.L ℚ)⁻¹)) (a := ratMatrixCastHom ℝ α) D.mem.2 (by
      rw [neg_mul_neg, mul_assoc, ← mul_assoc (twistMatrix D.L D.y₀), involution_mul_self D.mem.1, one_mul, hCriterion]) ?_).trans (map_zero (ratMatrixCastHom ℝ)).symm)
  rw [neg_mul, neg_mul_neg, ← e1]
  simp only [mul_assoc]
  rfl

variable [Fact l.Prime]
theorem equivariant_of_mem_uniform (h : α ∈ UniformResiduesBelowDepth D l M) : D.EquivariantBasisChanges D α := basisChange_of_unit_det h.2.1.choose_spec.2.1.isUnit h.1.1 h.1.2
theorem mul_mem_uniform2 (h : α ∈ UniformResiduesBelowDepth D l M) (h' : β ∈ UniformResiduesBelowDepth D l M) : α * β ∈ UniformResiduesBelowDepth D l M := by
  obtain ⟨γ, m, e⟩ := (modular_uniform_below_budget l D M).mul_mem ⟨α, h, rfl⟩ ⟨β, h', rfl⟩
  rwa [show α * β = γ from Matrix.map_injective (f := Rat.castHom ℚ_[l]) Rat.cast_injective ((map_mul (ratMatrixCastHom ℚ_[l]) α β).trans e)]
theorem supportedOn_lowPair_of_mem (h : α ∈ UniformResiduesBelowDepth D l M) : Support2 (integersAwayFrom l) α := let ⟨_, _, _, _, a, _⟩ := (mem_congruence_iff2 (Fact.out : l.Prime).pos).1 h; a
theorem inv_mem_uniform2 (h : α ∈ UniformResiduesBelowDepth D l M) : α⁻¹ ∈ UniformResiduesBelowDepth D l M := by
  obtain ⟨-, α', B, i, a, a', b, e⟩ := (mem_congruence_iff2 (Fact.out : l.Prime).pos).1 h
  obtain rfl := inv_eq_right_inv i
  refine (mem_congruence_iff2 (Fact.out : l.Prime).pos).2 ⟨(basisChange_inv (equivariant_of_mem_uniform h)).2.2, α, -(B * α⁻¹), mul_eq_one_comm.1 i, a', a,
    fun p q => neg_mem (b.mul a' p q), ?_⟩
  generalize α⁻¹ = α' at i
  rw [e, add_mul, one_mul, smul_mul_assoc] at i
  rw [smul_neg, ← i, add_neg_cancel_right]
theorem exists_int_matrix_of_norm_le {A : SquareMatrix n ℚ} (h : Support2 (integersAwayFrom l) A) {c : ℚ} (m : c ∈ integersAwayFrom l) (d : ‖(c : ℚ_[l])‖ * ‖ratMatrixCastHom ℚ_[l] A‖ ≤ 1) : ∃ B, queryKey B = c • A := by
  choose B hB using fun i j => exists_int_of_norm_le_one (mul_mem m (h i j)) (by
    rw [Rat.cast_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left ((matrix_norm_le_iff (norm_nonneg _)).1 le_rfl i j) (norm_nonneg _)).trans d)
  exact ⟨of B, Matrix.ext fun i j => (hB i j).symm⟩
theorem exists_principal_of_norm_sub_one_le (c : M.Coprime l) (h : α ∈ UniformResiduesBelowDepth D l M) {j : ℕ} (d : ‖ratMatrixCastHom ℚ_[l] α - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ j) :
    ∃ γ ∈ D.level2 (M * l ^ j), castMap2 γ = α := by
  obtain ⟨-, -, B, -, -, -, b, e⟩ := (mem_congruence_iff2 (Fact.out : l.Prime).pos).1 h
  have q0 : (l : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  rw [e, map_add, map_one, add_sub_cancel_left, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
    Padic.norm_natCast_eq_one_iff.2 c.symm, one_mul] at d
  obtain ⟨S, hS⟩ := exists_int_matrix_of_norm_le b (c := ((l : ℚ) ^ j)⁻¹) ⟨j, 1, by rw [mul_inv_cancel₀ q0, Int.cast_one]⟩ (by
    rw [Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast, norm_inv, norm_pow]; exact (inv_mul_le_one₀ (pow_pos hrZeroCond j)).2 d)
  exact exists_mem_congruence_eq_one_add_smul (equivariant_of_mem_uniform h) ⟨S, hS⟩ (by
    rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_mul, Nat.cast_pow, mul_smul, smul_inv_smul₀ q0]; exact e)
theorem boundedStepSet_of_norm_bound {A : Set (SquareMatrix D.n ℚ)} {R : ℝ} (h : ∀ α ∈ A, α ∈ UniformResiduesBelowDepth D l M ∧ ‖ratMatrixCastHom ℚ_[l] α‖ ≤ R) : HasBoundedDenominators (l := l) A := by
  obtain ⟨j, a, b⟩ := ((eventually_norm_pow_mul_lt (l := l) R one_pos).and (eventually_norm_pow_mul_lt (l := l) (‖ratMatrixCastHom ℚ_[l] (killingMatrix2 D.L ℚ)⁻¹‖ * R * ‖ratMatrixCastHom ℚ_[l] (killingMatrix2 D.L ℚ)‖)
    one_pos)).exists
  refine ⟨j, fun α m => ?_⟩
  obtain ⟨u, r⟩ := h α m
  have k : ∀ {A : SquareMatrix D.n ℚ} {R : ℝ}, Support2 (integersAwayFrom l) A → ‖ratMatrixCastHom ℚ_[l] A‖ ≤ R → ‖(l : ℚ_[l])‖ ^ j * R < 1 →
      ∃ B, queryKey B = ((l ^ j : ℕ) : ℚ) • A := fun p q s => exists_int_matrix_of_norm_le p (natCast_mem _ _) (by
    rw [Rat.cast_natCast, Nat.cast_pow, norm_pow]; exact (mul_le_mul_of_nonneg_left q (by positivity)).trans s.le)
  obtain ⟨B, hB⟩ := k (supportedOn_lowPair_of_mem u) r a
  obtain ⟨B', hB'⟩ := k (supportedOn_lowPair_of_mem (inv_mem_uniform2 u)) (by
    rw [inv_eq_left_inv (A := α) (B := (killingMatrix2 D.L ℚ)⁻¹ * αᵀ * killingMatrix2 D.L ℚ) (by
      rw [mul_assoc _ αᵀ, mul_assoc, transpose_killing_conj_eq (equivariant_of_mem_uniform u), nonsing_inv_mul _ (killing_det_ne_zero D.mem).isUnit]), map_mul, map_mul]
    have hNonneg := (norm_nonneg _).trans r
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((matrix_norm_le_iff hNonneg).2 fun i j => (matrix_norm_le_iff hNonneg).1 r j i) (norm_nonneg _))) (norm_nonneg _))) b
  exact ⟨pow_pos (Fact.out : l.Prime).pos j, (isUnit_det_of_basisChange (equivariant_of_mem_uniform u)).ne_zero, B, B', hB, hB'⟩

theorem boundedStepSet_of_proper_closed (rowSchedule : scaleFactor5.RationalProjection2.spanCondition) (ta : KernelSquareTorsionApproximation) (bu : TraceBoundedMonoidBounded) (id : LatticeIndexBound) (s : isIrreducibleDatum D) (M0 : 0 < M) (c : M.Coprime l) {j : ℕ}
    (hCubeMul : 3 ∣ M * l ^ j) {𝒲} (cl : LinearGroup.approxClosure D (M * l ^ j) 𝒲) (ne : 𝒲.Nonempty) (hProper3 : 𝒲 ≠ D.X) :
    HasBoundedDenominators (l := l) {α ∈ UniformResiduesBelowDepth D l M | modularAction D α '' 𝒲 ⊆ 𝒲} := by
  have p0 := (Fact.out : l.Prime).pos
  have hMlPos : 0 < M * l ^ j := by positivity
  have lv : ∀ γ ∈ D.level2 (M * l ^ j), castMap2 γ ∈ UniformResiduesBelowDepth D l M ∧ modularAction D (castMap2 γ) '' 𝒲 ⊆ 𝒲 := fun γ g =>
    ⟨intCast_mem_residues_of_congruence p0 (LinearGroup.roundedWeight_le_scaled (dvd_mul_right _ _) g), Set.image_subset_iff.2 fun y m => cl.2.le ⟨γ, g, y, m, actOn_intCast_eq_arithmeticAction γ y⟩⟩
  obtain ⟨S, hS⟩ : ∃ S : Submonoid (SquareMatrix D.n ℚ), ∀ α, α ∈ S ↔ α ∈ UniformResiduesBelowDepth D l M ∧ modularAction D α '' 𝒲 ⊆ 𝒲 :=
    ⟨⟨⟨{α ∈ UniformResiduesBelowDepth D l M | modularAction D α '' 𝒲 ⊆ 𝒲}, fun a b => ⟨mul_mem_uniform2 a.1 b.1, Set.image_subset_iff.2 fun y m =>
      a.2 ⟨_, b.2 ⟨y, m, rfl⟩, (action_mul4 _ _ y).symm⟩⟩⟩, Set.mem_of_eq_of_mem cast_integral_matrix_one.symm (lv 1 (one_mem _))⟩, fun _ => Iff.rfl⟩
  have sp := ad_mem_span_congruence_sub_one rowSchedule (sourceSlot_of_hyp s) hMlPos hCubeMul
  obtain ⟨R, hR⟩ := bu ℚ_[l] D.n (S.map (ratMatrixCastHom ℚ_[l])) (fun a m e => Matrix.ext fun p q =>
      (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun₂ (eq_zero_of_trace_orthogonal_span S (fun α m => equivariant_of_mem_uniform ((hS α).1 m).1) (fun x =>
        Submodule.span_le.2 (by
          rintro _ ⟨γ, g, rfl⟩
          exact sub_mem (Submodule.subset_span ((hS _).2 (lv γ g))) (Submodule.subset_span (one_mem S))) (sp x)) (α := a.map φ) (by
        clear e
        induction m using Submodule.span_induction generalizing φ with
        | zero => exact Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => map_zero φ) (zero_mem _)
        | add a b _ _ u v => exact Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => map_add φ _ _) (add_mem (u φ) (v φ))
        | smul c a _ u => exact u (φ ∘ₗ LinearMap.mulLeft ℚ c)
        | mem a u =>
          obtain ⟨α, u, rfl⟩ := u
          exact Set.mem_of_eq_of_mem (Matrix.ext fun p q => (congrArg φ (Rat.smul_one_eq_cast ℚ_[l] _).symm).trans
            ((map_smul φ _ _).trans (mul_comm _ _))) (Submodule.smul_mem _ (φ 1) (Submodule.subset_span u))) fun β m => by
        refine Eq.trans ?_ ((congrArg φ (e _ ⟨β, m, rfl⟩)).trans (map_zero φ))
        simp only [Matrix.trace, diag, mul_apply, map_sum]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => (mul_comm _ _).trans ((map_smul φ _ _).symm.trans
          (congrArg φ ((Rat.smul_def _ _).trans (mul_comm _ _))))) p q) (by
    rintro _ ⟨α, m, rfl⟩
    obtain ⟨C, hC, C0⟩ : ∃ C : Submonoid (SquareMatrix D.n ℚ_[l]), (∀ g, g ∈ C ↔ ∀ ε > 0, ∃ α ∈ S, ‖ratMatrixCastHom ℚ_[l] α - g‖ < ε) ∧
        ratMatrixCastHom ℚ_[l] α ∈ C := ⟨(S.map (ratMatrixCastHom ℚ_[l])).topologicalClosure, fun g => Metric.mem_closure_iff.trans (forall₂_congr fun ε e =>
      ⟨fun ⟨_, ⟨α, m, e1⟩, d⟩ => ⟨α, m, by rwa [dist_comm, dist_eq_norm, ← e1] at d⟩,
        fun ⟨α, m, d⟩ => ⟨_, ⟨α, m, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩⟩), subset_closure ⟨α, m, rfl⟩⟩
    obtain ⟨ε, e, e1, hNearOne⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, harm D.L g → ‖g - 1‖ < ε → g ∈ C := by
      obtain ⟨ε, e, H⟩ := E.LevelThreeApproximation.exists_finite_valuation_conditions D l _ (LinearGroup.roundedWeight_le_scaled hCubeMul) sp
      refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 fun ε' e' => ?_⟩
      obtain ⟨g', i, -⟩ := exists_inverse_norm_le_one (d.trans_le (min_le_right _ _))
      obtain ⟨γ, m, d'⟩ := H g ⟨IsUnit.of_mul_eq_one _ i, a⟩ ((norm_lt_iff_entries e).1 (d.trans_le (min_le_left _ _))) ε' e'
      exact ⟨_, (hS _).2 (lv γ m), (norm_lt_iff_entries e').2 d'⟩
    have hNearInv : ∀ g, Lie.isAutomorphismMatrix D.L g → FormAlgebra ε g 1 → g ∈ C ∧ ∃ g' ∈ C, g * g' = 1 ∧ ‖g'‖ ≤ 1 := fun g a d => by
      replace d := (norm_lt_iff_entries e).2 d
      obtain ⟨g', i, -, n'⟩ := exists_inverse_norm_le_one (d.trans_le e1)
      refine ⟨hNearOne g a.2 d, g', hNearOne g' (harm.inv2 a.2 i) ?_, i, n'⟩
      rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
      exact (hProd5 n' _).trans_lt d
    have hAlphaMem := equivariant_of_mem_uniform ((hS α).1 m).1
    obtain ⟨E, h, σ, k, k', R, standardEnv, t, hCompat, fx, hSixteenMulLe, hBounded, cm, eq, hR⟩ := exists_scaled_trace_projection D.mem (g := ratMatrixCastHom ℚ_[l] α) (g' := ratMatrixCastHom ℚ_[l] α⁻¹)
      (isAut_map_ringHom _ hAlphaMem.2.2.1) (by rw [← map_mul, mul_nonsing_inv _ (isUnit_det_of_basisChange hAlphaMem), map_one])
    obtain ⟨ν, hNu, hCover12⟩ := exists_pow_tendsto_one_of_compact (isCompact_closedBall (0 : SquareMatrix D.n ℚ_[l]) R) hBounded fun m =>
      ⟨mem_closedBall_zero_iff.2 (hR m).1, mem_closedBall_zero_iff.2 (hR m).2⟩
    obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.1 hCover12 ε e).exists
    have hNuProp := hNu i
    generalize ν i = ν at hi hNuProp
    have m1 : σ ^ ν ∈ C := by
      have := C.mul_mem (C.pow_mem (C.pow_mem C0 E) ν) (hNearOne _ (isAut_pow hSixteenMulLe ν) (by rwa [dist_eq_norm] at hi))
      rwa [eq, cm.mul_pow, mul_assoc, pow_mul_pow_eq_one ν (mul_eq_one_comm.1 hBounded), mul_one] at this
    obtain ⟨a, sq, ha⟩ := reg2 (K := ℚ_[l]) D.mem h
    obtain ⟨τ, hTauMem, J, v, w, hJ, el, mollify, hwMem, coordWeight, hIntDeriv, e2, hMulLeCeil⟩ := ta D l M (σ ^ ν) a M0 c ⟨hCompat.1.pow ν, isAut_pow hCompat.2 ν⟩ sq
      (fun b hb => ⟨by
        obtain ⟨r, hr⟩ := (ha b hb).1
        clear hi hNuProp m1
        induction ν with
        | zero => rw [pow_zero, one_mulVec]
        | succ ν ih => rw [pow_succ, ← mulVec_mulVec, fx b (mem_eigen_zero_of_pow_mulVec_zero t r hr), ih], (ha b hb).2⟩) ε e
    obtain ⟨hModOne, v', hMove, integerLift, -⟩ := hNearInv v mollify coordWeight
    obtain ⟨expo, w', -, hwInt, hwRest⟩ := hNearInv w hwMem hIntDeriv
    have hTauEq : ratMatrixCastHom ℚ_[l] τ = v * ((σ ^ ν) ^ J * w) * v' := by rw [← mul_assoc v, ← e2, mul_assoc, integerLift, mul_one]; rfl
    have q0 : 0 < ‖ratMatrixCastHom ℚ_[l] τ⁻¹‖ + 1 := by positivity
    obtain ⟨β, hBeta, d⟩ := (hC _).1 (hTauEq ▸ C.mul_mem (C.mul_mem hModOne (C.mul_mem (C.pow_mem m1 J) expo)) hMove : ratMatrixCastHom ℚ_[l] τ ∈ C) _
      (div_pos (pow_pos (hrZeroCond (l := l)) j) q0)
    have hTauProp := isUnit_det_of_basisChange (equivariant_of_mem_uniform hTauMem)
    obtain ⟨γ, g, hGamma⟩ := exists_principal_of_norm_sub_one_le c (mul_mem_uniform2 ((hS β).1 hBeta).1 (inv_mem_uniform2 hTauMem)) (j := j) (by
      rw [show ratMatrixCastHom ℚ_[l] (β * τ⁻¹) - 1 = (ratMatrixCastHom ℚ_[l] β - ratMatrixCastHom ℚ_[l] τ) * ratMatrixCastHom ℚ_[l] τ⁻¹ by
        rw [sub_mul, ← map_mul, ← map_mul, mul_nonsing_inv _ hTauProp, map_one]]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans
        ((le_div_iff₀ q0).1 d.le)))
    obtain ⟨r, hrPos, hr⟩ := isOfFinOrder_iff_pow_eq_one.1 (by_contra fun o => hProper3 (id D _ 𝒲 τ s hMlPos hCubeMul cl ne (equivariant_of_mem_uniform hTauMem) el o
      (Set.image_subset_iff.2 fun y u => cl.2.le ⟨γ⁻¹, inv_mem g, _, ((hS β).1 hBeta).2 ⟨y, u, rfl⟩, by
        rw [← nonsing_inv_mul_cancel_right τ β hTauProp, ← hGamma, action_mul4, actOn_intCast_eq_arithmeticAction, LinearGroup.arithmetic_action_inv_apply2]; rfl⟩)))
    have hPowEq : ((σ ^ ν) ^ J) ^ r = w' ^ r := by
      have := congrArg (fun x => v' * ratMatrixCastHom ℚ_[l] x * v) hr
      simp only [map_pow, map_one, hTauEq, conj_pow3 integerLift (mul_eq_one_comm.1 integerLift), (Commute.pow_left hMulLeCeil J).mul_pow] at this
      rw [mul_one, mul_assoc, mul_assoc _ v', mul_eq_one_comm.1 integerLift, mul_one, ← mul_assoc, mul_eq_one_comm.1 integerLift, one_mul] at this
      exact left_inv_eq_right_inv this (pow_mul_pow_eq_one r hwInt)
    refine norm_trace_le_one_of_bounded_powers (e := E * (ν * J * r)) (by positivity) (R := R) fun m => ?_
    rw [pow_mul, eq, cm.mul_pow, (cm.pow_pow _ _).mul_pow, pow_mul σ, pow_mul σ, hPowEq, ← pow_mul, ← pow_mul]
    refine (norm_mul_le_of_norm_le_one ?_ _).trans (hR _).2
    induction r * m with
    | zero => exact quintic_arith_bound
    | succ r ih => rw [pow_succ]; exact (hProd5 hwRest _).trans ih)
  exact boundedStepSet_of_norm_bound (R := max R 0) fun α m => ⟨m.1, (matrix_norm_le_iff (le_max_right _ _)).2 fun p q =>
    (hR _ ⟨α, (hS α).2 m, rfl⟩ p q).trans (le_max_left _ _)⟩
omit [Fact l.Prime] in
theorem conclusion_of_inputs (rowSchedule : scaleFactor5.RationalProjection2.spanCondition) (ta : KernelSquareTorsionApproximation) (bu : TraceBoundedMonoidBounded) (id : LatticeIndexBound) : BoundedStabilizersOfSubvarieties := fun D l _ M ε s hCubeMul c d _ j 𝒲 cl ne hProper3 =>
  (boundedStepSet_of_proper_closed rowSchedule ta bu id s (by omega) c (d.trans (mul_dvd_mul_left M (dvd_pow_self l j.succ_ne_zero))) cl ne hProper3).imp
    fun _ h α m => h α ⟨m.1.1, m.2⟩

end PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers
