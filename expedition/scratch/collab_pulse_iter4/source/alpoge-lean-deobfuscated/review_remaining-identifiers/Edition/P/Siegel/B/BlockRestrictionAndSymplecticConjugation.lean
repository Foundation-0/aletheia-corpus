/- Reading edition
Defines conjugation by integral symplectic matrices as algebra maps, proves trace and
real-span compatibility, introduces isolated block restrictions of matrices, and assembles
several rigidity and bound statements from supplied hypotheses.
-/

import P.Siegel.B.BoolIndexedBlockDiagonalMatrices
set_option autoImplicit false

noncomputable section
namespace Siegel2.IsKeyConsistent
open Matrix Complex Filter Topology Metric Siegel2.uniformHeightOrSubspace
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover evalAtMatrix hNoPrimeFactor)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem tensor_polynomial_family_compat : TensorSquareReduction := by
  intro _ hStep53 g p _ _ R
  have e : ∀ J, evalAtMatrix (fun a b : p × p => R.Hp a.1 b.1 * R.Hp a.2 b.2) J = evalAtMatrix R.Hp J ⊗ₖ evalAtMatrix R.Hp J := fun J => by
    ext a b; simp [evalAtMatrix]
  refine ⟨⟨⟨⟨fun γ => R.ρ γ ⊗ₖ R.ρ γ, by simp⟩, fun γ δ => by simp only [map_mul, mul_kronecker_mul]⟩,
    ⟨⟨fun a => R.rep2 a ⊗ₖ 1 + 1 ⊗ₖ R.rep2 a, fun a b => by rw [map_add, add_kronecker, kronecker_add]; abel⟩,
      fun c a => by simp [smul_kronecker, kronecker_smul]⟩, fun a b => R.Hp a.1 b.1 * R.Hp a.2 b.2,
    fun v h => e _ ▸ (R.pos v h).kronecker (R.pos v h), fun γ v h => ?_, fun v h w => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · have : (R.ρ γ ⊗ₖ R.ρ γ).map (Int.cast : ℤ → ℝ) = (R.ρ γ).map Int.cast ⊗ₖ (R.ρ γ).map Int.cast := by ext; simp
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, e, this, ← kroneckerMap_transpose, ← mul_kronecker_mul, R.inv γ v h]
  · have d : ∀ i j, DifferentiableAt ℝ (fun y => evalAtMatrix R.Hp (imagPartMatrix y) i j) v := fun i j =>
      (AnalyticAt.aeval_mvPolynomial (fun e : hNLeMul3 g × hNLeMul3 g => (hStep53 g).2.1 e.1 e.2 v h) (R.Hp i j)).differentiableAt
    simp only [LinearMap.coe_mk, AddHom.coe_mk, e, mul_add, ← mul_kronecker_mul, mul_one, ← R.shiftDerivation v h w]
    ext a b
    simp only [hNoPrimeFactor, of_apply, kroneckerMap_apply, Matrix.add_apply, fderiv_fun_mul (d _ _) (d _ _), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring

theorem map_mem_of_mem_span4 {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N)
    {s : Set M} {p : Submodule R N} {y : M} (hy : y ∈ Submodule.span R s) (h : ∀ x ∈ s, f x ∈ p) : f y ∈ p :=
  (Submodule.span_le (p := p.comap f)).2 h hy

theorem kronecker_mulVec_submatrix {p R : Type} [Fintype p] [CommRing R] (s : p ≃ p) (A B y : Matrix p p R) :
    (A ⊗ₖ Bᵀ.submatrix s s) *ᵥ (fun e => y e.1 (s e.2)) = fun e => (A * y * B) e.1 (s e.2) := by
  funext e
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right]
  rw [← s.sum_comp fun i => ∑ j, A e.1 j * y j i * B i (s e.2)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem bounded_rows_of_large_det_assembly : LatticeStabilizerReduction := by
  intro hInitial ht hFirstTerm g d e _ _ h S Γ hc hH cn Λ hΛ p hp q hq
  obtain ⟨R, r1, r2⟩ := hInitial g
  obtain ⟨R', t1, t2⟩ := ht g _ R
  let s := Equiv.prodComm (hNLeMul3 g) (hNLeMul3 g)
  replace r1 : ∀ γ, R.ρ γ = adjointKron γ := fun γ => ext_iff_mulVec.2 fun x =>
    (r1 γ (of (Function.curry x))).trans (kronecker_mulVec_submatrix (.refl _) _ _ _).symm
  replace r2 : ∀ a, R.rep2 a = adTensor a := fun a => ext_iff_mulVec.2 fun x => (r2 a (of (Function.curry x))).trans (by
    have u := kronecker_mulVec_submatrix (.refl _) a 1 (of (Function.curry x))
    have v := kronecker_mulVec_submatrix (.refl _) 1 a (of (Function.curry x))
    rw [transpose_one, mul_one] at u
    rw [one_mul] at v
    exact ((sub_mulVec _ _ _).trans (congrArg₂ _ u v)).symm)
  let Φ : ((hNLeMul3 g × hNLeMul3 g) × hNLeMul3 g × hNLeMul3 g → ℝ) →ₗ[ℝ] TensorMatrix g ℝ := ⟨⟨fun t => of fun a b => t (a, s b), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine fun y hy => map_mem_of_mem_span4 _ hy ?_
  rintro _ ⟨y, hy, rfl⟩
  have k := hFirstTerm g d e h S Γ hc cn g ⟨id, Γ.subtype, fun p a => ⟨analyticAt_id, hH p a⟩, fun _ _ _ => rfl⟩ _ R'
    (.span ℤ ((fun (y : TensorMatrix g ℤ) e => y e.1 (s e.2)) '' Λ)) (fun γ b hb => map_mem_of_mem_span4 (mulVecLin (R'.ρ γ.1)) hb (by
      rintro _ ⟨y, hy, rfl⟩
      refine Submodule.subset_span ⟨_, hΛ γ γ.2 y hy, (kronecker_mulVec_submatrix s _ _ y).symm.trans ?_⟩
      rw [mulVecLin_apply, t1, r1]
      congr 2
      ext a b
      simp [adjointKron, s, mul_comm])) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  replace k := map_mem_of_mem_span4 (p := realSpan3 Λ) Φ k (by
    rintro _ ⟨b, hb, rfl⟩
    change (Φ.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft _)) b ∈ realSpan3 Λ
    induction hb using Submodule.span_induction with
    | mem x a => obtain ⟨y, hy, rfl⟩ := a; exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ u v => rw [map_add]; exact add_mem u v
    | smul c a _ u => rw [map_zsmul]; exact zsmul_mem u c)
  rw [t2, r2] at k
  simp only [id] at k
  generalize imagPartMatrix p.2.1 - imagPartMatrix q.2.1 = a at k ⊢
  have u := kronecker_mulVec_submatrix s (adTensor a) 1 (toReal2 y)
  have v := kronecker_mulVec_submatrix s 1 (-adTensor a) (toReal2 y)
  rw [transpose_one, submatrix_one_equiv, mul_one] at u
  rw [show (-adTensor a)ᵀ.submatrix s s = adTensor a by ext x z; simp [adTensor, s, Matrix.one_apply, eq_comm], one_mul, mul_neg] at v
  erw [add_mulVec, u, v] at k
  exact (sub_eq_add_neg (adTensor a * toReal2 y) (toReal2 y * adTensor a)).symm.subst (motive := (· ∈ realSpan3 Λ)) k

section
variable (R : Type) [CommRing R]
theorem castMatrix_mul8 (γ δ : SubFamily g) : repMatrix R (γ * δ) = repMatrix R γ * repMatrix R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem castMatrix_one2 : repMatrix R (1 : SubFamily g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem castMatrix_inv_mul3 (γ : SubFamily g) : repMatrix R γ⁻¹ * repMatrix R γ = 1 := by rw [← castMatrix_mul8, inv_mul_cancel, castMatrix_one2]
def conjAlgHom (γ : SubFamily g) : MatrixFamily g R →ₐ[R] MatrixFamily g R :=
  .ofLinearMap (LinearMap.mulRight R (repMatrix R γ⁻¹) ∘ₗ LinearMap.mulLeft R (repMatrix R γ)) (by simpa using castMatrix_inv_mul3 R γ⁻¹)
    fun a b => by simp [mul_assoc, ← mul_assoc (repMatrix R γ⁻¹), castMatrix_inv_mul3]
theorem conj_inv_conj2 (γ : SubFamily g) (a : MatrixFamily g R) : conjAlgHom R γ⁻¹ (conjAlgHom R γ a) = a := by
  simp [conjAlgHom, mul_assoc, ← mul_assoc (repMatrix R γ⁻¹), castMatrix_inv_mul3]
end
theorem conj_mem_realSpan_of_map (γ : SubFamily g) {U U' : Set (MatrixFamily g ℚ)} (h : ∀ a ∈ U, conjAlgHom ℚ γ a ∈ U') {Y : MatrixFamily g ℝ} (hY : Y ∈ realSpan2 U) :
    conjAlgHom ℝ γ Y ∈ realSpan2 U' := map_mem_of_mem_span4 (conjAlgHom ℝ γ).toLinearMap hY (by
  rintro _ ⟨a, ha, rfl⟩
  exact Submodule.subset_span ⟨_, h a ha, by ext; simp [conjAlgHom, repMatrix, Matrix.mul_apply]⟩)

theorem trace_conj_mul_eq (γ : SubFamily g) (a b : MatrixFamily g ℝ) : (conjAlgHom ℝ γ a * b).trace = (a * conjAlgHom ℝ γ⁻¹ b).trace := by
  change (repMatrix ℝ γ * a * repMatrix ℝ γ⁻¹ * b).trace = (a * (repMatrix ℝ γ⁻¹ * b * repMatrix ℝ γ⁻¹⁻¹)).trace
  rw [inv_inv, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc]
theorem mem_closure_of_span {Γ : Subgroup (SubFamily g)} {U : Set (MatrixFamily g ℚ)} (h : ∀ a ∈ U, AnalyticUniformization.isCommutatorInGammaSpan ℝ Γ a) {Y : MatrixFamily g ℝ} (hY : Y ∈ realSpan2 U) :
    AnalyticUniformization.IsAdjointCombination Γ Y := by
  let Ψ : MatrixFamily g ℝ →ₗ[ℝ] MatrixFamily g ℝ → MatrixFamily g ℝ := .pi fun b => LinearMap.mulRight ℝ b - LinearMap.mulLeft ℝ b
  obtain ⟨l, l1, hLinearCombinationEq⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1
    (map_mem_of_mem_span4 (p := .span ℝ (conjAction3 ℝ '' (Γ : Set (SubFamily g)))) Ψ hY (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨s, c, u, v⟩ := h a ha
      have : Ψ (a.map Rat.cast) = ∑ γ ∈ s, (c γ : ℝ) • (conjAction3 ℝ γ - conjAction3 ℝ 1) := funext fun b =>
        (v b).trans (by simp [conjAction3, castMatrix_one2, Finset.sum_apply])
      beta_reduce
      rw [this]
      exact sum_mem fun γ x => Submodule.smul_mem _ _ (sub_mem
        (Submodule.subset_span ⟨γ, u γ x, rfl⟩) (Submodule.subset_span ⟨1, Γ.one_mem, rfl⟩))))
  exact ⟨l.support, l, l1, fun b => (congrFun hLinearCombinationEq b).symm.trans (by simp [Finsupp.linearCombination_apply, Finsupp.sum])⟩

theorem rigidity_bucket_assembly : InvariantCenterReduction := by
  intro hStep53 mon hRigidity hMonodromyAux g d e _ _ h S Γ hc hH cn
  obtain ⟨𝔫, n1, hMonodromyCondition, hSampleDegrees, hPeriod, hPeriodAux⟩ := mon g d e h S Γ hc cn g ⟨id, Γ.subtype, fun p a => ⟨analyticAt_id, hH p a⟩, fun _ _ _ => rfl⟩
  obtain ⟨p, hp⟩ := cn.1
  obtain ⟨-, nd, -, -, ⟨A, a1, a2⟩, -⟩ := hMonodromyAux g 𝔫 (sym p.2.1)
    ⟨hH p hp, n1, fun a ha => hPeriod p.2.1 ⟨p, hp, rfl⟩ (toR a) (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  rw [show hcLe2 (sym p.2.1) = imagPartMatrix p.2.1 from rfl] at a2
  simp only [Subgroup.range_subtype] at hPeriodAux
  replace hMonodromyCondition : ∀ q ∈ S, ∀ q' ∈ S, imagPartMatrix q.2.1 - imagPartMatrix q'.2.1 ∈ project2 𝔫 := fun q a q' b => hMonodromyCondition q.2.1 ⟨q, a, rfl⟩ q'.2.1 ⟨q', b, rfl⟩
  have mv : ∀ γ, ∀ q ∈ S, imagPartMatrix (actFiber γ q.2).1 = conjAlgHom ℝ γ (imagPartMatrix q.2.1) := fun γ q a => ((hStep53 g).2.2 γ).2 _ (hH q a)
  have st : ∀ γ ∈ Γ, ∀ Y ∈ project2 𝔫, conjAlgHom ℝ γ Y ∈ project2 𝔫 := fun γ a Y => conj_mem_realSpan_of_map γ fun x hx => by
    refine hSampleDegrees (𝔫.comap (conjAlgHom ℚ γ).toLieHom) ?_ hx
    rintro _ ⟨q, b, rfl⟩ _ ⟨q', c, rfl⟩
    have := conj_mem_realSpan_of_map γ⁻¹ (U' := {x | conjAlgHom ℚ γ x ∈ 𝔫}) (fun x hx => by
      have := conj_inv_conj2 ℚ γ⁻¹ x
      rw [inv_inv] at this
      exact this.symm.subst (motive := (· ∈ 𝔫)) hx) (hMonodromyCondition _ (hc.exists_stabilize_of_monotone γ a q b) _ (hc.exists_stabilize_of_monotone γ a q' c))
    rw [mv γ q b, mv γ q' c, ← map_sub, conj_inv_conj2] at this
    exact this
  refine ⟨imagPartMatrix p.2.1 - A, fun γ a => sub_eq_zero.1 (nd (conjAlgHom ℝ γ (imagPartMatrix p.2.1 - A) - (imagPartMatrix p.2.1 - A)) ?_ fun W w => ?_),
    fun q hq => mem_closure_of_span (fun a ha => ((hRigidity g Γ).2 a (hPeriodAux a ha)).1) ?_⟩
  · rw [map_sub, sub_sub_sub_comm, ← mv γ p hp]
    exact sub_mem (hMonodromyCondition _ (hc.exists_stabilize_of_monotone γ a p hp) p hp) (sub_mem (st γ a A a1) a1)
  · rw [sub_mul, trace_sub, trace_conj_mul_eq, (a2 W w).2, (a2 _ (st γ⁻¹ (Γ.inv_mem a) W w)).2, sub_zero]
  · rw [← sub_add]; exact add_mem (hMonodromyCondition q hq p hp) a1

def mappedB {m n R : Type} [Zero R] (f : m → n) (A : Matrix n n R) (a : Matrix m m R) : Prop :=
  A.submatrix f f = a ∧ ∀ p r, r ∉ Set.range f → A (f p) r = 0 ∧ A r (f p) = 0
section
variable {m n k k' R : Type} [CommRing R] {f : m → n} {A B : Matrix n n R} {a b : Matrix m m R}
theorem mappedB.le_of_restriction [Fintype m] [Fintype n] (h : mappedB f A a) (hf : Function.Injective f) (Y : Matrix n k R) (t : k' → k) :
    (A * Y).submatrix f t = a * Y.submatrix f t := by
  ext p q
  exact (Fintype.sum_of_injective f hf _ _ (fun r x => mul_eq_zero_of_left (h.2 p r x).1 _) fun _ => h.1 ▸ rfl).symm
theorem mappedB.r [Fintype m] [Fintype n] (h : mappedB f A a) (hf : Function.Injective f) (Y : Matrix k n R) (t : k' → k) :
    (Y * A).submatrix t f = Y.submatrix t f * a := by
  ext p q
  exact (Fintype.sum_of_injective f hf _ _ (fun r x => mul_eq_zero_of_right _ (h.2 q r x).2) fun _ => h.1 ▸ rfl).symm
theorem mappedB.T (h : mappedB f A a) : mappedB f Aᵀ aᵀ := ⟨congrArg transpose h.1, fun p r x => (h.2 p r x).symm⟩
theorem mappedB.sub2 (h : mappedB f A a) (h' : mappedB f B b) : mappedB f (A - B) (a - b) :=
  ⟨congrArg₂ (· - ·) h.1 h'.1, fun p r x => by simp [h.2 p r x, h'.2 p r x]⟩
theorem mappedB.tensor2 (h : mappedB f A a) (h' : mappedB f B b) : mappedB (Prod.map f f) (A ⊗ₖ B) (a ⊗ₖ b) :=
  ⟨h.1 ▸ h'.1 ▸ rfl, fun p r x => by
    rw [Set.range_prodMap, Set.mem_prod, not_and_or] at x
    rcases x with x | x
    exacts [by simp [h.2 p.1 _ x], by simp [h'.2 p.2 _ x]]⟩
theorem blockDiag_isBlockRestriction (c : Bool → MatrixFamily g R) (j : Bool) : mappedB (copyIndexMap j) (blockDiagPair c) (c j) :=
  ⟨by ext; simp [blockDiag_apply_splice], fun p r x => by
    obtain ⟨i, q, rfl⟩ := exists_spliceInputs_eq r
    have : i ≠ j := fun e => x ⟨q, e ▸ rfl⟩
    simp [blockDiag_apply_splice, this, this.symm]⟩
end

theorem action_sym_eq_sym_action (hSum8 : AnalyticUniformization.hLambdaBounds) (γ : SubFamily g) {v : Point3 g} (h : v ∈ heightSubmodule g) : act2 γ.1 (sym v) = sym (act5 γ v) := by
  obtain ⟨a, -, b, -⟩ := (hSum8 g).2.2.2 γ v h
  rw [← fromBlocks_toBlocks (repMatrix ℂ γ), fromBlocks_mul_fromRows, fromRows_mul, mul_one] at b
  exact (congrArg (· * _) (fromRows_inj b).1).trans (mul_nonsing_inv_cancel_right _ _ a.isUnit)

theorem diagonal_doubling_assembly : mainChain := by
  intro hSum8 _ hDistBound hAdjointPairs hIteratedContraction g d e _ _ h S Γ ρ hc hH cn hRhoCompatibility hConstraint
  obtain ⟨b1, -, hSpliceCondition, b⟩ := hDistBound g
  choose π hπ using b1
  have hSpliceInjective : ∀ j, Function.Injective (copyIndexMap j : hNLeMul3 g → _) := fun j =>
    Sum.map_injective.2 ⟨fun _ _ e => (copyIndex_inj.1 e).2, fun _ _ e => (copyIndex_inj.1 e).2⟩
  have hPointReconstruction : ∀ p ∈ S, p.2.1 = blockDiagPoint fun j => blockComponent3 j p.2.1 := fun p a => by
    obtain ⟨v, x⟩ := hRhoCompatibility.1 p a; simp only [x, (b v).1]
  have B := fun p a => (b _).2 fun j => hSpliceCondition j (hH p a)
  have hPointMapped : ∀ p ∈ S, ∀ j, mappedB (copyIndexMap j) (imagPartMatrix p.2.1) (hcLe2 (sym (blockComponent3 j p.2.1))) := fun p a j =>
    ((congrArg imagPartMatrix (hPointReconstruction p a)).trans (B p a).2.1).symm ▸ blockDiag_isBlockRestriction (fun j => imagPartMatrix (blockComponent3 j p.2.1)) j
  have hGroupMapped : ∀ (γ : Γ) j, mappedB (copyIndexMap j) γ.1.1 (ρ j γ).1 := fun γ j => (hRhoCompatibility.2 γ).symm ▸ blockDiag_isBlockRestriction _ j
  have bi : ∀ (γ : Γ) j, mappedB (copyIndexMap j) (γ.1⁻¹).1 ((ρ j γ)⁻¹).1 := fun γ j => map_inv (ρ j) γ ▸ hGroupMapped γ⁻¹ j
  have hRealGroupMapped : ∀ (γ : Γ) j, mappedB (copyIndexMap j) (repMatrix ℝ γ.1) (repMatrix ℝ (ρ j γ)) := fun γ j => by
    rw [repMatrix, hRhoCompatibility.2 γ, blockDiag_map Int.cast Int.cast_zero]; exact blockDiag_isBlockRestriction _ j
  have hActionSubmatrix : ∀ (γ : Γ) j Z, (conjAction3 ℝ γ.1 Z).submatrix (copyIndexMap j) (copyIndexMap j) = conjAction3 ℝ (ρ j γ) (Z.submatrix (copyIndexMap j) (copyIndexMap j)) := fun γ j Z => by
    rw [conjAction3, conjAction3, ← map_inv, ← (hRealGroupMapped γ j).le_of_restriction (hSpliceInjective j), ← (hRealGroupMapped γ⁻¹ j).r (hSpliceInjective j)]; rfl
  have b1 : ∀ j, mappedB (copyIndexMap j) (1 : MatrixFamily (g + g) ℝ) 1 := fun j => (blockDiagAlgHom g ℝ).map_one ▸ blockDiag_isBlockRestriction 1 j
  refine ⟨?_, ?_, cn.2.image _ (continuous_pi fun j => ?_).continuousOn, fun j γ p q => ?_, fun i j Λ hΛ => ?_, fun j => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ j; exact hSpliceCondition j (hH p a)
  · rintro γ _ ⟨p, a, rfl⟩
    refine ⟨_, hc.exists_stabilize_of_monotone γ γ.2 p a, funext fun j => Eq.trans (congrArg sym ?_) (action_sym_eq_sym_action hSum8 _ (hSpliceCondition j (hH p a))).symm⟩
    exact (congrArg (blockComponent3 j) ((congrArg _ (hPointReconstruction p a)).trans ((B p a).2.2.1 _ _ (hRhoCompatibility.2 γ)))).trans ((b _).1 j)
  · simp only [← hπ]
    exact (symmetrizeMap g).continuous_of_finiteDimensional.comp (by fun_prop)
  · simpa [← (hGroupMapped γ j).1, Matrix.one_apply, (hSpliceInjective j).eq_iff] using hConstraint γ γ.2 (copyIndexMap j p) (copyIndexMap j q)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have prodSpliceInjective := fun j => (hSpliceInjective j).prodMap (hSpliceInjective j)
    have hTensorDifference := fun j => ((((hPointMapped p hp j).sub2 (hPointMapped q hq j)).tensor2 (b1 j)).sub2 ((b1 j).tensor2 ((hPointMapped p hp j).sub2 (hPointMapped q hq j)).T))
    let Ψ : TensorMatrix (g + g) ℝ →ₗ[ℝ] TensorMatrix g ℝ :=
      ⟨⟨fun t => t.submatrix (Prod.map (copyIndexMap j) (copyIndexMap j)) (Prod.map (copyIndexMap i) (copyIndexMap i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine fun y hy => map_mem_of_mem_span4 _ hy ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y' : TensorMatrix (g + g) ℤ, y'.submatrix (Prod.map (copyIndexMap j) (copyIndexMap j)) (Prod.map (copyIndexMap i) (copyIndexMap i)) = y :=
      ⟨of fun a b => Function.extend (Prod.map (Prod.map (copyIndexMap j) (copyIndexMap j)) (Prod.map (copyIndexMap i) (copyIndexMap i))) (fun x => y x.1 x.2) (fun _ => 0) (a, b),
        Matrix.ext fun a b => ((prodSpliceInjective j).prodMap (prodSpliceInjective i)).extend_apply (fun x => y x.1 x.2) (fun _ => 0) (a, b)⟩
    have k := (Submodule.span_le (p := (realSpan3 Λ).comap Ψ)).2 (by rintro _ ⟨y, a, rfl⟩; exact Submodule.subset_span ⟨_, a, rfl⟩)
      (hAdjointPairs _ d e h S Γ hc hH cn {y | y.submatrix (Prod.map (copyIndexMap j) (copyIndexMap j)) (Prod.map (copyIndexMap i) (copyIndexMap i)) ∈ Λ} (fun γ a y c => by
        have := hΛ ⟨γ, a⟩ _ c
        rw [← map_inv, adjointKron, adjointKron, ← ((hGroupMapped _ j).tensor2 (bi _ j).T).le_of_restriction (prodSpliceInjective j), ← ((hGroupMapped _ i).tensor2 (bi _ i).T).r (prodSpliceInjective i)] at this
        exact this) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩))
    exact (congrArg₂ (· - ·) ((hTensorDifference j).le_of_restriction (prodSpliceInjective j) _ _) ((hTensorDifference i).r (prodSpliceInjective i) _ _)).subst (motive := (· ∈ realSpan3 Λ)) k
  · obtain ⟨Z, hZCondition, hContraction⟩ := hIteratedContraction _ d e h S Γ hc hH cn
    refine ⟨Z.submatrix (copyIndexMap j) (copyIndexMap j), fun γ => by rw [← hActionSubmatrix, hZCondition _ γ.2], ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := hContraction p hp
    let Ψ : MatrixFamily (g + g) ℝ →ₗ[ℝ] MatrixFamily g ℝ := ⟨⟨fun t => t.submatrix (copyIndexMap j) (copyIndexMap j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have t := blockDiag_isBlockRestriction (fun _ => x) j
    have k : Ψ _ ∈ U := (v (blockDiagPair fun _ => x)).symm ▸ sum_mem (S := U.comap Ψ) fun γ a => Submodule.smul_mem _ _
      (((hActionSubmatrix ⟨γ, u γ a⟩ j _).trans (congrArg _ t.1)).symm.subst (motive := (· ∈ U)) (hU _ x hx))
    rw [← (hPointMapped p hp j).1]
    exact (congrArg₂ (· - ·) (t.r (hSpliceInjective j) _ _) (t.le_of_restriction (hSpliceInjective j) _ _)).subst (motive := (· ∈ U)) k

end Siegel2.IsKeyConsistent
