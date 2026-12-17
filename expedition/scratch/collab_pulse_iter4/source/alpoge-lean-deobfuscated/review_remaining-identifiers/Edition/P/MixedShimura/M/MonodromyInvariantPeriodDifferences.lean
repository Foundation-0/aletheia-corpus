/- Reading edition
Proves that monodromy-stable integral lattices are stabilized by tensors of period
differences, finds an invariant real center matrix, and derives a paired relation for
split product monodromy.
-/

import P.Siegel.B.BlockRestrictionAndSymplecticConjugation
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.uniformHeightOrSubspace
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf)
open MvPolynomial (eval)
open Siegel2.IsKeyConsistent
open Siegel2.AnalyticUniformization (PeriodicAnalyticData)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (ParameterFiberPair G d e)} {Γ : Subgroup (SubFamily G)}

theorem stab_diff_tensor_of_invariant_lattice (hUniform12 : AnalyticUniformization.AdjointRepresentationExists) (ht : TensorSquareRepresentation) (hPowEq19 : AnalyticUniformization.LatticeSpanProperty) (hc : IsEquivariantSheetCover h S Γ) (cn : IsConnected S) (X : PeriodicAnalyticData S Γ g)
    (Λ : Set (TensorMatrix g ℤ)) (hΛ : ∀ γ : Γ, ∀ y ∈ Λ, adjointKron (X.π γ) * y * adjointKron (X.π γ)⁻¹ ∈ Λ) : ∀ p ∈ S, ∀ q ∈ S,
      Stab (DomainSizeBound (imagPartMatrix (X.pr p.2.1) - imagPartMatrix (X.pr q.2.1)) (imagPartMatrix (X.pr p.2.1) - imagPartMatrix (X.pr q.2.1))) Λ := by
  intro p hp q hq
  obtain ⟨R, r1, r2⟩ := hUniform12 g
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
  have k := hPowEq19 G d e h S Γ hc cn g X _ R'
    (.span ℤ ((fun (y : TensorMatrix g ℤ) e => y e.1 (s e.2)) '' Λ)) (fun γ b hb => map_mem_of_mem_span4 (mulVecLin (R'.ρ (X.π γ))) hb (by
      rintro _ ⟨y, hy, rfl⟩
      have hγ := hΛ γ y hy
      generalize X.π γ = δ at hγ ⊢
      refine Submodule.subset_span ⟨_, hγ, (kronecker_mulVec_submatrix s _ _ y).symm.trans ?_⟩
      rw [mulVecLin_apply, t1, r1]
      congr 2
      ext a b
      simp [adjointKron, s, mul_comm])) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  generalize X.pr p.2.1 = v₁ at k ⊢
  generalize X.pr q.2.1 = v₂ at k ⊢
  replace k := map_mem_of_mem_span4 (p := realSpan3 Λ) Φ k (by
    rintro _ ⟨b, hb, rfl⟩
    change (Φ.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft _)) b ∈ realSpan3 Λ
    induction hb using Submodule.span_induction with
    | mem x a => obtain ⟨y, hy, rfl⟩ := a; exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ u v => rw [map_add]; exact add_mem u v
    | smul c a _ u => rw [map_zsmul]; exact zsmul_mem u c)
  rw [t2, r2] at k
  generalize imagPartMatrix v₁ - imagPartMatrix v₂ = a at k ⊢
  have u := kronecker_mulVec_submatrix s (adTensor a) 1 (toReal2 y)
  have v := kronecker_mulVec_submatrix s 1 (-adTensor a) (toReal2 y)
  rw [transpose_one, submatrix_one_equiv, mul_one] at u
  rw [show (-adTensor a)ᵀ.submatrix s s = adTensor a by ext x z; simp [adTensor, s, Matrix.one_apply, eq_comm], one_mul, mul_neg] at v
  erw [add_mulVec, u, v] at k
  exact (sub_eq_add_neg (adTensor a * toReal2 y) (toReal2 y * adTensor a)).symm.subst (motive := (· ∈ realSpan3 Λ)) k

theorem exists_invariant_center_matrix (hStep53 : AnalyticUniformization.hJCube) (mon : AnalyticUniformization.CanonicalHeightBoundForInducedHom) (hRigidity : AnalyticUniformization.RationalLieSubalgebraExists) (overflow_le_bucket_capacity : SpecialLieStructure) (hc : IsEquivariantSheetCover h S Γ) (cn : IsConnected S)
    (X : PeriodicAnalyticData S Γ g) : ∃ Z : MatrixFamily g ℝ, (∀ γ : Γ, conjAction3 ℝ (X.π γ) Z = Z) ∧
      ∀ p ∈ S, AnalyticUniformization.IsAdjointCombination X.π.range (imagPartMatrix (X.pr p.2.1) - Z) := by
  have hH : ∀ p ∈ S, X.pr p.2.1 ∈ heightSubmodule g := fun p a => (X.hAnalytic2 p a).2
  obtain ⟨𝔫, n1, hMaxEq, sampleDegrees, hPeriod, hPeriodAlt⟩ := mon G d e h S Γ hc cn g X
  obtain ⟨p, hp⟩ := cn.1
  obtain ⟨-, nd, -, -, ⟨A, a1, a2⟩, -⟩ := overflow_le_bucket_capacity g 𝔫 (sym (X.pr p.2.1))
    ⟨hH p hp, n1, fun a ha => hPeriod _ ⟨p, hp, rfl⟩ (toR a) (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  rw [show hcLe2 (sym (X.pr p.2.1)) = imagPartMatrix (X.pr p.2.1) from rfl] at a2
  replace hMaxEq : ∀ q ∈ S, ∀ q' ∈ S, imagPartMatrix (X.pr q.2.1) - imagPartMatrix (X.pr q'.2.1) ∈ project2 𝔫 := fun q a q' b => hMaxEq _ ⟨q, a, rfl⟩ _ ⟨q', b, rfl⟩
  have mv : ∀ γ : Γ, ∀ q ∈ S, imagPartMatrix (X.pr (actFiber γ.1 q.2).1) = conjAlgHom ℝ (X.π γ) (imagPartMatrix (X.pr q.2.1)) := fun γ q a =>
    (congrArg imagPartMatrix (X.stab γ q a)).trans (((hStep53 g).2.2 _).2 _ (hH q a))
  have st : ∀ γ : Γ, ∀ Y ∈ project2 𝔫, conjAlgHom ℝ (X.π γ) Y ∈ project2 𝔫 := fun γ Y => conj_mem_realSpan_of_map (X.π γ) fun x hx => by
    refine sampleDegrees (𝔫.comap (conjAlgHom ℚ (X.π γ)).toLieHom) ?_ hx
    rintro _ ⟨q, b, rfl⟩ _ ⟨q', c, rfl⟩
    have := conj_mem_realSpan_of_map (X.π γ)⁻¹ (U' := {x | conjAlgHom ℚ (X.π γ) x ∈ 𝔫}) (fun x hx => by
      have := conj_inv_conj2 ℚ (X.π γ)⁻¹ x
      rw [inv_inv] at this
      exact this.symm.subst (motive := (· ∈ 𝔫)) hx) (hMaxEq _ (hc.exists_stabilize_of_monotone γ.1 γ.2 q b) _ (hc.exists_stabilize_of_monotone γ.1 γ.2 q' c))
    rw [mv γ q b, mv γ q' c, ← map_sub, conj_inv_conj2] at this
    exact this
  refine ⟨imagPartMatrix (X.pr p.2.1) - A, fun γ => sub_eq_zero.1 (nd (conjAlgHom ℝ (X.π γ) (imagPartMatrix (X.pr p.2.1) - A) - (imagPartMatrix (X.pr p.2.1) - A)) ?_ fun W w => ?_),
    fun q hq => mem_closure_of_span (fun a ha => ((hRigidity g _).2 a (hPeriodAlt a ha)).1) ?_⟩
  · rw [map_sub, sub_sub_sub_comm, ← mv γ p hp]
    exact sub_mem (hMaxEq _ (hc.exists_stabilize_of_monotone γ.1 γ.2 p hp) p hp) (sub_mem (st γ A a1) a1)
  · rw [sub_mul, trace_sub, trace_conj_mul_eq, (a2 W w).2, ← map_inv, (a2 _ (st γ⁻¹ W w)).2, sub_zero]
  · rw [← sub_add]; exact add_mem (hMaxEq q hq p hp) a1

theorem paired_relation_of_split_monodromy (hSum8 : AnalyticUniformization.hLambdaBounds) (hStep53 : AnalyticUniformization.hJCube) (hDiffInput2 : SiegelProductProjections) (hUniform12 : AnalyticUniformization.AdjointRepresentationExists) (ht : TensorSquareRepresentation) (hPowEq19 : AnalyticUniformization.LatticeSpanProperty) (mon : AnalyticUniformization.CanonicalHeightBoundForInducedHom)
    (hRigidity : AnalyticUniformization.RationalLieSubalgebraExists) (overflow_le_bucket_capacity : SpecialLieStructure) (hc : IsEquivariantSheetCover h S Γ) (cn : IsConnected S) (X : PeriodicAnalyticData S Γ (g + g)) (ρ : Bool → Γ →* SubFamily g)
    (hProjSplit : (∀ p ∈ S, ∃ v, X.pr p.2.1 = blockDiagPoint v) ∧ ∀ γ : Γ, (X.π γ).1 = blockDiagPair fun j => (ρ j γ).1)
    (hNearIntegerPi : ∀ γ : Γ, CongruentMod 4 (X.π γ).1 1) : StructuralData ρ ((fun p j => sym (blockComponent3 j (X.pr p.2.1))) '' S) := by
  have hH : ∀ p ∈ S, X.pr p.2.1 ∈ heightSubmodule (g + g) := fun p a => (X.hAnalytic2 p a).2
  obtain ⟨b1, -, hSpliceCondition, b⟩ := hDiffInput2 g
  choose π hπ using b1
  have hSpliceInjective : ∀ j, Function.Injective (copyIndexMap j : hNLeMul3 g → _) := fun j =>
    Sum.map_injective.2 ⟨fun _ _ e => (copyIndex_inj.1 e).2, fun _ _ e => (copyIndex_inj.1 e).2⟩
  have hPrDecomp : ∀ p ∈ S, (X.pr p.2.1) = blockDiagPoint fun j => blockComponent3 j (X.pr p.2.1) := fun p a => by
    obtain ⟨v, x⟩ := hProjSplit.1 p a; simp only [x, (b v).1]
  have B := fun p a => (b _).2 fun j => hSpliceCondition j (hH p a)
  have hSymMapped : ∀ p ∈ S, ∀ j, mappedB (copyIndexMap j) (imagPartMatrix (X.pr p.2.1)) (hcLe2 (sym (blockComponent3 j (X.pr p.2.1)))) := fun p a j =>
    ((congrArg imagPartMatrix (hPrDecomp p a)).trans (B p a).2.1).symm ▸ blockDiag_isBlockRestriction (fun j => imagPartMatrix (blockComponent3 j (X.pr p.2.1))) j
  have hPiMapped : ∀ (γ : Γ) j, mappedB (copyIndexMap j) (X.π γ).1 (ρ j γ).1 := fun γ j => (hProjSplit.2 γ).symm ▸ blockDiag_isBlockRestriction _ j
  have bi : ∀ (γ : Γ) j, mappedB (copyIndexMap j) ((X.π γ)⁻¹).1 ((ρ j γ)⁻¹).1 := fun γ j => by
    rw [← map_inv, ← map_inv]; exact hPiMapped γ⁻¹ j
  have hRepMapped : ∀ (γ : Γ) j, mappedB (copyIndexMap j) (repMatrix ℝ (X.π γ)) (repMatrix ℝ (ρ j γ)) := fun γ j => by
    rw [repMatrix, hProjSplit.2 γ, IsKeyConsistent.blockDiag_map Int.cast Int.cast_zero]; exact blockDiag_isBlockRestriction _ j
  have hConjSub : ∀ (γ : Γ) j Z, (conjAction3 ℝ (X.π γ) Z).submatrix (copyIndexMap j) (copyIndexMap j) = conjAction3 ℝ (ρ j γ) (Z.submatrix (copyIndexMap j) (copyIndexMap j)) := fun γ j Z => by
    rw [conjAction3, conjAction3, ← map_inv, ← map_inv, ← (hRepMapped γ j).le_of_restriction (hSpliceInjective j), ← (hRepMapped γ⁻¹ j).r (hSpliceInjective j)]
  have b1 : ∀ j, mappedB (copyIndexMap j) (1 : MatrixFamily (g + g) ℝ) 1 := fun j => (blockDiagAlgHom g ℝ).map_one ▸ blockDiag_isBlockRestriction 1 j
  refine ⟨?_, ?_, cn.2.image _ (continuousOn_pi.2 fun j => ?_), fun j γ p q => ?_, fun i j Λ hΛ => ?_, fun j => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ j; exact hSpliceCondition j (hH p a)
  · rintro γ _ ⟨p, a, rfl⟩
    refine ⟨_, hc.exists_stabilize_of_monotone γ γ.2 p a, funext fun j => Eq.trans (congrArg sym ?_) (action_sym_eq_sym_action hSum8 _ (hSpliceCondition j (hH p a))).symm⟩
    exact (congrArg (blockComponent3 j) ((X.stab γ p a).trans ((congrArg _ (hPrDecomp p a)).trans ((B p a).2.2.1 _ _ (hProjSplit.2 γ))))).trans ((b _).1 j)
  · simp only [← hπ]
    exact ((symmetrizeMap g).continuous_of_finiteDimensional.comp (π j).continuous).comp_continuousOn fun p a =>
      (ContinuousAt.comp (f := fun p : ParameterFiberPair G d e => p.2.1) (X.hAnalytic2 p a).1.continuousAt (by fun_prop)).continuousWithinAt
  · simpa [← (hPiMapped γ j).1, Matrix.one_apply, (hSpliceInjective j).eq_iff] using hNearIntegerPi γ (copyIndexMap j p) (copyIndexMap j q)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have prodSpliceInjective := fun j => (hSpliceInjective j).prodMap (hSpliceInjective j)
    have hTensorDifference := fun j => ((((hSymMapped p hp j).sub2 (hSymMapped q hq j)).tensor2 (b1 j)).sub2 ((b1 j).tensor2 ((hSymMapped p hp j).sub2 (hSymMapped q hq j)).T))
    let Ψ : TensorMatrix (g + g) ℝ →ₗ[ℝ] TensorMatrix g ℝ :=
      ⟨⟨fun t => t.submatrix (Prod.map (copyIndexMap j) (copyIndexMap j)) (Prod.map (copyIndexMap i) (copyIndexMap i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine fun y hy => map_mem_of_mem_span4 _ hy ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y' : TensorMatrix (g + g) ℤ, y'.submatrix (Prod.map (copyIndexMap j) (copyIndexMap j)) (Prod.map (copyIndexMap i) (copyIndexMap i)) = y :=
      ⟨of fun a b => Function.extend (Prod.map (Prod.map (copyIndexMap j) (copyIndexMap j)) (Prod.map (copyIndexMap i) (copyIndexMap i))) (fun x => y x.1 x.2) (fun _ => 0) (a, b),
        Matrix.ext fun a b => ((prodSpliceInjective j).prodMap (prodSpliceInjective i)).extend_apply (fun x => y x.1 x.2) (fun _ => 0) (a, b)⟩
    have k := (Submodule.span_le (p := (realSpan3 Λ).comap Ψ)).2 (by rintro _ ⟨y, a, rfl⟩; exact Submodule.subset_span ⟨_, a, rfl⟩)
      (stab_diff_tensor_of_invariant_lattice hUniform12 ht hPowEq19 hc cn X {y | y.submatrix (Prod.map (copyIndexMap j) (copyIndexMap j)) (Prod.map (copyIndexMap i) (copyIndexMap i)) ∈ Λ} (fun γ y c => by
        have := hΛ γ _ c
        rw [← map_inv, adjointKron, adjointKron, ← ((hPiMapped _ j).tensor2 (bi _ j).T).le_of_restriction (prodSpliceInjective j), ← ((hPiMapped _ i).tensor2 (bi _ i).T).r (prodSpliceInjective i)] at this
        rw [← map_inv]
        exact this) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩))
    exact (congrArg₂ (· - ·) ((hTensorDifference j).le_of_restriction (prodSpliceInjective j) _ _) ((hTensorDifference i).r (prodSpliceInjective i) _ _)).subst (motive := (· ∈ realSpan3 Λ)) k
  · obtain ⟨Z, hTraceBounds, topGram⟩ := exists_invariant_center_matrix hStep53 mon hRigidity overflow_le_bucket_capacity hc cn X
    refine ⟨Z.submatrix (copyIndexMap j) (copyIndexMap j), fun γ => by rw [← hConjSub, hTraceBounds γ], ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := topGram p hp
    let Ψ : MatrixFamily (g + g) ℝ →ₗ[ℝ] MatrixFamily g ℝ := ⟨⟨fun t => t.submatrix (copyIndexMap j) (copyIndexMap j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have t := blockDiag_isBlockRestriction (fun _ => x) j
    have k : Ψ _ ∈ U := (v (blockDiagPair fun _ => x)).symm ▸ sum_mem (S := U.comap Ψ) fun γ a => Submodule.smul_mem _ _ (by
      obtain ⟨δ, rfl⟩ := u γ a
      exact ((hConjSub δ j _).trans (congrArg _ t.1)).symm.subst (motive := (· ∈ U)) (hU _ x hx))
    rw [← (hSymMapped p hp j).1]
    exact (congrArg₂ (· - ·) (t.r (hSpliceInjective j) _ _) (t.le_of_restriction (hSpliceInjective j) _ _)).subst (motive := (· ∈ U)) k

end MixedShimura2.Special2
