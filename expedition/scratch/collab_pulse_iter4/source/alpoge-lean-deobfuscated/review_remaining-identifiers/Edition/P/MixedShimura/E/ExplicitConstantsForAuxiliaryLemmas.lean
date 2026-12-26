/- Reading edition
Gives explicit versions of auxiliary results, including a spanning set of small integer
parabolic matrices, an admissible Lie algebra on diagonals, threshold two, explicit
witness size, and ceiling-based power bounds.
-/

import P.MixedShimura.E.ExplicitBoundStatementsAndCardinalities
import P.MixedShimura.D.DoubledBlockMatrixCalculus
import P.MixedShimura.H.HeightWeightsAndSpecialTranslates
set_option autoImplicit false
noncomputable section

section
namespace MixedShimura2.Special2.OrbitCountingAndSpecialization
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSpanQuotient upper_companion isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint reindex_finSuccEquiv_apply mem_closure_of_nat_mul_mem)
variable {g r M m n : ℕ}
open NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem parabolic_mem_span_small_integer {A : MatrixFamily (g + r) ℚ} (h : IsParabolicInfinitesimal A) :
    A ∈ Submodule.span ℚ {x | IsParabolicInfinitesimal x ∧ ∃ B : MatrixFamily (g + r) ℤ, (∀ i j, |B i j| ≤ 2) ∧ intToRat B = x} := by
  obtain ⟨h1, c, h2⟩ := h
  let W : MatrixFamily (g + r) ℤ := diagonal (Sum.elim 1 (-1))
  have hSymplectic : IsInfinitesimallySymplectic (intToRat W) := by
    ext (i | i) (j | j) <;> simp [W, intToRat, J, diagonal_map, one_apply] <;> split_ifs <;> simp
  have hLowFixed : ∀ j, intToRat W *ᵥ low ℚ g j = low ℚ g j := fun j => by simp [W, intToRat, low, diagonal_map]
  have hEntryBound : ∀ i j, |W i j| ≤ 2 := by
    rintro (i | i) (j | j) <;> simp only [W, diagonal_apply] <;> split_ifs <;> simp
  have hJSquared := J_squared (Fin (g + r)) ℚ
  have hJCast : intToRat (J (Fin (g + r)) ℤ) = J (Fin (g + r)) ℚ := by ext (i | i) (j | j) <;> simp [intToRat, J, one_apply]
  obtain ⟨s, hs⟩ : ∃ s, J (Fin (g + r)) ℚ * (A - c • intToRat W) = s := ⟨_, rfl⟩
  have s1 : sᵀ = s := by
    rw [← hs, transpose_mul, J_transpose, transpose_sub, transpose_smul, mul_neg, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left hSymplectic]
    module
  have s2 : ∀ p j, s p (.inl (Fin.natAdd g j)) = 0 := fun p j => by
    have : s *ᵥ low ℚ g j = 0 := by rw [← hs, ← mulVec_mulVec, sub_mulVec, smul_mulVec, h2, hLowFixed, sub_self, mulVec_zero]
    rw [low, mulVec_single_one] at this
    exact congrFun this p
  have e1 : s = ∑ p, ∑ q, s p q • single p q (1 : ℚ) := (matrix_eq_sum_single s).trans (by simp)
  have e : s + s = ∑ p, ∑ q, s p q • (single p q (1 : ℚ) + single q p 1) := by
    have e2 := congrArg transpose e1
    simp only [transpose_sum, transpose_smul, transpose_single, s1] at e2
    simp only [smul_add, Finset.sum_add_distrib]
    rw [← e1, ← e2]
  have eA : A = c • intToRat W + (-2⁻¹ : ℚ) • (J (Fin (g + r)) ℚ * (s + s)) := by
    rw [← hs, mul_add, ← mul_assoc, hJSquared, neg_mul, one_mul]; module
  rw [eA, e, Finset.mul_sum]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨hSymplectic, 1, fun j => by rw [hLowFixed, one_smul]⟩, W, hEntryBound, rfl⟩))
    (Submodule.smul_mem _ _ (sum_mem fun p _ => ?_))
  rw [Finset.mul_sum]
  refine sum_mem fun q _ => ?_
  rw [mul_smul_comm]
  by_cases z : s p q = 0
  · rw [z, zero_smul]; exact zero_mem _
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨?_, 0, fun j => ?_⟩,
    J (Fin (g + r)) ℤ * (single p q 1 + single q p 1), fun a b => ?_, ?_⟩)
  · unfold IsInfinitesimallySymplectic
    rw [transpose_mul, J_transpose, transpose_add, transpose_single, transpose_single, add_comm (single q p _), mul_assoc,
      neg_mul, hJSquared, ← mul_assoc, hJSquared]
    simp
  · have a : q ≠ .inl (Fin.natAdd g j) := fun e => z (e ▸ s2 p j)
    have b : p ≠ .inl (Fin.natAdd g j) := fun e => z ((congrFun (congrFun s1 p) q).symm.trans (e ▸ s2 q j))
    have z0 : (single p q (1 : ℚ) + single q p 1) *ᵥ low ℚ g j = 0 := by
      rw [low, mulVec_single_one]
      funext x
      simp [single_apply, a, b]
    rw [← mulVec_mulVec, zero_smul, z0, mulVec_zero]
  · have k : ∀ p q, |(J (Fin (g + r)) ℤ * single p q (1 : ℤ) : MatrixFamily (g + r) ℤ) a b| ≤ 1 := fun p q => by
      by_cases e : b = q
      · rw [e, mul_single_apply_same, mul_one]
        rcases a with a | a <;> rcases p with p | p <;> simp [J, one_apply] <;> split_ifs <;> simp
      · simp [e]
    rw [mul_add, Matrix.add_apply]
    linarith [abs_add_le ((J (Fin (g + r)) ℤ * single p q (1 : ℤ) : MatrixFamily (g + r) ℤ) a b)
      ((J (Fin (g + r)) ℤ * single q p (1 : ℤ) : MatrixFamily (g + r) ℤ) a b), k p q, k q p]
  · rw [show intToRat (J (Fin (g + r)) ℤ * (single p q 1 + single q p 1)) = intToRat (J (Fin (g + r)) ℤ) *
      intToRat (single p q 1 + single q p 1) from Matrix.map_mul (f := Int.castRingHom ℚ), hJCast]
    congr 1
    ext x y
    simp [intToRat, single_apply, apply_ite (Int.cast : ℤ → ℚ)]
open MixedShimura2.Special2.G in
theorem exists_lie_algebra_admissible_diagonal (l : auxiliaryForms) (g r : ℕ) : ∃ 𝔥 : Lie ((g + g) + (r + r)), SizeAtMost2 𝔥 2 ∧ (∀ T ∈ siegelBlockMatrices g r, MixedShimura2.IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal T T)) ∧
    ∀ S ∈ siegelBlockMatrices g r, ∀ S' ∈ siegelBlockMatrices g r, MixedShimura2.IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal S S') → S' ∈ MixedShimura2.lieLocus ⊥ S := by
  obtain ⟨𝔭, p1, p2⟩ := (l.hMatrixInput g r).2.1
  let d : MatrixFamily (g + r) ℚ →ₗ[ℚ] MatrixFamily ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun a => pairedConstruction fun _ => a, fun a b => ext_of_blocks fun s t => by simp only [block_add, block_diag]; split_ifs <;> simp⟩,
      fun c a => ext_of_blocks fun s t => by simp only [block_smul, block_diag]; split_ifs <;> simp⟩
  have hMul : ∀ a b, d (a * b) = d a * d b := fun a b => ext_of_blocks fun s t => by
    change block3 s t (pairedConstruction fun _ => a * b) = block3 s t ((pairedConstruction fun _ => a) * pairedConstruction fun _ => b)
    rw [block_diag_mul2, block_diag, block_diag]; split_ifs <;> simp
  have gb : ∀ {S S' : CoordinateFamily (g + r)}, S ∈ siegelBlockMatrices g r → S' ∈ siegelBlockMatrices g r →
      reindexedBlockDiagonal S S' ∈ siegelBlockMatrices _ _ ∧ inducedMap (reindexedBlockDiagonal S S') = pairedConstruction fun j => cond j (inducedMap S') (inducedMap S) := fun x y =>
    ⟨((l.orbitEquiv _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((l.orbitEquiv _ r _ r).1 _ _).2.2 (((l.orbitEquiv _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  refine ⟨lieOfPredicate (fun A => ∃ a ∈ 𝔭, A = d a) ⟨0, zero_mem _, (map_zero d).symm⟩
    (by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨_, add_mem h k, (map_add d a b).symm⟩)
    (by rintro c _ ⟨a, h, rfl⟩; exact ⟨_, 𝔭.smul_mem c h, (map_smul d c a).symm⟩)
    (by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨a * b - b * a, 𝔭.lie_mem h k, by rw [map_sub, hMul, hMul]⟩),
    ⟨1, fixes_low_vectors_one, ?_⟩, fun T hT => ⟨(gb hT hT).1, ?_, mem_complexification_iff_forall_linear_map.2 fun f => ?_⟩, fun S hS S' hS' h => ⟨hS', mem_complexification_iff_forall_linear_map.2 fun f => ?_⟩⟩
  · rintro _ ⟨a, h, rfl⟩
    refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap d _)).2 ?_ (parabolic_mem_span_small_integer ((p1 a).1 h)))
    rintro _ ⟨h1, B, h2, rfl⟩
    refine Submodule.mem_comap.2 (Submodule.subset_span ?_)
    refine ⟨⟨_, (p1 _).2 h1, rfl⟩, pairedConstruction fun _ => B, fun x y => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := (G.EuclideanPlane g r).surjective x
      obtain ⟨y, rfl⟩ := (G.EuclideanPlane g r).surjective y
      have k : ∀ s t x y, |pairedConstruction (fun _ => B) (chartData4 s x) (chartData4 t y)| ≤ (2 : ℕ) := fun s t x y => by
        rw [show pairedConstruction (fun _ => B) (chartData4 s x) (chartData4 t y) = _ from congrFun (congrFun (block_diag s t fun _ => B) x) y]
        split_ifs
        exacts [h2 x y, by simp]
      rcases x with x | x <;> rcases y with y | y
      exacts [k false false x y, k false true x y, k true false x y, k true true x y]
    · rw [_root_.inv_one, show intToRat (1 : SubFamily ((g + g) + (r + r))).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
        one_mul, mul_one]
      exact map_paired_matrix _ Int.cast_zero _
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨c, hc⟩ := G.block_condition_iff_decomposition.1 ((p1 a).1 h)
    exact (G.block_condition_iff_decomposition (g := g + g) (r := r + r)).2 ⟨c, analytic_cover_diag (A := fun _ => a) fun _ => hc⟩
  · rw [(gb hT hT).2, map_paired_matrix _ (map_zero f)]
    exact ⟨_, mem_complexification_iff_forall_linear_map.1 (p2 T hT).1.2.2 f, rfl⟩
  · obtain ⟨a, -, e⟩ := mem_complexification_iff_forall_linear_map.1 h.2.2 f
    rw [(gb hS hS').2, map_paired_matrix _ (map_zero f)] at e
    have k : ∀ s, (cond s (inducedMap S') (inducedMap S)).map f = a := fun s =>
      ((block_diag s s _).trans (if_pos rfl)).symm.trans ((congrArg (block3 s s) e).trans ((block_diag s s fun _ => a).trans (if_pos rfl)))
    rw [Matrix.map_sub _ (map_sub f), show (inducedMap S').map f = a from k true, show (inducedMap S).map f = a from k false, sub_self]
    exact zero_mem _
theorem explicit_threshold_small_admissible (hBase49 : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (g r : ℕ) : ∃ N : ℕ, N = 2 ∧ ∀ (𝔲 : Sub r) (γ : SubFamily (g + r)) (X : ℝ), FixesLowVectors γ →
    N ≤ X → ∀ T ∈ siegelBlockMatrices g r, smallAdmissibleCorrespondence 𝔲 X T (act2 γ.1 T) := by
  obtain ⟨𝔥, hN, a0, hh⟩ := exists_lie_algebra_admissible_diagonal l g r
  refine ⟨2, rfl, fun 𝔲 γ X hγ hX T hT => ?_⟩
  obtain ⟨δ, d1, -, d2⟩ := (l.orbitEquiv g r g r).2.1 1 γ (fun j => one_mulVec _) hγ
  simp only [arithmeticAction_one_apply] at d2
  obtain ⟨zetaPart, hZetaSpec⟩ := exists_conjugate_lie2 (g := g + g) (r := r + r) hBase49 δ 𝔥
  obtain ⟨s1, -, hEventual⟩ := eq_zero_of_posDef_adjoint_trace hBase49 l d1 hZetaSpec
  refine ⟨zetaPart, 2, hX, d2 T hT T hT ▸ (hEventual _ (a0 T hT).1).2.1 (a0 T hT), s1 2 hN, fun T₀ h₀ T'' h1 h => ?_⟩
  have i := fixes_low_inv l hγ
  have m := arithmeticAction_mem_of_terms hBase49 l i h1
  have e := arithmetic_action_inv_apply2 hBase49 l i h1
  rw [inv_inv] at e
  generalize act2 γ⁻¹.1 T'' = S' at m e
  subst e
  have b := ((eq_zero_of_posDef_adjoint_trace hBase49 l (fixes_low_inv l d1) (lie_conjugacy_inv δ hZetaSpec)).2.2 _ h.1).2.1 h
  rw [← d2 T₀ h₀.1 S' m, arithmetic_action_inv_apply2 hBase49 l d1 (((l.orbitEquiv g r g r).1 _ _).1.2 ⟨h₀.1, m⟩)] at b
  refine ((eq_zero_of_posDef_adjoint_trace hBase49 l hγ (conj_transport_special_hull hBase49 l hγ 𝔲 hT)).2.2 T hT).2.2.1.le (Set.mem_image_of_mem _ ⟨m, ?_⟩)
  rw [← sub_add_sub_cancel _ (inducedMap T₀)]
  exact add_mem (complex_lie_span_mono bot_le (hh T₀ h₀.1 S' m b).2) (complex_lie_span_mono le_sup_right h₀.2)
theorem refinement_witness_explicit_size (g r M : ℕ) : ∃ (m : ℕ) (I : RefinementWitness g r M m), m = 4 * (Fintype.card (PreservesUpper g r M) + 1) ∧
    ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : PreservesUpper g r M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (PreservesUpper g r M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩,
    by rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin], fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 hSix h7 hEight i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem ceil_pow_bound_explicit {A : ℝ} (h : 2 ≤ A) : ∃ a : ℕ, a = ⌈A⌉₊ ∧ 2 ≤ a ∧ A ≤ a ∧ ∀ e N : ℕ, N ≤ a ^ e → (N : ℝ) ≤ A ^ (2 * e) := by
  have a1 := Nat.le_ceil A
  have a2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ A)
  refine ⟨⌈A⌉₊, rfl, by exact_mod_cast h.trans a1, a1, fun e N hN => ?_⟩
  rw [pow_mul]
  exact le_trans (by exact_mod_cast hN) (pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith : (⌈A⌉₊ : ℝ) ≤ A ^ 2) e)
end MixedShimura2.Special2.OrbitCountingAndSpecialization
end
