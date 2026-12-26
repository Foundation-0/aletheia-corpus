/- Reading edition
Proves the hyperbolicity-from-height-bounds proposition for a dominating growth function,
given a Galois annihilator height bound for the dominated function.
-/

import P.SpecialPoints.T.TorsionRigidityHeightTransfer
import P.PureShimura.G.GaloisDescentOfConjugatingMatrices

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.LieFrameReduction.S
open Matrix Complex PureShimura2.L PureShimura2.LT.M
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData FrameworkConditions)
open SubdataAndModularForms (hMem8 complexRho Intertwining2)
open LT.A (IsIntegralAutomorph Place2)
open Top.U (padicVal hqMem3)
open PureShimuraBounds2.LatticeExpressionJoinBound (DominatesIterates BoundedLinearSystemSolutions BoundedNumberFieldAndConjugates frameCoordinateAndSubspaceBounds BoundedFrameMatrixExists self_le_ground exists_model_with_given_periods large_growth_iterate up b2 height_bound_one height_bound_map bound_of_injective_map height_bound_mul height_bound_sub height_bound_neg height_bound_prod height_bound_sum_mul matrix_height_bound_mul matrix_height_bound_sum matrix_height_bound_ad bounded_datum_iff_lattice_and_point bounded_datum_mono)
open PureShimuraBounds2.LatticeExpressionJoinBound.TorsionRigidity
open PureShimuraBounds2.AlgebraicHeight (alg_bound_mono bounded_zero3 of_int_cast_abs_le bounded_inv permutation_expansion_mono)
theorem hyperbolicity_from_height_bounds_dominated {𝔉 𝔊 : ℕ → ℕ} (hg : DominatesIterates 𝔉 𝔊) (ln : BoundedLinearSystemSolutions 𝔉) : PureShimuraBounds2.LatticeExpressionJoinBound.BoundedIntertwiningMatrixLift 𝔊 :=
    fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M N₀ H H' φ φ' J' hPhi hPhiAlt hUBound U U' e b₀ ci cm sβ R' R u r => by
  obtain ⟨u, hUDet, hUSpec, hRegular⟩ := u
  have l := self_le_ground hg.1 N₀
  have := index_nonempty2 R
  obtain ⟨K, γ, α, δ, k⟩ := codeBit_closed M
  obtain ⟨e', (r' : Intertwines β _ e')⟩ := k.f.exists_rat_matrix_intertwining (blockProjection_entries_mem U')
  have q := intertwines_blockProjection r'
  obtain ⟨e1, e2, -⟩ := k.rational_projector_properties r'
  obtain ⟨u1, hSub2, hSub3, u4⟩ := u.sub
  obtain ⟨Ψ, hPermExp, hΨ⟩ := exists_bounded_polynomial_transfer hg.1 (exists_model_with_given_periods hg.1 b₀) (ci.trans l) k.f (cm.trans l) (sβ.mono l) (indicatorWeight hg.1 b₀ ln k.f cm sβ)
    ((degree_le_dim k.f).trans (cm.trans l)) fun p q => ⟨(hUSpec p q).1.trans l, fun w => ((hUSpec p q).2 w).trans (Int.ofNat_le.2 l)⟩
  have hMono := PureShimuraBounds2.LatticeExpressionJoinBound.Condition.mono (hg.iterate_le_dominating_scale N₀ 2) (reduced_of_conj_bounded hg.1 b₀ ln ci k.f cm sβ (X := blockProjectionMatrix U') (matrix_bound_diagonal b₀ fun p => by
    split_ifs; exacts [height_bound_one b₀, bounded_zero3 (b2 b₀)]) r')
  extract_lets Γ at hRegular
  replace hΨ : ∀ g X, Q β X g → Q β (fun σ => Γ (X σ)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := hΨ
  have o : ∀ (σ : IsIntegralAutomorph) Y, Γ (matrixRingEquiv σ Y) = matrixRingEquiv σ (Γ Y) := fun σ Y => by simp only [Γ, ← matrix_map_eq_galoisMatrix, map_polynomial_eval_galois]
  clear_value Γ
  refine ⟨e', complexMatrix_injective ((complexMatrix_mul _ _).trans (k.f.ext (q.mul (intertwines_blockProjection r)) q fun _ => ?_)), fun b y => ?_, and_of_imp_of_right (fun w₀ => ⟨⟨e1, e2, mem_commutant_of_descent k R q fun t => by
    rwa [galoisMatrix_blockProjection], fun x y => R.inj x fun σ => u4 _ (R.ran _) ?_⟩, fun c => projector_conj_commutes_tagged k R q u.iso, w₀.2.imp fun _ => And.right⟩)
    ⟨hMono, Ψ, fun i j => permutation_expansion_mono (hPermExp i j) (hg.iterate_le_dominating_scale N₀ 8), fun g G hG s1 s2 hArg1 hArg2 hArg3 => ?_⟩⟩
  · rw [blockProjectionMatrix, blockProjectionMatrix, diagonal_mul_diagonal]
    refine congrArg _ (funext fun p => ?_)
    by_cases d : p ∈ U' <;> simp [d, @u1 p]
  · obtain ⟨X, v, y⟩ := exists_descent_of_commuting k R' y
    exact k.f.ext (v.mul q) (q.mul v) fun σ => by simpa only [map_mul, galoisMatrix_apply_symm, galoisMatrix_blockProjection] using congrArg (matrixRingEquiv σ) (hSub3 _ (y σ))
  · simpa only [map_mul, bracket2, galoisMatrix_apply_symm, galoisMatrix_blockProjection, map_zero, RingEquiv.symm_symm] using congrArg (matrixRingEquiv σ)
      (k.f.inj ((relation_comp k x).mul q) .topPath y σ.symm)
  obtain ⟨X, v⟩ := exists_descent_of_projector_commutes k q s2 hArg1
  have hPsiApp := hΨ g X v
  rw [← hG] at hPsiApp
  have y := fun t => hRegular.2 (matrixRingEquiv (K.s t).symm (X (K.s t))) (by
    simpa only [map_mul, map_sub, map_one, galoisMatrix_blockProjection] using congrArg (matrixRingEquiv (K.s t).symm)
      (k.f.inj (v.mul (Q.one2.sub2 q)) (Q.one2.sub2 q) s2 (K.s t))) (blockProjected_commutes_conj k R q v hArg1 t) (det_conj_eq_one_of_projector_det k v hArg2 t) (k.f.spec v hArg3 _)
  simp only [o] at y
  have s := preserves_form_of_transported_descent k R v hPsiApp s1 o fun t => (y t).2.2.2
  have R₁ : IsRootOfBoundedPoly D J E h ν 𝔪 (ρ ∘ₗ (hMem8 (1 : SquareMatrix D.n ℚ)).mulVecLin) := by
    rw [show hMem8 (1 : SquareMatrix D.n ℚ) = 1 from Top.U.castMatrix_one4, mulVecLin_one, LinearMap.comp_id]; exact M.hControl5.1
  refine ⟨fun d => k.f.ext hPsiApp .one2 fun σ => by rw [k.f.inj v .one2 d σ, hRegular.1], k.f.ext' (hPsiApp.mul q) (v.mul q) fun t => by
    simpa only [map_mul, galoisMatrix_apply_symm, galoisMatrix_blockProjection] using congrArg (matrixRingEquiv (K.s t)) (y t).1, s, fun c b => ?_, fun x => ?_,
    left_combined_of_linear_input k R hPsiApp s fun t => (y t).2.2.1 _ R.mem.2.2.1.lie⟩
  · obtain ⟨X', v', b⟩ := exists_descent_of_commuting k R b
    exact k.f.ext' (v'.mul hPsiApp) (hPsiApp.mul v') fun t => by
      simpa only [map_mul, galoisMatrix_apply_symm] using congrArg (matrixRingEquiv (K.s t)) ((y t).2.1 _ (b (K.s t)))
  · simpa only [show hMem8 (1 : SquareMatrix D.n ℚ) = 1 from Top.U.castMatrix_one4, one_mulVec] using left_combined_of_linear_input k R₁ hPsiApp s (fun t => (y t).2.2.1 _
      fun Y b => M.hControl5.1.mem.2.2.1.lie _ ((R.lift Y b).elim fun x d => (congrArg (· ∈ 𝔪) d.1).mp (M.hControl5.1.ran _))) x
end PureShimura2.LieFrameReduction.S
