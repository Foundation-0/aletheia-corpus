/- Reading edition
Combines finiteness branches, span conditions, linear-algebra input, subspace bounds and
subdatum bases to prove bounded data attached to admissible subspaces under growth
domination.
-/

import P.SpecialPoints.K.KillingFormBounds
import P.PureShimura.S.SpecialFieldAndForwardStep

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.HeightLinearAlgebra
open PureShimura2 PureShimura2.L Matrix AlgebraicHeight IntermediateField Module
open PureShimura2.Top.U hiding Condition
open PureShimura2.W (reindexRat isIrreducibleDatum)
variable {F G : Sc} {R n m : ℕ} {D H : Datum2}

theorem bounded_subspace_datum (h : DominatesIterates F G) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (minLie : PureShimura2.F.MinimalLieDomainProperties) (sp : LinearGroup.BoundedSymplecticDiagonalization) (li : BoundedLinearSystemSolutions F) (hSignSq : tripleNormLimit F) (progression2 : BoundedSubspaceCount F) (sub : BoundedSubdatumBasis F) :
    ExistsBoundedSubdomainData G := fun D c 𝔱 U R b r => by
  have g := h.1
  have s := (bounded_datum_iff_lattice_and_point.1 b.1).1.mono (self_le_ground g R)
  have u := (progression2.1 D c 𝔱 R b).1 U r
  obtain ⟨H, φ, inj, hom, la, z⟩ := Top.KernelBound.exists_sub_domain_embedding overflow_le_bucket_capacity sp r.1.1 ((minLie D U c).2 r.1).2.1
  have iq := Top.KernelBound.ker_ratCast_eq_bot inj
  have e : U = LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin := (Top.KernelBound.eq_map_of_mem_iff la).trans (Submodule.map_top _)
  have hq := Top.KernelBound.lieHom_cast hom ℚ
  rw [← Top.KernelBound.realCast_intToRat] at z
  obtain ⟨H', β, β', ψ, hScaledNLe, -, -, hIndexCard, hCostLe, hSizeLe, hFirstBound, hSecondBound, hBBound⟩ := sub D H _ (φ.map Int.cast) c s (growthRate iq) hq (e ▸ u) (b.2.2.2.mono (self_le_ground g R)) z
  rw [← e] at hBBound
  have i : Function.Injective (ψ.map (Int.cast : ℤ → ℚ)).mulVec := fun x y q => by
    rw [hSecondBound, ← mulVec_mulVec, ← mulVec_mulVec] at q
    simpa [hIndexCard] using congrArg (β' *ᵥ ·) (LinearMap.ker_eq_bot.1 iq q)
  have w : ψ.map (Int.cast : ℤ → ℝ) = realMatrix (φ.map Int.cast) * realMatrix β := by rw [← ratMatrixToReal_mul, ← hSecondBound]; exact (Top.KernelBound.realCast_intToRat ψ).symm
  have Λ := Lattice3.ForwardStep2.forwardStep_of_injective_hom overflow_le_bucket_capacity minLie sp b.2.1 r (φ := ψ) (fun x y q => LinearGroup.intCastVec_injective (i ((LinearGroup.int_cast_mulVec_rat ψ x).symm.trans
      ((congrArg matrixCentralizer q).trans (LinearGroup.int_cast_mulVec_rat ψ y))))) (fun x => Matrix.map_injective (Int.castRingHom ℚ).injective_int (by
    have a := fun {n} (L : LieLattice2 n) x => show (ad L ℤ x).map (Int.castRingHom ℚ) = ad L ℚ _ from BinaryField.ad_map_ringHom (c := L.c) _ x
    simp only [Matrix.map_mul, a, modularAction]
    rw [show ψ.map (Int.castRingHom ℚ) = _ from hSecondBound, Matrix.mul_assoc, hScaledNLe.2.2.1, ← Matrix.mul_assoc, hq, mulVec_mulVec, Matrix.mul_assoc]))
    hBBound (by rw [w, ← mulVec_mulVec, ← Matrix.mul_assoc, show realMatrix β *ᵥ _ = _ from hCostLe]; exact (congrArg (· * realMatrix β) z).trans (Matrix.zero_mul _))
  obtain ⟨s1, s2⟩ := bounded_datum_iff_lattice_and_point.1 hSizeLe
  refine ⟨H', _, ψ, _, Λ, bounded_datum_mono (h.iterate_le_dominating_scale R 2) hSizeLe, hasBoundedSpanningSet.mono (h.iterate_le_dominating_scale R 3) fun x q => ?_, hFirstBound.mono (h.iterate_le_dominating_scale R 2), fun k => alg_bound_mono (height_bound_sub g (exists_model_with_given_periods g s1.1)
    (b.2.2.2.mono (up g R 0 3) k) (vector_height_bound_mul_vec g s1.1 ((Fintype.card_fin _).trans_le s1.2.1) (hFirstBound.map (Int.castRingHom ℝ)) s2 k)) (h.iterate_le_dominating_scale R 4)⟩
  obtain ⟨y, theta_mem_projective_cone, y2⟩ := (Submodule.span_le (p := Submodule.map (ψ.map (Int.cast : ℤ → ℚ)).mulVecLin (Submodule.span ℚ
    {x ∈ 𝔱.comap (ψ.map (Int.cast : ℤ → ℚ)).mulVecLin | IsIrreducibleClosed (F (F (F R))) x}))).2 (fun v a => by
      obtain ⟨y, theta_mem_projective_cone, rfl⟩ := Λ.tor.ge a.1
      exact ⟨y, Submodule.subset_span ⟨theta_mem_projective_cone, bounded_of_injective_mulVec2 li s1.1 s1.2.1 i (hFirstBound.map (Int.castRingHom ℚ)) a.2⟩, rfl⟩)
    (((hSignSq D _ U 𝔱 s).2.2.2 u).1 (b.2.2.1.mono (self_le_ground g R)) (Λ.tor.le ⟨x, q, rfl⟩))
  exact i y2 ▸ theta_mem_projective_cone

end PureShimuraBounds2.LatticeExpressionJoinBound.HeightLinearAlgebra
