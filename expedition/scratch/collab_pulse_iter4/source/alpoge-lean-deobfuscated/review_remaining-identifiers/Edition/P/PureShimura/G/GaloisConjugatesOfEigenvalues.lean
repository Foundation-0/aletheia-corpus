/- Reading edition
Shows degree blocks are stable under field automorphisms of ℂ and builds an algebraic
generator whose Galois conjugates realize every eigenvalue of a commuting rational matrix.
-/

import P.PureShimura.T.TorusCentralizersInSemisimpleLie
import P.PureShimura.B.BaseChangeOfCentralizerSpans
import P.PureShimura.P.PadicRootApproximationMembership
import P.PureShimura.P.PadicComplexFrobeniusExtension
import P.PureShimura.G.GaloisTwistedSplitGadgets
import P.Siegel.T.ThetaLevelShiftsAndGaloisDescent
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples
import P.Siegel.C.ComplexAutomorphismToolkit

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryField
open Matrix Polynomial PureShimura2.L PureShimura2.LT.A IntermediateField

theorem mem_of_galois_fixed (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] {c : ℂ} (h : ∀ σ : IsIntegralAutomorph, (∀ y ∈ K, σ y = y) → σ c = c) : c ∈ K :=
  Siegel2.IsKeyConsistent.mem_of_fixed_by_automorphisms5 (Siegel2.F.complex_automorphism_toolkit Siegel2.F.complex_extensions_and_independence) (K := K.toSubfield) (Module.finBasis ℚ K).equivFun.injective.countable h
theorem galois_mem_degreeBlock {n : ℕ} {U : RationalSubspace n} {x} (σ : IsIntegralAutomorph) (h : x ∈ degreeBlock U) : S σ x ∈ degreeBlock U :=
  mem_rationalSpan_iff_forall_functional.2 fun φ => mem_rationalSpan_iff_forall_functional.1 h (φ ∘ₗ σ.toRingHom.toRatAlgHom.toLinearMap)
theorem exists_primitive_elem {D : Datum2} {E} (p : Top.FrameReduction D E) (q : IsLieStructure D.L.c) : ∃ θ : ℂ, IsIntegral ℚ θ ∧
    (∀ b ∈ E, star b = b → ∃ s : ℚ[X], aeval θ s = b) ∧ ∃ ω : SquareMatrix D.n ℚ, (∀ x, ω * ad D.L ℚ x = ad D.L ℚ x * ω) ∧
      aeval ω (minpoly ℚ θ) = 0 ∧ ∀ (μ : ℂ) v, v ≠ 0 → ω.map (algebraMap ℚ ℂ) *ᵥ v = μ • v → ∃ σ : IsIntegralAutomorph, σ θ = μ := by
  obtain ⟨θ, t1, t2, hThetaGen, hThetaSpec, -⟩ := sum_product_of_injective_placement p.cm
  have it : IsIntegral ℚ θ := t2.tower_top
  refine ⟨θ, it, fun b b1 b2 => ?_, ?_⟩
  · have := adjoin.finiteDimensional it
    exact (Algebra.adjoin_singleton_eq_range_aeval ℚ θ).le ((adjoin_simple_toSubalgebra_of_isAlgebraic it.isAlgebraic).le
      (mem_of_galois_fixed ℚ⟮θ⟯ fun σ a => hThetaSpec σ (.refl ℂ) (a θ (mem_adjoin_simple_self ℚ θ)) b b1 b2))
  let T : ℂ → Set (Vec2 D.n ℂ) := fun μ => {v | ∃ j σ, ∃ x ∈ generatedLieSubmodule D.L (p.P j).e (p.P j).f, σ θ = μ ∧ v = S σ x}
  have z : ∀ i j, i ≠ j → ∀ x ∈ degreeBlock (p.U i), ∀ y ∈ degreeBlock (p.U j), structureMatrix3 D.L.c ℂ x *ᵥ y = 0 := fun i j n x a y b =>
    mulVec_eq_zero_on_extension (fun y r => q.swapLabel (mulVec_eq_zero_on_extension (fun x s => by rw [← ad_map_ringHom, down2]; exact mem_centralizer_iff2.1 (p.sum.2 i j n s) y r)
      (mem_extension_iff_dual_comp_mem.2 (mem_rationalSpan_iff_forall_functional.1 a)))) (mem_extension_iff_dual_comp_mem.2 (mem_rationalSpan_iff_forall_functional.1 b))
  have m : ∀ j σ, ∀ x ∈ generatedLieSubmodule D.L (p.P j).e (p.P j).f, S σ x ∈ Submodule.span ℂ (⋃ μ, T μ) := fun j σ x a =>
    Submodule.subset_span (Set.mem_iUnion.2 ⟨_, j, σ, x, a, rfl, rfl⟩)
  have sub : Lie.Sub D.L (Submodule.span ℂ (⋃ μ, T μ)) := fun x a y b =>
    (Submodule.span_le (p := (Submodule.span ℂ (⋃ μ, T μ)).comap ((B D.L).flip y))).2 (fun x a' =>
      (Submodule.span_le (p := (Submodule.span ℂ (⋃ μ, T μ)).comap (B D.L x))).2 (fun y b' => by
        obtain ⟨_, i, σ, x, a, -, rfl⟩ := Set.mem_iUnion.1 a'
        obtain ⟨_, j, ρ, y, b, -, rfl⟩ := Set.mem_iUnion.1 b'
        change B D.L (S σ x) (S ρ y) ∈ Submodule.span ℂ (⋃ μ, T μ)
        rcases eq_or_ne i j with rfl | n
        · rw [← galoisMap_galoisMap_symm ρ (S σ x), ← galoisMap_bracket]
          exact m i ρ _ (defectIdeal _ (galois_mem_degreeBlock _ (galois_mem_degreeBlock _ (generated_le_block _ a))) b)
        · exact (congrArg (· ∈ _) (z i j n _ (galois_mem_degreeBlock _ (generated_le_block _ a)) _ (galois_mem_degreeBlock _ (generated_le_block _ b)))).mpr (zero_mem _)) b) a
  obtain ⟨ω, P, P', d, e, f, g, c⟩ := q.lieCenter T (top_unique fun v _ => extend_le (K := ℚ) (U := ⊤) (W := .span ℂ (⋃ μ, T μ)) (fun x _ =>
    (iSup_le fun j x a => gen (p.P j) sub (fun σ i => m j σ _ (e_mem_generated i)) (mem_rationalSpan_iff_forall_functional.2 (mem_extension_iff_dual_comp_mem.1 (mem_extend a))) : ⨆ j, p.U j ≤
      ((Submodule.span ℂ (⋃ μ, T μ)).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)) (p.sum.1.ge trivial))
      (mem_extension_iff_dual_comp_mem.2 fun _ => trivial)) (by
    rintro _ _ n _ ⟨i, σ, x, a, rfl, rfl⟩ _ ⟨j, ρ, y, b, rfl, rfl⟩
    rcases eq_or_ne i j with rfl | n'
    · exact (degree_blockSum_ge (p.P i)).stabilizer_proj_eq_of_cond_indep (p.bounded_equiv_of_indep_specialization i).1 (fun r => n (r θ t1 hThetaGen)) a b
    · exact z i j n' _ (galois_mem_degreeBlock _ (generated_le_block _ a)) _ (galois_mem_degreeBlock _ (generated_le_block _ b)))
  have r : ∀ τ : IsIntegralAutomorph, ω.map τ = ω := fun τ => ext_of_mulVec_columns (P := P.map τ) (P' := P'.map τ) (by rw [← Matrix.map_mul, e]; simp) fun i => by
    obtain ⟨j, σ, x, a, b, s⟩ := f i
    exact (galoisMap_mulVec τ _ ω).symm.trans ((congrArg _ (g _ _ (f i))).trans ((galoisMap_smul τ _ _).trans
      (g _ _ ⟨j, σ.trans τ, x, a, congrArg τ b, congrArg (S τ) s⟩).symm))
  choose w hw using fun i j => mem_bot.1 (mem_of_galois_fixed ⊥ fun τ _ => congrFun₂ (r τ) i j)
  obtain rfl : (of w).map (algebraMap ℚ ℂ) = ω := Matrix.ext hw
  have h := (mul_diagonal_iff_mulVec_cols _ _ _).2 fun i => g _ _ (f i)
  have u := @Matrix.map_injective (Fin D.n) (Fin D.n) _ _ _ (algebraMap ℚ ℂ).injective
  refine ⟨of w, fun x => u (Matrix.map_mul.trans (Eq.trans ?_ Matrix.map_mul.symm)), u ((aeval_map _ _ _).trans
    (((aeval_eq_zero_iff_eval_diagonal e h).2 fun i => ?_).trans (Matrix.map_zero _ (map_zero _)).symm)), fun μ v a b => ?_⟩
  · exact ad_map_ringHom (c := D.L.c) (algebraMap ℚ ℂ) x ▸ c _
  · obtain ⟨j, σ, x, a, b, s⟩ := f i
    rw [eval_map_algebraMap, ← b]
    exact (aeval_algHom_apply σ.toRingHom.toRatAlgHom θ _).trans (by rw [minpoly.aeval, map_zero])
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (show P' *ᵥ v ≠ 0 from fun s => a (by rw [← one_mulVec v, ← e, ← mulVec_mulVec, s, mulVec_zero]))
    obtain ⟨j, σ, x, -, s, -⟩ := f i
    exact ⟨σ, s.trans (co e h b hi)⟩
theorem rank_and_reduction_of_inputs (r : ℕ) [Fact r.Prime] : ∃ j : PadicAlgCl r →+* ℂ, ∀ σ : IsIntegralAutomorph, ∃ ν : AbsoluteValue ℂ ℝ, IsNonarchimedean ν ∧ ν r < 1 ∧
    ∀ a, ν (σ.symm.toRingHom.comp j a) = ‖a‖ := by
  obtain ⟨j⟩ := PadicFrobeniusLift.CompletionExtension.first_joint_of_inputs r
  refine ⟨j.symm.toRingHom.comp (PadicFrobeniusLift.CompletionExtension.co r), fun σ => ⟨(NormedField.toAbsoluteValue ℂ_[r]).comp (f := (σ.trans j).toRingHom)
    (σ.trans j).injective, fun a b => (congrArg norm (map_add (σ.trans j) a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _),
    ((congrArg norm ((map_natCast (σ.trans j) r).trans (map_natCast (PadicFrobeniusLift.CompletionExtension.co r) r).symm)).trans (PadicFrobeniusLift.CompletionExtension.norm_coe_padicAlgCl r _)).trans_lt ?_,
    fun a => (congrArg norm ((σ.trans j).apply_symm_apply (PadicFrobeniusLift.CompletionExtension.co r a))).trans (PadicFrobeniusLift.CompletionExtension.norm_coe_padicAlgCl r a)⟩⟩
  rw [← map_natCast (algebraMap ℚ_[r] _), norm_algebraMap']
  exact Padic.norm_p_lt_one
theorem hundred_le_lam {D : Datum2} {U E} (q : IsLieStructure D.L.c) (f : Top.CoordDual D U) (p : Top.FrameReduction D E) (r : ℕ) [Fact r.Prime]
    (exists_iterated_contraction : Top.IteratedContraction r (Module.finrank ℚ U) E) : SourceHypotheses.CentralizerWitnessesForSeparableAdjoints D r U := by
  obtain ⟨θ, it, t1, ω, hOmegaBasis, hOmegaSpec, weights⟩ := exists_primitive_elem p q
  obtain ⟨j, hj⟩ := rank_and_reduction_of_inputs r
  refine q.hundred_le_lam (k := PadicAlgCl r) f.2 f.1 hOmegaBasis (minpoly.irreducible it).separable hOmegaSpec fun μ v v0 e g g1 g2 α z => ?_
  obtain ⟨σ, hσ⟩ := weights (j μ) (j ∘ v) (fun t => v0 (funext fun i => (map_eq_zero j).1 (congrFun t i))) (by
    rw [show ω.map (algebraMap ℚ ℂ) = ((ω.map (algebraMap ℚ ℚ_[r])).map (algebraMap _ (PadicAlgCl r))).map j by ext; simp, ← map_comp_mulVec2, e]
    exact funext fun _ => map_mul j _ _)
  obtain ⟨ν, n1, hNuPos, hNuSpec⟩ := hj σ
  refine exists_poly_of_approximable_roots _ ν hNuSpec μ (fun g g1 g2 x x0 ε ε0 => ?_) g1 g2 z
  obtain ⟨b, b1, b2, hIndexBound⟩ := exists_iterated_contraction ν n1 hNuPos g g1 g2 x x0 ε ε0
  obtain ⟨s, rfl⟩ := t1 b b1 b2
  exact ⟨s, by rwa [show σ.symm.toRingHom.comp j μ = θ from (congrArg σ.symm hσ.symm).trans (σ.symm_apply_apply θ)]⟩
theorem exists_small_odd_prime : SourceHypotheses.uniformPrimeForSubspacePoints := fun _ U ⟨f, _, p, _, r, hr, hrSpec, exists_iterated_contraction⟩ =>
  have := Fact.mk hr
  ⟨r, this, by omega, fun _ hy m => ⟨U, ⟨hy, f.1, m⟩, hundred_le_lam (structureConsts_of_mem hy) f p r exists_iterated_contraction⟩⟩

end PureShimura2.BinaryField
