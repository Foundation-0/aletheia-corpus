/- Reading edition
Combines Galois invariance of rational points, torsion generation and coordinate height
estimates to bound the sum of logarithmic norms of exceptional primes.
-/

import P.Heights.C.CanonicalHeightReductionStatements
import P.Heights.E.ExceptionalPrimesAndDiscriminantBounds
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P
open CategoryTheory AlgebraicGeometry AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix Module Additive NumberField
open ArithmeticCore.AbelianHeights2 (AbelianVariety2)

theorem errorSubspace.perm_apply_eq_of_fixes_torsion {K : Ground2} {A : AbelianVariety2 K} (g : absoluteGaloisGroup K) (P : CanonicalHeights2.RationalPoints A) : g • up A P = up A P := Hypotheses.CoordinateFamily.ext (by
  show Spec.map (CommRingCat.ofHom (g.1 : Q →+* Q)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Q)) ≫ (toMul P).left =
    Spec.map (CommRingCat.ofHom (algebraMap K Q)) ≫ (toMul P).left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, Hypotheses.galois_comp_algebra_map])

theorem badLocus (slot_degree_growth_bounds : CanonicalHeights2.TowerGrowthBounds) (hk : CanonicalHeights2.ProjectiveHeightLaws) (addition_law_arithmetic_assembly : CanonicalHeights2.InertiaFixesTorsionInClosure) (projective_equivariance_of_torsion : CanonicalHeights2.ClosureAndGaloisTransferFromTorsion) (periodPoints2 : CanonicalHeights2.MainStatement2) (projective_chart_result_of_embedding : CanonicalHeights2.EmbeddingCoordinateProperties) (eight_block_decomp_of_endomorphism_push : CanonicalHeights2.EightBlockHomDecomposition) (ind : CanonicalHeights2.InducedHomFamilyExists) (endomorphism_push_properties : CanonicalHeights2.EndomorphismPushProperties) (gen : CanonicalHeights2.PrimeToPTorsionGeneration)
    (model_bound_of_growth_and_coordinates : CanonicalHeights2.PeriodCoordinatesSatisfyDomain) (rat : CanonicalHeights2.RationalImageAndCanonicalHeightBound) : CanonicalHeights2.BadReductionLogNormBound := by
  intro K _ A m c s hA t H t0 ge hBound
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := periodPoints2 _ s.e s.W s.κ s.ε s.θ s.hFinMod
  have hFinMod := model_bound_of_growth_and_coordinates K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, -, hPsiProp, -⟩ := eight_block_decomp_of_endomorphism_push K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨hOneLeITwo, hAlphaAddLe, -, hScaledConstLe, -⟩ := hF (ψ 4) (e1 4).1
  obtain ⟨c1, c2, hEmbedChart, -⟩ := (projective_chart_result_of_embedding K A m c).2.2 s.y s.emb.projective_chart_result_of_embedding
  obtain ⟨N, hNProp, hNSpec, hN⟩ := addition_law_arithmetic_assembly _ T _ s.k _ _ x _ τ hFinMod K (GeometricPoint2 A) (fun γ => DistribMulAction.toAddEquiv (GeometricPoint2 A) (toAbsoluteGaloisGroup le_rfl γ)) (F (ψ 4))
    (up A '' {P | c.canonicalHeight8 P ≤ t}) (17 * t) H (hScaledConstLe hPsiProp) (mul_nonneg (by norm_num) t0) hBound (by
      rintro _ ⟨P, hP, rfl⟩
      obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt (ψ 4) (e1 4).1 _ 1 hOneLeITwo (e1 4).2 P
      have hP' : c.canonicalHeight8 P ≤ t := hP
      rw [Nat.cast_one] at r2
      exact ⟨fun γ => errorSubspace.perm_apply_eq_of_fixes_torsion _ P, r1, r2.trans (by linarith)⟩)
  obtain ⟨S, s1, s2⟩ := errorSubspace.exists_prime_support_log_norm_bound K N hNProp
  refine ⟨S, fun w hw γ hγ ⟨p, hp, e, h1, h2⟩ n P hn hP => ?_, ?_⟩
  · obtain ⟨v, v1, v2, v3⟩ := errorSubspace.sum_product_of_injective_placement e
    have nd : ∀ n : ℕ, (n : 𝓞 K) ∉ w.asIdeal → ¬ p ∣ n := fun n a d => a ((h1 _).2 (by simpa using (v3 n).1 d))
    obtain ⟨σ, hσ⟩ : ∃ σ : Q ≃ₐ[K] Q, σ = AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) hγ := ⟨_, rfl⟩
    have key : ∀ P' ∈ AddSubgroup.closure {P' | ∃ (f : endAlgebra A) (b : GeometricPoint2 A) (n' : ℕ), IsMonHom f ∧ b ∈ valClosure s.y (AddSubgroup.closure (up A '' {P | c.canonicalHeight8 P ≤ t})) ∧
        ¬ p ∣ n' ∧ n' • b = 0 ∧ P' = push f b}, toAbsoluteGaloisGroup le_rfl σ • P' = P' := fun P' h => by
      induction h using AddSubgroup.closure_induction with
      | mem _ h =>
        obtain ⟨f, b, n', f1, hFixed, hTagCapacity, hIndexCardLe, rfl⟩ := h
        have hFixB : toAbsoluteGaloisGroup le_rfl σ • b = b := hN v v1 ((v3 N).2 (nd N (s1 w hw))) σ n' b (fun z a => by rw [v2] at a ⊢; rw [hσ]; exact h2 z a) ((v3 n').2 hTagCapacity) hIndexCardLe
          (((projective_equivariance_of_torsion (GeometricPoint2 A) _ _ s.y (x ∘ F (ψ 4)) σ.toRingEquiv (DistribMulAction.toAddEquiv (GeometricPoint2 A) (toAbsoluteGaloisGroup le_rfl σ)) (fun a => ⟨c1 a, (hFinMod.ext L hL).ne _⟩) c2 hAlphaAddLe
            (hEmbedChart (toAbsoluteGaloisGroup le_rfl σ))).1 _).2 hFixed)
        rw [← (endomorphism_push_properties K A m c s f f1).2.1, hFixB]
      | zero => exact smul_zero _
      | add _ _ _ _ a b => rw [smul_add, a, b]
      | neg _ _ a => rw [smul_neg, a]
    have := key P (gen K A m c s _ ge p n hp.out (nd n hn) P hP)
    rw [hσ] at this
    exact this
  · exact errorSubspace.error_le_pow_mul_height _ _ _ _ _ finrank_pos s.fd.2 (slot_degree_growth_bounds.1 1 5 _ _ (by decide) (lt_ack_right 5 A.dim).le) (le_trans (le_add_left (by decide)) (slot_degree_growth_bounds.2.1 5 _))
      ((slot_degree_growth_bounds.2.2.1 5 _ _ le_rfl).trans ((slot_degree_growth_bounds.2.2.2.2.1 _ (by decide) _ (ack_pos 5 A.dim)).trans (errorSubspace.ack_five_ack_five_le_ack_eight A.dim))) H t _ _
      ((hk _ Unit _ 0).1.trans (hBound 0 Fin.elim0)) t0 hNSpec s2

end CanonicalHeights2.P
