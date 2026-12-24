/- Reading edition
Combines structural and analytic hypotheses to show theta coordinates and closed sets on
the pure Siegel space satisfy transfer compatibility under rescaling for the level
subgroup.
-/

import P.MixedShimura.C.ClosedSetTransportUnderSymmetries
import P.SpecialSubvarieties.O.OptimalityTransferUnderMaps

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Matrix Complex Siegel2 MvPolynomial ZilberPink3.ProjectiveTransfer
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem pure_transfer_compatible (hAtZero3 : AuxiliaryResults15) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement) (hAux52 : ConjugationTransportStatement) (pu : FaithfulEmbeddingsFromColumns) (tr : ProjectedTransportBound)
    (b1 : hBOne) (hb : isBoundedMeasurable2) (normExponent : MixedShimura2.DefiningMatrixHeightBound) (quadratic_limit_of_bounded_defect : MonomialCoordinateCompatibility) (hSpecial3 : ClosedZeroLocusOfGrowthBound) {g r M N : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}
    (G : Good g M c 𝒯) (hPos13 : 0 < N) (hDvd22 : N ∣ M) (D : AsympMonotone g r M ⊥)
    (sp : F.Spec (siegelBlockMatrices g r) D.θ D.SpecialSet2 D.toFamily2 D.KernelTestBounds (ex (1 / (2 * M ^ 2)))) {Γ : Subgroup (SubFamily (g + r))}
    (h1 : ∀ γ ∈ Γ, FixesLowVectors γ) (hN : ∀ γ : SubFamily (g + r), FixesLowVectors γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) :
    F.Closed2 (siegelBlockMatrices g r) D.coordForm = F.Closed2 (siegelBlockMatrices g r) (F.coordForm (co M)) ∧ transferCompatible (siegelBlockMatrices g r) (siegelBlockMatrices g r) (co M) (blockDilation (N : ℚ)⁻¹)
      D.SpecialSet2 (fourierJacobiSums Γ) (IsMixedSpecial Γ) (mixedOrbitRel Γ) {Y | ∃ 𝔥 T, IsAdmissibleExtension 𝔥 T ∧ Y = lieLocus 𝔥 T} := by
  have H : FiniteCoords := ⟨hAtZero3.hLTwo, hAtZero3.hSecondAux2, m1, rho_inv_mul_rho, base_ad_cube_mul_vec, hPullData⟩
  have hΓ : IsLowCongruenceSubgroup Γ := ⟨h1, N, hPos13, hN⟩
  have hM : 0 < M := G.grading_rep.1
  have s0 := D.symm
  have hBound := hb g r M c 𝒯 G
  obtain ⟨⟨hMonomial, md'⟩, -⟩ := normExponent g r M c 𝒯 G
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hPos13.ne'
  have hScaleInvMul := block_dilation_cancel (g := g) (r := r) (inv_mul_cancel₀ n)
  have hScaleMulInv := block_dilation_cancel (g := g) (r := r) (mul_inv_cancel₀ n)
  have hContractionProperty := fun t T (h : T ∈ siegelBlockMatrices g r) => (H.rescale_properties t h).1
  have u0 : ∀ 𝔥 : Lie (g + r), modular_uniform_below_budget g ⊥ ≤ 𝔥 := fun 𝔥 => LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp)
  have hClosedEq : F.Closed2 (siegelBlockMatrices g r) D.coordForm = F.Closed2 (siegelBlockMatrices g r) (F.coordForm (co M)) := (funext fun W => propext (by
    have := ((quadratic_limit_of_bounded_defect g r M c 𝒯 G ⊥ D).2.1 ⊤).2.1 W
    rw [Subfield.coe_top] at this
    refine this.trans (and_iff_left_of_imp fun cl T t => ?_)
    rw [(((hPullCompat g r).2.2 T (closed_subset_ambient cl t)).2.2.2.2.2 ⊥ s0).2.2.2]
    rintro _ ⟨S, h, rfl⟩
    obtain rfl : S = 0 := by simpa [baseChangeSubmodule] using h
    simpa [idempotent_combination_mul] using t))
  obtain ⟨-, e2, -⟩ := invariants_of_closed_eq hClosedEq D.SpecialSet2
  have hScaleIntertwinesAction : ∀ δ ∈ degree_closure_realization g r M, ∃ γ ∈ Γ, ∀ T ∈ siegelBlockMatrices g r, blockDilation (N : ℚ)⁻¹ (act2 γ.1 T) = act2 δ.1 (blockDilation (N : ℚ)⁻¹ T) := by
    have k : ∀ δ : SubFamily (g + r), FixesLowVectors δ → CongruentMod (2 * M) (castBlock δ.1) 1 →
        ∃ γ ∈ Γ, ∀ T ∈ siegelBlockMatrices g r, blockDilation (N : ℚ)⁻¹ (act2 γ.1 T) = act2 δ.1 (blockDilation (N : ℚ)⁻¹ T) := fun δ p h => by
      obtain ⟨γ₀, b, κ, d⟩ := H.exists_scaled_trace_projection p
      obtain ⟨γ, e, k⟩ := H.lift N d
      exact ⟨γ, hN γ e.gammaValid (k (CongruenceAndGaloisLifting.matrix_congr_of_dvd (hDvd22.mul_left 2) (H.base_block_eq_of_lift d ▸ h))), fun T t => H.inv_dilation_arithmetic_action hPos13 d e t⟩
    intro δ hδ
    rcases (hBound.hLiftCongr δ hδ).1 with h | ⟨rfl, h⟩
    · exact k δ ((hBound.mem δ).1 hδ).1 h
    · let m : SubFamily (g + 0) := ⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩
      obtain ⟨γ, x, y⟩ := k (m * δ) (fun j => j.elim0) fun i j => by
        have e : (castBlock (m * δ).1 - 1) i j = -(castBlock δ.1 - -1) i j := by
          simp [m, castBlock]; ring
        rw [e]; exact (h i j).neg_right
      refine ⟨γ, x, fun T t => ?_⟩
      rw [y T t, H.action_mul_apply3 (fun j => j.elim0) (fun j => j.elim0) (hContractionProperty _ T t), arithmetic_action_of_mem m.1,
        show intToRat m.1 = -1 by rw [← CongruenceAndGaloisLifting.rat_matrix_one, ← CongruenceAndGaloisLifting.rat_matrix_neg]]
      exact ((H.routing_lower_bound _).2.2.1 _).2
  have hFiniteCosetReps : ∃ S : Set (SubFamily (g + r)), S.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ S, γ' ∈ Γ ∧
      γ'⁻¹ * γ ∈ projectiveStabilizer H fun T => co M (blockDilation (N : ℚ)⁻¹ T) := by
    obtain ⟨S, hSFinite, hCosetReps⟩ := exists_finite_congruence_representatives (g := g) (r := r) (N * N) (Nat.mul_pos hPos13 hPos13) FixesLowVectors
    obtain ⟨S', rp'⟩ := hBound.fin
    have : ∀ δ : SubFamily (g + r), ∃ γ : SubFamily (g + r), FixesLowVectors δ → FixesLowVectors γ ∧
        ∀ T ∈ siegelBlockMatrices g r, blockDilation (N : ℚ)⁻¹ (act2 γ.1 T) = act2 δ.1 (blockDilation (N : ℚ)⁻¹ T) := fun δ => by
      by_cases p : FixesLowVectors δ
      · obtain ⟨γ₀, b, κ, d⟩ := H.exists_scaled_trace_projection p
        obtain ⟨γ, e, -⟩ := H.lift N d
        exact ⟨γ, fun _ => ⟨e.gammaValid, fun T t => H.inv_dilation_arithmetic_action hPos13 d e t⟩⟩
      · exact ⟨1, fun q => absurd q p⟩
    choose u hu using this
    refine exists_finite_coset_reps_in_subgroup (hSFinite.image2 (fun a b => a * u b) S'.finite_toSet) fun γ m => ?_
    obtain ⟨γ', a, b, d, -⟩ := hCosetReps γ (hΓ.1 γ m)
    have hProductMem := FixesLowVectors.mul (FixesLowVectors.inv2 b) (hΓ.1 γ m)
    obtain ⟨δ, p, k⟩ := H.drop hPos13 hProductMem d
    obtain ⟨δ', x, y, w⟩ := (rp' δ p).2
    refine ⟨_, Set.mem_image2_of_mem a x, ?_⟩
    rw [_root_.mul_inv_rev, mul_assoc]
    refine ⟨FixesLowVectors.mul (FixesLowVectors.inv2 (hu δ' y).1) hProductMem, fun T t => ?_⟩
    have t1 := H.arithmetic_action_mem (FixesLowVectors.inv2 (hu δ' y).1) (H.arithmetic_action_mem hProductMem t)
    have := (hu δ' y).2 _ t1
    rw [(H.arithmetic_action_inv_cancel (hu δ' y).1 (H.arithmetic_action_mem hProductMem t)).1, k T t] at this
    have q := ((hBound.mem _).1 w).2 _ (hContractionProperty (N : ℚ)⁻¹ T t)
    rwa [H.action_mul_apply3 p (FixesLowVectors.inv2 y) (hContractionProperty _ T t), this, (H.arithmetic_action_inv_cancel y (hContractionProperty _ _ t1)).2, ← H.action_mul_apply3 hProductMem (FixesLowVectors.inv2 (hu δ' y).1) t] at q
  obtain ⟨e, e0, hThetaWeight⟩ := wt H hAtZero3.hThetaExtension G.grading_rep (θ := fun T => co M (blockDilation (N : ℚ)⁻¹ T)) fun T t x => by
    rw [coord_none_eq_thetaNull b1 (hContractionProperty _ T t), (H.rescale_properties _ t).2.1]
  have s1 : ∀ S', D.SpecialSet2 S' ↔ ∃ Y ∈ {Y | ∃ 𝔥 T, IsAdmissibleExtension 𝔥 T ∧ Y = lieLocus 𝔥 T}, S' = up (siegelBlockMatrices g r) (co M) (blockDilation (N : ℚ)⁻¹) Y := by
    intro S'
    constructor
    · rintro ⟨𝔥, T, a, -, rfl⟩
      obtain ⟨hPrime7, x, y⟩ := exists_admissible_scale_image H hPullCompat pu N a
      refine ⟨_, ⟨hPrime7, _, x, rfl⟩, ?_⟩
      rw [upperSet_eq_closure_image H hBound fun T t => hContractionProperty _ T t.1, ← y, Set.image_image]
      simp only [hScaleInvMul, Set.image_id']
    · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
      obtain ⟨hPrime7, x, y⟩ := exists_admissible_scale_image H hPullCompat pu (N : ℚ)⁻¹ a
      exact ⟨hPrime7, _, x, u0 _, by rw [upperSet_eq_closure_image H hBound fun T t => hContractionProperty _ T t.1, y]⟩
  obtain ⟨τ, hτ⟩ := (hAtZero3.hCoefficientNorm g).2.2.2
  obtain ⟨𝔭, -, hp⟩ := (hPullCompat g r).2.1
  obtain ⟨p1, p2, hAtZero⟩ := hp _ (H.mem_hom_iff_intertwines hτ 0 isSymm_zero)
  refine ⟨hClosedEq, transfer_compatible_of_group_action hAtZero3.hNSucc hAtZero3.hBinaryInput tr (a := fun γ : SubFamily (g + r) => act2 γ.1) (Γ := Γ) (σ := blockDilation (N : ℚ)⁻¹) (R := mixedOrbitRel Γ)
    (hAtZero3.hFieldInput _ _ _ _ _ md').1 (e2 (hAtZero3.hDyadicTheta _ _ _ _ _ _ _ _ _ D.model sp).1) md'.ne
    (hContractionProperty _) ((s1 _).2 ⟨_, ⟨𝔭, _, p1, p2.symm⟩, rfl⟩)
    (fun T t => ⟨CongruenceAndGaloisLifting.arithmeticAction_one_apply H.routing_lower_bound T, fun γ a => ⟨H.arithmetic_action_mem (hΓ.1 γ a) t, fun δ b => H.action_mul_apply3 (hΓ.1 γ a) (hΓ.1 δ b) t⟩⟩)
    (fun _ _ _ => Iff.rfl) (fun γ a W h => preimage_scaled_action_closed H b1 hBound hM hDvd22 (hΓ.1 γ a) h)
    (hFiniteCosetReps.imp fun S h => ⟨h.1, fun γ a => (h.2 γ a).imp fun _ b => ⟨b.1, b.2.1, b.2.2.2⟩⟩) (fun p a q b h => ?_) ?_ ?_
    {Y | ∃ 𝔥 T, IsAdmissibleExtension 𝔥 T ∧ Y = lieLocus 𝔥 T} ?_ (fun S => ⟨?_, ?_⟩) fun S' _ => s1 S'⟩
  · obtain ⟨δ, x, y⟩ := hBound.sep _ (hContractionProperty _ p a) _ (hContractionProperty _ q b) h
    obtain ⟨γ, u, w⟩ := hScaleIntertwinesAction δ x
    exact ⟨γ, u, by rw [← hScaleMulInv q, y, ← w p a, hScaleMulInv]⟩
  · rintro _ ⟨k, s, f, hf, rfl⟩
    have hSumTransform : HasModularTransformationLaw Γ k (∑ μ ∈ s, f μ) := fun γ a T t => by
      simp only [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ m => (hf μ m).inv γ a T t
    refine ⟨?_, fun γ a T t h => by rw [hSumTransform γ a T t, h, mul_zero]⟩
    have w := pow_mem_jacobiSpan respectsWeights_univ (d := 0) (linearMap_mem_span_of_generators (Q := Set.univ) (LinearMap.funLeft ℂ ℂ (blockDilation N))
      (fun μ _ f h => (h.blockDilation H N).scheme_bound_of_auxiliary_inputs trivial)
      (Submodule.sum_mem _ fun μ m => (hasThetaTransport_of_fourierJacobi H G hΓ (hf μ m)).scheme_bound_of_auxiliary_inputs trivial)) e
    generalize ∑ μ ∈ s, f μ = F at hSumTransform w
    have := dropUnit (σ := blockDilation (N : ℚ)⁻¹) (hContractionProperty _) (zero_set_closed_of_homogeneous b1 hSpecial3 G hBound w fun T t T' t' s hs => by
      obtain ⟨δ, x, rfl⟩ := hBound.sep T t T' t' ⟨s, fun z => md'.ne T' t' (by rw [hs, z, zero_smul]), hs⟩
      obtain ⟨γ, u, y⟩ := hScaleIntertwinesAction δ x
      have hScaledT := y _ (hContractionProperty N T t)
      rw [hScaleInvMul] at hScaledT
      have := hThetaWeight γ (hΓ.1 γ u) (fun T t => by rw [y T t]; exact ((hBound.mem δ).1 x).2 _ (hContractionProperty _ T t)) _ (hContractionProperty N T t) s
        (by rw [hScaledT, hScaleInvMul, hs])
      change F _ ^ e = _ * F _ ^ e
      rw [← hScaledT, hScaleMulInv, hSumTransform γ u _ (hContractionProperty N T t), mul_pow, ← pow_mul, mul_comm k, pow_mul, ← this, ← pow_mul]
      congr 2; ring)
    convert this using 1
    refine Set.ext fun T => and_congr_right fun t => ?_
    simp [hContractionProperty _ T t, hScaleMulInv, e0.ne']
  · rintro _ ⟨k, P, hP, -, rfl⟩
    have w := pow_mem_jacobiSpan respectsWeights_traceNonneg (d := 0) (homogeneous_eval_mem_jacobiSpan respectsWeights_traceNonneg (d := 0) (x := fun T => co M (blockDilation (N : ℚ)⁻¹ T))
      (fun x => ((hasThetaTransport_coord H b1 G hBound x).blockDilation H _).scheme_bound_of_auxiliary_inputs (traceNonneg_scaled_profile _ _)) hP) (2 * e)
    rw [mul_one, mul_assoc] at w
    obtain ⟨j, F, a, b, d⟩ := exists_modular_form_zero_iff_orbit H G.grading_rep hΓ.1 hFiniteCosetReps respectsWeights_traceNonneg (d := 0) w fun γ m T t => by
      obtain ⟨s, -, hs⟩ : NonzeroScalarProportional (co M (blockDilation (N : ℚ)⁻¹ T)) (co M (blockDilation (N : ℚ)⁻¹ (act2 γ.1 T))) := m.2 T t
      have := CongruenceAndGaloisLifting.evalTwo_smul_of_isHomogeneous hP (RingHom.id ℂ) s (co M (blockDilation (N : ℚ)⁻¹ T))
      change eval _ P ^ _ = _ * eval _ P ^ _
      rw [pow_mul _ e, ← hThetaWeight γ m.1 m.2 T t s hs, hs, ← pow_mul, mul_comm _ k, pow_mul s, ← mul_pow]
      exact congrArg (· ^ _) this
    obtain ⟨s, u, x, rfl⟩ := split H hΓ.1 a (fun μ h => h.1) b
    exact ⟨_, ⟨_, s, u, fun μ m => (x μ m).2.1.is_fourier_jacobi_form H hAtZero3.hTripleForm G.grading_rep (x μ m).1 (x μ m).2.2, rfl⟩,
      fun T t => (d T t).trans (by simp [e0.ne'])⟩
  · rintro _ ⟨𝔥, T, a, rfl⟩
    exact ⟨fun _ h => h.1, fun γ m => let ⟨hPrime7, x, y⟩ := exists_admissible_image_orbit H hAtZero3.hRouting2 hAux52 (hΓ.1 γ m) a; ⟨hPrime7, _, x, y⟩⟩
  · rintro ⟨𝔥, ⟨T, t⟩, rfl⟩
    obtain ⟨-, -, x, -, y, -⟩ := (hPullCompat g r).2.2 T t.1
    obtain ⟨hPrime7, a, b⟩ := y 𝔥 t
    exact ⟨_, ⟨hPrime7, T, a, rfl⟩, by rw [(x hPrime7 a).2, b]⟩
  · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
    have := (((hPullCompat g r).2.2 T a.1).2.2.1 𝔥 a).2
    exact ⟨𝔥, ⟨T, this ▸ ⟨a.1, by rw [sub_self]; exact zero_mem _⟩⟩, by rw [this]⟩

end MixedShimura2.ProjectiveTransfer
