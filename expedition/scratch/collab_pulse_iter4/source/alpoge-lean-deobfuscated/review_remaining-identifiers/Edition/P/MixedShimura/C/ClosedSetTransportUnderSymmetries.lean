/- Reading edition
Shows closed sets, dimensions and optimality notions transfer between equal closed-set
families, and that symplectic actions and rational scalings preserve closedness and
admissible special loci.
-/

import P.MixedShimura.R.RescalingAndLevelLowering

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Matrix Complex Siegel2 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}

theorem invariants_of_closed_eq {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : F.Closed2 X 𝓕 = F.Closed2 X 𝓕') (SpecialSet2 : Set A → Prop) :
    F.dim X 𝓕 = F.dim X 𝓕' ∧ (F.hasSpecialClosure X 𝓕 SpecialSet2 → F.hasSpecialClosure X 𝓕' SpecialSet2) ∧ (F.OptFinite2 X 𝓕 SpecialSet2 → F.OptFinite2 X 𝓕' SpecialSet2) := by
  have a : F.Subvariety2 X 𝓕 = F.Subvariety2 X 𝓕' := by unfold F.Subvariety2; rw [h]
  have b : F.dim X 𝓕 = F.dim X 𝓕' := by unfold F.dim F.chains2; rw [a]
  refine ⟨b, ?_, ?_⟩
  · unfold F.hasSpecialClosure; rw [a]; exact id
  · unfold F.OptFinite2 F.Optimal2 F.sectionMassDefect; rw [a, b]; exact id

theorem preimage_action_closed (H : FiniteCoords) (blockSumEmbedding : ThetaFamilyStructure g r M 𝒯) {γ : SubFamily (g + r)} (p : FixesLowVectors γ) {W} (h : F.Closed2 (siegelBlockMatrices g r) (F.coordForm (co M)) W) :
    F.Closed2 (siegelBlockMatrices g r) (F.coordForm (co M)) {T ∈ siegelBlockMatrices g r | act2 γ.1 T ∈ W} := by
  obtain ⟨e, e0, normExponent⟩ := blockSumEmbedding.mono
  obtain ⟨π, ζ, -, -, k⟩ := normExponent γ p
  refine closed_preimage_scaled_reindex (fun T t => H.arithmetic_action_mem p t) (fun x => ζ (x.1, (π x.1).symm x.2)) (fun x => (x.1, (π x.1).symm x.2))
    (fun T t => ?_) h
  obtain ⟨s, s1, s2⟩ := k T t
  refine ⟨s, fun z => pow_ne_zero e (H.det_den_ne_zero p t) (by rw [← s1, z, zero_pow (by omega)]), funext fun x => ?_⟩
  simpa [mul_assoc] using s2 (x.1, (π x.1).symm x.2)

theorem preimage_scaled_action_closed (H : FiniteCoords) (b1 : hBOne) (blockSumEmbedding : ThetaFamilyStructure g r M 𝒯) (hM : 0 < M) {N : ℕ} (hDvd22 : N ∣ M) {γ : SubFamily (g + r)} (p : FixesLowVectors γ)
    {W} (h : F.Closed2 (siegelBlockMatrices g r) (F.coordForm (co M)) W) :
    F.Closed2 (siegelBlockMatrices g r) (F.coordForm fun T => co M (blockDilation (N : ℚ)⁻¹ T)) {T ∈ siegelBlockMatrices g r | blockDilation (N : ℚ)⁻¹ (act2 γ.1 T) ∈ W} := by
  obtain ⟨γ₀, b, κ, d⟩ := H.exists_scaled_trace_projection p
  obtain ⟨δ, e⟩ := H.exists_block_lift_of_integral_correction γ₀ (0 : IsPowerProductForm g r ℤ) (c := 0) isSymm_zero fun i j => ⟨0, by simp [hBoxCompat]⟩
  obtain ⟨L, rfl⟩ := hDvd22
  have n0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_right hM).ne'
  have hLNe : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_left hM).ne'
  have hIntegral66 : ∀ (o : UpperIndex r) j, ∃ n : ℤ, pairIndicator o j = n := fun o j => by
    rcases o with _ | o
    · exact ⟨0, rfl⟩
    · simp only [pairIndicator, Option.elim]; split_ifs
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩]
  choose m hm using hIntegral66
  have hMatVec : ∀ o, (realMatrix ((N : ℚ)⁻¹ • hBoxCompat b) *ᵥ fun j => (pairIndicator o j : ℝ)) =
      fun i => ((L * (b *ᵥ m o) i : ℤ) : ℝ) / (N * L : ℕ) := fun o => by
    funext i
    simp only [Matrix.mulVec, dotProduct, hm, realMatrix, hBoxCompat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  choose π ζ hπ using fun x : PreservesUpper g r (N * L) => fiber_bound_of_surj hM (fun i => L * (b *ᵥ m x.1) i) x.2
  have hyPolar := fun v => complexify_isSymm (H.shift_isSymm 1 ((N : ℚ)⁻¹ • hBoxCompat b) (d.hyPolar.smul ((N : ℚ)⁻¹ * (N : ℚ)⁻¹)) v)
  have t1 : toR (1 : MatrixFamily g ℚ) = 1 := by simp [toR]
  have c1 := closed_preimage_scaled_reindex (a := fun T => point2 (tau2 T) (lowerUnit T + realMatrix ((N : ℚ)⁻¹ • hBoxCompat b))
    (hSignSq T + local_rules (shift2 1 ((N : ℚ)⁻¹ • hBoxCompat b) (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ) (lowerUnit T))))
    (fun T t => H.mem_hom_iff_intertwines t.2 _ (((H.base_ad_cube_mul_vec g r).1 T t).2.1.add (hyPolar _)))
    (fun x => ζ x * traceCharacter (segmentProfile x.1) (local_rules (realMatrix (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ)))) (fun x => (x.1, π x)) (fun T t => by
      obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
      rw [H.tau_point_to_model hτ v hs, H.lowerUnit_pointToModel hτ v hs, H.subspaceBlock_pointToModel hτ v hs]
      have u := hs.add (hyPolar v)
      refine ⟨1, one_ne_zero, funext fun x => ?_⟩
      rw [one_smul, co_eq_theta_mul_trace_character b1 (H.mem_hom_iff_intertwines hτ _ u), co_eq_theta_mul_trace_character b1 t, H.tau_point_to_model hτ v hs, H.lowerUnit_pointToModel hτ v hs, H.subspaceBlock_pointToModel hτ v hs,
        H.tau_point_to_model hτ _ u, H.lowerUnit_pointToModel hτ _ u, H.subspaceBlock_pointToModel hτ _ u, shift2, t1, Matrix.one_mul, local_rules, Matrix.map_add _ ofReal_add,
        tailWitt_add_right, tailWitt_add_right, ← local_rules, ← local_rules, tailWitt_segment_pairing, Matrix.add_mulVec, hMatVec]
      linear_combination (traceCharacter (segmentProfile x.1) s * traceCharacter (segmentProfile x.1) (local_rules (realMatrix (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ)))) * hπ x τ _) h
  convert dropUnit (σ := blockDilation (N : ℚ)⁻¹) (fun T t => (H.rescale_properties _ t).1) (preimage_action_closed H blockSumEmbedding e.gammaValid c1) using 1
  refine Set.ext fun T => and_congr_right fun t => ?_
  have a1 := (H.rescale_properties (N : ℚ)⁻¹ t).1
  simp only [Set.mem_ofPred_eq, a1, H.arithmetic_action_mem e.gammaValid a1, true_and]
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
  have z : ∀ v : IsPowerProductForm g r ℝ, local_rules (shift2 (intToRat γ₀.1) (hBoxCompat 0) 0 v) = 0 ∧ realMatrix (hBoxCompat (0 : IsPowerProductForm g r ℤ)) = 0 := fun v => by
    simp [shift2, scaledBoxBudget, realMatrix, hBoxCompat, local_rules]
  have a2 := CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms H.routing_lower_bound γ₀ hτ
  rw [H.rescale_action_pointToModel _ d hτ v hs, rescale_pointToModel, H.action_on_grid_components hτ _ (hs.smul _) e, (z _).1, (z v).2, add_zero, add_zero,
    H.tau_point_to_model a2 _ (hs.smul _), H.lowerUnit_pointToModel a2 _ (hs.smul _), H.subspaceBlock_pointToModel a2 _ (hs.smul _), shift2, shift2, t1, Matrix.one_mul]

theorem upperSet_eq_closure_image (H : FiniteCoords) (blockSumEmbedding : ThetaFamilyStructure g r M 𝒯) {σ : CoordinateFamily (g + r) → CoordinateFamily (g + r)} {D} (m : ∀ T ∈ D, σ T ∈ siegelBlockMatrices g r) :
    up (siegelBlockMatrices g r) (co M) σ D = orbitSet (degree_closure_realization g r M) (σ '' D) := by
  ext T; constructor
  · rintro ⟨t, p, hp, e⟩
    obtain ⟨γ, a, b⟩ := blockSumEmbedding.sep _ (m p hp) T t e
    exact ⟨γ, a, _, ⟨p, hp, rfl⟩, b⟩
  · rintro ⟨γ, a, _, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨H.arithmetic_action_mem ((blockSumEmbedding.mem γ).1 a).1 (m p hp), p, hp, ((blockSumEmbedding.mem γ).1 a).2 _ (m p hp)⟩
theorem exists_admissible_scale_image (H : FiniteCoords) (hPullCompat : MumfordTateAlgebraStatement) (pu : FaithfulEmbeddingsFromColumns) (t : ℚ) {𝔥 : Lie (g + r)} {T} (a : IsAdmissibleExtension 𝔥 T) :
    ∃ hPrime7, IsAdmissibleExtension hPrime7 (blockDilation t T) ∧ blockDilation t '' lieLocus 𝔥 T = lieLocus hPrime7 (blockDilation t T) := by
  obtain ⟨x, y, -, -, z⟩ := (pu g r r (t • 1)).1 T a.1
  obtain ⟨-, le, ad, -⟩ := (hPullCompat g r).2.2 T a.1
  obtain ⟨n, e, -⟩ := z 𝔥 (ad 𝔥 a).1
  rw [(H.rescale_properties t a.1).2.2.2.1, Set.image_congr fun T' (h : T' ∈ lieLocus 𝔥 T) => (H.rescale_properties t h.1).2.2.2.1]
  refine ⟨_, ⟨x, n.2.1, Submodule.span_mono (Set.image_mono ?_) ((hPullCompat g r).2.2 _ x).1.2.2⟩, e⟩
  rw [y]
  exact LieSubalgebra.lieSpan_mono fun A ⟨c, a', v, S, h, k⟩ => ⟨c, a', v, S, le 𝔥 a.2.2 h, k⟩
theorem exists_admissible_image_orbit (H : FiniteCoords) (hLieInput3 : LieDomainTransportByIsomorphism) (hAux52 : ConjugationTransportStatement) {γ : SubFamily (g + r)} (p : FixesLowVectors γ) {𝔥 : Lie (g + r)} {T} (a : IsAdmissibleExtension 𝔥 T) :
    ∃ hPrime7, IsAdmissibleExtension hPrime7 (act2 γ.1 T) ∧ act2 γ.1 '' lieLocus 𝔥 T = lieLocus hPrime7 (act2 γ.1 T) := by
  obtain ⟨hPrime7, j⟩ := (hLieInput3 _ _ (H.rat_mem_symplecticGroup γ)).1 𝔥
  obtain ⟨-, x, y, -⟩ := ((hAux52 g r _ ((H.rho_inv_mul_rho g r).2.2.1 γ p).1).2.2.2 𝔥 hPrime7 j).2.2 T a.1
  rw [show act2 γ.1 = rationalSymplecticAction (intToRat γ.1) from funext (arithmetic_action_of_mem _)]
  exact ⟨hPrime7, x a, y⟩

theorem pure_case_transfer_of_inputs (hAtZero3 : AuxiliaryResults15) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement) (hAux52 : ConjugationTransportStatement) (pu : FaithfulEmbeddingsFromColumns) (tr : ProjectedTransportBound)
    (b1 : hBOne) (go : unipotentGrowth) (hb : isBoundedMeasurable2) (normExponent : MixedShimura2.DefiningMatrixHeightBound) (mu' : ThetaModelExistence) (quadratic_limit_of_bounded_defect : MonomialCoordinateCompatibility) (al : ThetaModelSpecStatement) (hSpecial3 : ClosedZeroLocusOfGrowthBound) : FullFinitenessImpliesMixedStatement := by
  intro z g r Γ hΓ
  have H : FiniteCoords := ⟨hAtZero3.hLTwo, hAtZero3.hSecondAux2, m1, rho_inv_mul_rho, base_ad_cube_mul_vec, hPullData⟩
  obtain ⟨N, hNPos, hN⟩ := hΓ.2
  obtain ⟨M₀, p₀, h⟩ := (((go g).conj2 (mu' g)).conj2 (al g)).conj2 (z g)
  have hM := Nat.mul_pos p₀ hNPos
  have hDvd22 : N ∣ M₀ * N := Dvd.intro_left M₀ rfl
  obtain ⟨⟨⟨⟨c, 𝒯, G⟩, mu'⟩, al⟩, z⟩ := h _ hM (Dvd.intro N rfl)
  generalize M₀ * N = M at *
  have s0 : ∀ S ∈ (⊥ : Sub r), S.IsSymm := fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
  obtain ⟨D⟩ := mu' r ⊥ s0
  have blockSumEmbedding := hb g r M c 𝒯 G
  obtain ⟨⟨hMd, md'⟩, -⟩ := normExponent g r M c 𝒯 G
  obtain ⟨sp, hSp⟩ := al r ⊥ D
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hNPos.ne'
  have hScaleInvMul := block_dilation_cancel (g := g) (r := r) (inv_mul_cancel₀ n)
  have hScaleMulInv := block_dilation_cancel (g := g) (r := r) (mul_inv_cancel₀ n)
  have hContractionProperty := fun t T (h : T ∈ siegelBlockMatrices g r) => (H.rescale_properties t h).1
  have u0 : ∀ 𝔥 : Lie (g + r), modular_uniform_below_budget g ⊥ ≤ 𝔥 := fun 𝔥 => LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp)
  obtain ⟨e1, e2, hEq⟩ := invariants_of_closed_eq (X := siegelBlockMatrices g r) (𝓕 := D.coordForm) (𝓕' := F.coordForm (co M)) (funext fun W => propext (by
    have := ((quadratic_limit_of_bounded_defect g r M c 𝒯 G ⊥ D).2.1 ⊤).2.1 W
    rw [Subfield.coe_top] at this
    refine this.trans (and_iff_left_of_imp fun cl T t => ?_)
    rw [(((hPullCompat g r).2.2 T (closed_subset_ambient cl t)).2.2.2.2.2 ⊥ s0).2.2.2]
    rintro _ ⟨S, h, rfl⟩
    obtain rfl : S = 0 := by simpa [baseChangeSubmodule] using h
    simpa [idempotent_combination_mul] using t)) D.SpecialSet2
  have hScaleIntertwinesAction : ∀ δ ∈ degree_closure_realization g r M, ∃ γ ∈ Γ, ∀ T ∈ siegelBlockMatrices g r, blockDilation (N : ℚ)⁻¹ (act2 γ.1 T) = act2 δ.1 (blockDilation (N : ℚ)⁻¹ T) := by
    have k : ∀ δ : SubFamily (g + r), FixesLowVectors δ → CongruentMod (2 * M) (castBlock δ.1) 1 →
        ∃ γ ∈ Γ, ∀ T ∈ siegelBlockMatrices g r, blockDilation (N : ℚ)⁻¹ (act2 γ.1 T) = act2 δ.1 (blockDilation (N : ℚ)⁻¹ T) := fun δ p h => by
      obtain ⟨γ₀, b, κ, d⟩ := H.exists_scaled_trace_projection p
      obtain ⟨γ, e, k⟩ := H.lift N d
      exact ⟨γ, hN γ e.gammaValid (k (CongruenceAndGaloisLifting.matrix_congr_of_dvd (hDvd22.mul_left 2) (H.base_block_eq_of_lift d ▸ h))), fun T t => H.inv_dilation_arithmetic_action hNPos d e t⟩
    intro δ hδ
    rcases (blockSumEmbedding.hLiftCongr δ hδ).1 with h | ⟨rfl, h⟩
    · exact k δ ((blockSumEmbedding.mem δ).1 hδ).1 h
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
    obtain ⟨S, hSFinite, hCosetReps⟩ := exists_finite_congruence_representatives (g := g) (r := r) (N * N) (Nat.mul_pos hNPos hNPos) FixesLowVectors
    obtain ⟨S', rp'⟩ := blockSumEmbedding.fin
    have : ∀ δ : SubFamily (g + r), ∃ γ : SubFamily (g + r), FixesLowVectors δ → FixesLowVectors γ ∧
        ∀ T ∈ siegelBlockMatrices g r, blockDilation (N : ℚ)⁻¹ (act2 γ.1 T) = act2 δ.1 (blockDilation (N : ℚ)⁻¹ T) := fun δ => by
      by_cases p : FixesLowVectors δ
      · obtain ⟨γ₀, b, κ, d⟩ := H.exists_scaled_trace_projection p
        obtain ⟨γ, e, -⟩ := H.lift N d
        exact ⟨γ, fun _ => ⟨e.gammaValid, fun T t => H.inv_dilation_arithmetic_action hNPos d e t⟩⟩
      · exact ⟨1, fun q => absurd q p⟩
    choose u hu using this
    refine exists_finite_coset_reps_in_subgroup (hSFinite.image2 (fun a b => a * u b) S'.finite_toSet) fun γ m => ?_
    obtain ⟨γ', a, b, d, -⟩ := hCosetReps γ (hΓ.1 γ m)
    have hProductMem := FixesLowVectors.mul (FixesLowVectors.inv2 b) (hΓ.1 γ m)
    obtain ⟨δ, p, k⟩ := H.drop hNPos hProductMem d
    obtain ⟨δ', x, y, w⟩ := (rp' δ p).2
    refine ⟨_, Set.mem_image2_of_mem a x, ?_⟩
    rw [_root_.mul_inv_rev, mul_assoc]
    refine ⟨FixesLowVectors.mul (FixesLowVectors.inv2 (hu δ' y).1) hProductMem, fun T t => ?_⟩
    have t1 := H.arithmetic_action_mem (FixesLowVectors.inv2 (hu δ' y).1) (H.arithmetic_action_mem hProductMem t)
    have := (hu δ' y).2 _ t1
    rw [(H.arithmetic_action_inv_cancel (hu δ' y).1 (H.arithmetic_action_mem hProductMem t)).1, k T t] at this
    have q := ((blockSumEmbedding.mem _).1 w).2 _ (hContractionProperty (N : ℚ)⁻¹ T t)
    rwa [H.action_mul_apply3 p (FixesLowVectors.inv2 y) (hContractionProperty _ T t), this, (H.arithmetic_action_inv_cancel y (hContractionProperty _ _ t1)).2, ← H.action_mul_apply3 hProductMem (FixesLowVectors.inv2 (hu δ' y).1) t] at q
  obtain ⟨e, e0, hThetaWeight⟩ := wt H hAtZero3.hThetaExtension G.grading_rep (θ := fun T => co M (blockDilation (N : ℚ)⁻¹ T)) fun T t x => by
    rw [coord_none_eq_thetaNull b1 (hContractionProperty _ T t), (H.rescale_properties _ t).2.1]
  have s1 : ∀ S', D.SpecialSet2 S' ↔ ∃ Y ∈ {Y | ∃ 𝔥 T, IsAdmissibleExtension 𝔥 T ∧ Y = lieLocus 𝔥 T}, S' = up (siegelBlockMatrices g r) (co M) (blockDilation (N : ℚ)⁻¹) Y := by
    intro S'
    constructor
    · rintro ⟨𝔥, T, a, -, rfl⟩
      obtain ⟨hPrime7, x, y⟩ := exists_admissible_scale_image H hPullCompat pu N a
      refine ⟨_, ⟨hPrime7, _, x, rfl⟩, ?_⟩
      rw [upperSet_eq_closure_image H blockSumEmbedding fun T t => hContractionProperty _ T t.1, ← y, Set.image_image]
      simp only [hScaleInvMul, Set.image_id']
    · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
      obtain ⟨hPrime7, x, y⟩ := exists_admissible_scale_image H hPullCompat pu (N : ℚ)⁻¹ a
      exact ⟨hPrime7, _, x, u0 _, by rw [upperSet_eq_closure_image H blockSumEmbedding fun T t => hContractionProperty _ T t.1, y]⟩
  obtain ⟨τ, hτ⟩ := (hAtZero3.hCoefficientNorm g).2.2.2
  obtain ⟨𝔭, -, hp⟩ := (hPullCompat g r).2.1
  obtain ⟨p1, p2, hAtZero⟩ := hp _ (H.mem_hom_iff_intertwines hτ 0 isSymm_zero)
  refine fin hAtZero3.hNSucc hAtZero3.hApproxQuadForm hAtZero3.hBinaryInput hAtZero3.hFieldStep2 tr (a := fun γ : SubFamily (g + r) => act2 γ.1) (Γ := Γ) (σ := blockDilation (N : ℚ)⁻¹)
    (hAtZero3.hFieldInput _ _ _ _ _ md').1 (e2 (hAtZero3.hDyadicTheta _ _ _ _ _ _ _ _ _ D.model sp).1) (hEq fun V h => z r ⊥ D V h trivial) md'.ne
    (hContractionProperty _) ((s1 _).2 ⟨_, ⟨𝔭, _, p1, p2.symm⟩, rfl⟩) ?_
    (fun T t => ⟨CongruenceAndGaloisLifting.arithmeticAction_one_apply H.routing_lower_bound T, fun γ a => ⟨H.arithmetic_action_mem (hΓ.1 γ a) t, fun δ b => H.action_mul_apply3 (hΓ.1 γ a) (hΓ.1 δ b) t⟩⟩)
    (fun _ _ _ => Iff.rfl) (fun γ a W h => preimage_scaled_action_closed H b1 blockSumEmbedding hM hDvd22 (hΓ.1 γ a) h)
    (hFiniteCosetReps.imp fun S h => ⟨h.1, fun γ a => (h.2 γ a).imp fun _ b => ⟨b.1, b.2.1, b.2.2.2⟩⟩) (fun p a q b h => ?_) ?_ ?_
    {Y | ∃ 𝔥 T, IsAdmissibleExtension 𝔥 T ∧ Y = lieLocus 𝔥 T} ?_ (fun S => ⟨?_, ?_⟩) fun S' _ => s1 S'
  · have := hSp 𝔭 _ p1 (u0 _)
    rw [finrank_bot, add_zero, p2, hAtZero, e1] at this
    rw [upperSet_eq_closure_image H blockSumEmbedding (hContractionProperty _), ← this]
    congr 2
    exact Set.Subset.antisymm (by rintro _ ⟨T, t, rfl⟩; exact hContractionProperty _ T t) fun T t => ⟨_, hContractionProperty N T t, hScaleInvMul T⟩
  · obtain ⟨δ, x, y⟩ := blockSumEmbedding.sep _ (hContractionProperty _ p a) _ (hContractionProperty _ q b) h
    obtain ⟨γ, u, w⟩ := hScaleIntertwinesAction δ x
    exact ⟨γ, u, by rw [← hScaleMulInv q, y, ← w p a, hScaleMulInv]⟩
  · rintro _ ⟨k, s, f, hf, rfl⟩
    have hIntegral66 : HasModularTransformationLaw Γ k (∑ μ ∈ s, f μ) := fun γ a T t => by
      simp only [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ m => (hf μ m).inv γ a T t
    refine ⟨?_, fun γ a T t h => by rw [hIntegral66 γ a T t, h, mul_zero]⟩
    have w := pow_mem_jacobiSpan respectsWeights_univ (d := 0) (linearMap_mem_span_of_generators (Q := Set.univ) (LinearMap.funLeft ℂ ℂ (blockDilation N))
      (fun μ _ f h => (h.blockDilation H N).scheme_bound_of_auxiliary_inputs trivial)
      (Submodule.sum_mem _ fun μ m => (hasThetaTransport_of_fourierJacobi H G hΓ (hf μ m)).scheme_bound_of_auxiliary_inputs trivial)) e
    generalize ∑ μ ∈ s, f μ = F at hIntegral66 w
    have := dropUnit (σ := blockDilation (N : ℚ)⁻¹) (hContractionProperty _) (zero_set_closed_of_homogeneous b1 hSpecial3 G blockSumEmbedding w fun T t T' t' s hs => by
      obtain ⟨δ, x, rfl⟩ := blockSumEmbedding.sep T t T' t' ⟨s, fun z => md'.ne T' t' (by rw [hs, z, zero_smul]), hs⟩
      obtain ⟨γ, u, y⟩ := hScaleIntertwinesAction δ x
      have hScaledT := y _ (hContractionProperty N T t)
      rw [hScaleInvMul] at hScaledT
      have := hThetaWeight γ (hΓ.1 γ u) (fun T t => by rw [y T t]; exact ((blockSumEmbedding.mem δ).1 x).2 _ (hContractionProperty _ T t)) _ (hContractionProperty N T t) s
        (by rw [hScaledT, hScaleInvMul, hs])
      change F _ ^ e = _ * F _ ^ e
      rw [← hScaledT, hScaleMulInv, hIntegral66 γ u _ (hContractionProperty N T t), mul_pow, ← pow_mul, mul_comm k, pow_mul, ← this, ← pow_mul]
      congr 2; ring)
    convert this using 1
    refine Set.ext fun T => and_congr_right fun t => ?_
    simp [hContractionProperty _ T t, hScaleMulInv, e0.ne']
  · rintro _ ⟨k, P, hP, -, rfl⟩
    have w := pow_mem_jacobiSpan respectsWeights_traceNonneg (d := 0) (homogeneous_eval_mem_jacobiSpan respectsWeights_traceNonneg (d := 0) (x := fun T => co M (blockDilation (N : ℚ)⁻¹ T))
      (fun x => ((hasThetaTransport_coord H b1 G blockSumEmbedding x).blockDilation H _).scheme_bound_of_auxiliary_inputs (traceNonneg_scaled_profile _ _)) hP) (2 * e)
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
