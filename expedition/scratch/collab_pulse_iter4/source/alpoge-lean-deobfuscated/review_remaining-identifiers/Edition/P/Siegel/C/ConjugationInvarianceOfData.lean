/- Reading edition
Shows that the symplectic action on Siegel space is compatible with multiplication,
identity and conjugation, along with Lie algebras, smallness and graded families. Combines
these to prove that tagged data is invariant under conjugation.
-/

import P.Siegel.K.KroneckerAdjointActionAndEntryBounds
import P.Siegel.A.AnalyticDiscChainsUnderMaps
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
open Siegel2.uniformHeightOrSubspace.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem action_mul3 (routing_lower_bound : GramDeterminantBounds) (δ γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : act2 (δ * γ).1 τ = act2 δ.1 (act2 γ.1 τ) := by
  obtain ⟨a1, a2, -, hActionCompat⟩ := routing_lower_bound g
  rw [a1, a1, a1, ← ((hActionCompat _ (a2 γ).1).2 τ h).2.2 _ (a2 δ).1]
  exact congrArg (rationalSymplecticAction · τ) (castMatrix_mul7 (R := ℚ) δ γ)

theorem action_one4 (routing_lower_bound : GramDeterminantBounds) (τ : CoordinateFamily g) : act2 (1 : SubFamily g).1 τ = τ := by
  obtain ⟨a1, -, a3, -⟩ := routing_lower_bound g
  rw [a1]
  exact (congrArg (rationalSymplecticAction · τ) (castMatrix_one2 (R := ℚ))).trans (a3 τ).1

theorem conj_mem_iff {γ : SubFamily g} {𝔩 liePrime : Lie g} (h : HasBoundedDuplicationModel (intToRat γ.1) 𝔩 liePrime) (A : MatrixFamily g ℚ) : conjAction3 ℚ γ⁻¹ A ∈ 𝔩 ↔ A ∈ liePrime := by
  have := h (conjAction3 ℚ γ⁻¹ A)
  rw [show intToRat γ.1 = repMatrix ℚ γ from rfl, castMatrix_inv_eq] at this
  rw [this]
  exact iff_of_eq (congrArg (· ∈ liePrime) (conjAct_conjAct_inv γ A))

theorem exists_conj_lie_algebra (routing_lower_bound : GramDeterminantBounds) (map_arithmeticAction2 : LieDomainTransportByIsomorphism) (α : SubFamily g) {τ : CoordinateFamily g} {𝔥 : Lie g} (h : IsSubalgebraAdmissible 𝔥 τ) :
    ∃ hPrime7, HasBoundedDuplicationModel (intToRat α.1) 𝔥 hPrime7 ∧ IsSubalgebraAdmissible hPrime7 (act2 α.1 τ) ∧ ∀ N, PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N → PrimePowerOrbitLocalSpec (hPrime7 : Set (MatrixFamily g ℚ)) N := by
  obtain ⟨b1, b2, first_index_card_le_two_pow_T⟩ := map_arithmeticAction2 g _ ((routing_lower_bound g).2.1 α).1
  obtain ⟨hPrime7, hc⟩ := b1 𝔥
  obtain ⟨-, hBoundR3, hBoundE3⟩ := first_index_card_le_two_pow_T _ _ hc
  rw [(routing_lower_bound g).1]
  refine ⟨hPrime7, hc, ⟨(hBoundE3 τ h.1.1).2.2.1 h.1, fun A hA B hB => ?_⟩, hBoundR3 α rfl⟩
  rw [← conj_mem_iff (b2 τ h.1.1).1, conjAct_sub, conjAct_mul_apply, conjAct_mul_apply]
  exact h.2 _ ((conj_mem_iff hc A).2 hA) _ ((conj_mem_iff hc B).2 hB)

theorem small_action_invariant (routing_lower_bound : GramDeterminantBounds) (map_arithmeticAction2 : LieDomainTransportByIsomorphism) (α : SubFamily g) {τ : CoordinateFamily g} {Y : ℝ} (h : Small2 τ Y) : Small2 (act2 α.1 τ) Y := by
  obtain ⟨𝔫, N, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨b1, b2, first_index_card_le_two_pow_T⟩ := map_arithmeticAction2 g _ ((routing_lower_bound g).2.1 α).1
  obtain ⟨constantValue, hc⟩ := b1 𝔫
  obtain ⟨-, hBoundR3, hBoundE3⟩ := first_index_card_le_two_pow_T _ _ hc
  rw [(routing_lower_bound g).1]
  refine ⟨constantValue, N, fun h => h1 (eq_bot_iff.2 fun A hA => ?_), (hBoundE3 τ h2.1.1).2.1 h2,
    fun A hA => (conj_mem_iff (b2 τ h2.1.1).1 A).1 (h3 ((conj_mem_iff hc A).2 hA)), hBoundR3 α rfl N h4, h5⟩
  have h6 := (conj_mem_iff hc (conjAction3 ℚ α A)).1 (by rwa [conjAct_inv_conjAct])
  rw [h, LieSubalgebra.mem_bot] at h6
  rw [LieSubalgebra.mem_bot, ← conjAct_inv_conjAct α A, h6]
  simp [conjAction3]

theorem tensor_conj_maps (P Q : TensorMatrix g ℤ) {Λ Λ' : Set (TensorMatrix g ℤ)} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ') :
    ∀ y ∈ realSpan3 Λ, toReal2 P * y * toReal2 Q ∈ realSpan3 Λ' := fun y hy => by
  refine Submodule.span_le (p := (realSpan3 Λ').comap ((LinearMap.mulRight ℝ (toReal2 Q)).comp (LinearMap.mulLeft ℝ (toReal2 P))))
    |>.2 ?_ hy
  rintro _ ⟨z, hz, rfl⟩
  exact Submodule.subset_span ⟨_, h z hz, by rw [castReal_mul, castReal_mul]; rfl⟩

theorem conjHom_apply2 {G : Type} [Group G] (α : SubFamily g) (ρ : G →* SubFamily g) (γ : G) : conjHom α ρ γ = α * ρ γ * α⁻¹ := rfl

theorem action_conj (routing_lower_bound : GramDeterminantBounds) (α δ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) :
    act2 (α * δ * α⁻¹).1 (act2 α.1 τ) = act2 α.1 (act2 δ.1 τ) := by
  rw [← action_mul3 routing_lower_bound _ _ h, ← action_mul3 routing_lower_bound _ _ h, inv_mul_cancel_right]

theorem graded_family_conj (routing_lower_bound : GramDeterminantBounds) {G : Type} [Group G] {ρ : Bool → G →* SubFamily g} {𝒯 : Set (Bool → CoordinateFamily g)} (h : StructuralData ρ 𝒯)
    (α : Bool → SubFamily g) : StructuralData (fun j => conjHom (α j) (ρ j)) (modularAction α '' 𝒯) where
  mem := by
    rintro _ ⟨τ, hτ, rfl⟩ j
    exact (siegel_action_mem_and_equivariant routing_lower_bound _ (h.mem τ hτ j)).1
  diagonal_equalizer_stable := by
    rintro γ _ ⟨τ, hτ, rfl⟩
    exact ⟨_, h.diagonal_equalizer_stable γ τ hτ, funext fun j => (action_conj routing_lower_bound _ _ (h.mem τ hτ j)).symm⟩
  conn := h.conn.image _ (continuousOn_pi.2 fun j => by
    simp only [modularAction, (routing_lower_bound g).1]
    exact ContinuousOn.comp (f := fun τ : Bool → CoordinateFamily g => τ j) ((routing_lower_bound g).2.2.2 _ ((routing_lower_bound g).2.1 (α j)).1).1
      (continuous_apply j).continuousOn fun τ hτ => h.mem τ hτ j)
  four := fun j γ => by
    have e : (α j * ρ j γ * (α j)⁻¹).1 - 1 = (α j).1 * ((ρ j γ).1 - 1) * ((α j)⁻¹).1 := by
      rw [mul_sub, sub_mul, mul_one, coe_mul_coe_inv2]
      rfl
    have : placeDividesInt 4 ((α j * ρ j γ * (α j)⁻¹).1 - 1) := e ▸ dvdEntries_mul_right (dvdEntries_mul_left _ (h.four j γ)) _
    exact this
  key := by
    rintro i j Λ hΛ _ ⟨τ, hτ, rfl⟩ _ ⟨τ', hτ', rfl⟩ y hy
    have h1 := h.key i j {z | adjointKron (α j) * z * adjointKron (α i)⁻¹ ∈ Λ} (fun γ z hz => by
      have := hΛ γ _ hz
      simp only [conjHom_apply2, _root_.mul_inv_rev, inv_inv, kroneckerConj_mul, mul_assoc] at this
      rw [← mul_assoc (adjointKron (α j)⁻¹), kroneckerConj_inv_mul, one_mul, ← mul_assoc (adjointKron (α i)⁻¹), kroneckerConj_inv_mul, one_mul] at this
      simpa only [Set.mem_setOf_eq, mul_assoc] using this) τ hτ τ' hτ' _
      (tensor_conj_maps (adjointKron (α j)⁻¹) (adjointKron (α i)) (fun z hz => by
        simp only [Set.mem_setOf_eq, mul_assoc]
        rwa [kroneckerConj_mul_inv, mul_one, ← mul_assoc, kroneckerConj_mul_inv, one_mul]) y hy)
    have h2 := tensor_conj_maps (adjointKron (α j)) (adjointKron (α i)⁻¹) (Λ' := Λ) (fun z hz => hz) _ h1
    rw [← pairAd_conj_equivariant] at h2
    simp only [mul_assoc] at h2
    rw [castReal_kroneckerConj_mul_inv, mul_one, ← mul_assoc, castReal_kroneckerConj_mul_inv, one_mul] at h2
    simpa only [modularAction, (siegel_action_mem_and_equivariant routing_lower_bound _ (h.mem τ hτ _)).2, (siegel_action_mem_and_equivariant routing_lower_bound _ (h.mem τ' hτ' _)).2, conjAct_sub] using h2
  split := fun j => by
    obtain ⟨Z, h1, h2⟩ := h.split j
    refine ⟨conjAction3 ℝ (α j) Z, fun γ => by rw [conjHom_apply2, conjAct_mul, conjAct_mul, conjAct_inv_conjAct, h1], ?_⟩
    rintro U hU _ ⟨τ, hτ, rfl⟩ a ha
    have h3 : conjAction3 ℝ (α j) _ ∈ U := h2 (U.comap ((LinearMap.mulRight ℝ (repMatrix ℝ (α j)⁻¹)).comp
      (LinearMap.mulLeft ℝ (repMatrix ℝ (α j))))) (fun γ x hx => by
        have := hU γ (conjAction3 ℝ (α j) x) hx
        rw [conjHom_apply2, conjAct_mul, conjAct_mul, conjAct_inv_conjAct] at this
        exact this) τ hτ (conjAction3 ℝ (α j)⁻¹ a) (by
        show conjAction3 ℝ (α j) _ ∈ U
        rwa [conjAct_conjAct_inv])
    simpa only [modularAction, (siegel_action_mem_and_equivariant routing_lower_bound _ (h.mem τ hτ _)).2, conjAct_sub, conjAct_mul_apply, conjAct_conjAct_inv] using h3

theorem map_beta (f : Point3 g → Point3 g) (a : SubmoduleReindexing g) (t : ℂ) : (a.map f).β t = f (a.β t) := rfl
theorem modularAction_apply (α : Bool → SubFamily g) (τ : Bool → CoordinateFamily g) (j : Bool) : modularAction α τ j = act2 (α j).1 (τ j) := rfl

theorem composed_maps_related {a : SubmoduleReindexing g} {f₁ f₂ f₃ f₄ : Point3 g → Point3 g} (h : ((a.map f₁).map f₂).IsAnalyticDisc)
    (he : ∀ t ∈ ball a.c a.R, f₂ (f₁ (a.β t)) = f₄ (f₃ (a.β t))) : IntegralAdjoints ((a.map f₁).map f₂) ((a.map f₃).map f₄) :=
  related_of_eqOn_same_center h rfl rfl he

theorem conjugation_invariance : TranslationCompatibilityFromInputs := by
  intro hBaseInput hAuxInput routing_lower_bound map_arithmeticAction2 hActionInput hLieInput _ _ g
  refine ⟨fun c₀ G _ ρ 𝒯 A a τ₀ Y α h => ?_, fun α τ hτ => ⟨fun Y h => ?_, fun 𝔥 h =>
    (exists_conj_lie_algebra routing_lower_bound map_arithmeticAction2 α h).imp fun _ h => ⟨h.1, h.2.1⟩⟩⟩
  swap
  · have := small_action_invariant routing_lower_bound map_arithmeticAction2 α⁻¹ h
    rwa [← action_mul3 routing_lower_bound _ _ hτ, inv_mul_cancel, action_one4 routing_lower_bound] at this
  obtain ⟨C, -, hE⟩ := hLieInput g
  obtain ⟨b1, b2, first_index_card_le_two_pow_T, hBoundR3, hBoundE3⟩ := h.base
  have h2 := h.two
  have han : ∀ δ : SubFamily g, AnalyticOnNhd ℂ (act5 δ) (heightSubmodule g) := fun δ => ((hAuxInput g).2.2 δ).1
  have hmp : ∀ δ : SubFamily g, Set.MapsTo (act5 δ) (heightSubmodule g) (heightSubmodule g) := fun δ v hWitness => ((hBaseInput g).2.2.2 δ v hWitness).2.1
  have hsy : ∀ τ ∈ 𝒯, ∀ t, τ false = sym (a.β t) → modularAction α τ false = sym ((a.map (act5 (α false))).β t) :=
    fun τ hτ v hWitness => by rw [map_beta, act5, ← hWitness, (hBaseInput g).1 _ (siegel_action_mem_and_equivariant routing_lower_bound _ (h.weightedColumnBlocks.mem τ hτ _)).1, modularAction_apply]
  refine ⟨by linarith, graded_family_conj routing_lower_bound h.weightedColumnBlocks α, h.gen, ⟨valid_map_of_analytic b1 (han _) (hmp _), b2,
    (Real.exp_le_exp.2 (by linarith)).trans first_index_card_le_two_pow_T, ⟨_, hBoundR3, rfl⟩, hsy _ hBoundR3 _ hBoundE3⟩, ?_, fun γ hγ j => ?_,
    fun m Q hQ hm hR => ?_⟩
  · obtain ⟨k, hk, hs⟩ := h.ch
    refine ⟨k + 1, by push_cast; linarith, fun γ hγ => ?_⟩
    refine (hActionInput _ _ IntegralAdjoints (IntegralAdjoints (g := g)) k 1 _ _ _).2.1 (chain_map_of_analytic (hs γ hγ) (han _) (hmp _))
      ((hActionInput _ _ IntegralAdjoints (IntegralAdjoints (g := g)) 0 0 _ _ a).2.2.2.1.1
        (composed_maps_related (valid_map_of_analytic (valid_map_of_analytic b1 (han _) (hmp _)) (han _) (hmp _)) fun t ht => ?_))
    rw [← ((hBaseInput g).2.2.2 _ _ (b1.2.2 ht)).2.2.2, ← ((hBaseInput g).2.2.2 _ _ (b1.2.2 ht)).2.2.2, conjHom_apply2,
      inv_mul_cancel_right]
  · have m1 := h.weightedColumnBlocks.mem _ hBoundR3 j
    have hRhoProperty := (siegel_action_mem_and_equivariant routing_lower_bound (ρ j γ) m1).1
    have e1 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
    have e2 : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
    have h3 := (((hE _ m1).2.2.2 _ hRhoProperty).2 _ e1 (h.eq γ hγ j)).2.1 _ e2
    have h4 := (((hE _ m1).2.2.2 _ hRhoProperty).2 _ (e1.trans e2) h3).2.2.2.1 (α j)
    rwa [modularAction_apply, conjHom_apply2, action_conj routing_lower_bound _ _ m1]
  · obtain ⟨τ, hτ, h3, 𝔥, N, h4, h5, h6⟩ := h.exists_scheme_bound_of_orthogonality m Q hQ hm hR
    obtain ⟨hPrime7, -, h7, hAlphaSpec⟩ := exists_conj_lie_algebra routing_lower_bound map_arithmeticAction2 (α false) h4
    have := Real.log_natCast_nonneg Q
    exact ⟨_, ⟨τ, hτ, rfl⟩, hsy τ hτ _ h3, hPrime7, N, by rwa [modularAction_apply], hAlphaSpec N h5,
      h6.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩

end Siegel2.uniformHeightOrSubspace
