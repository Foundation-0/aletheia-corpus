import ZilberPink.Siegel.HeightBound.Endomorphisms.TensorBounds
import ZilberPink.Siegel.HeightBound.Generation.Chain
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
open SiegelZilberPink.SiegelHeightBound.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem act_mul_of_mem_siegel (l2 : L2) (δ γ : Sp g) {τ : Pt g} (h : τ ∈ siegel g) : act (δ * γ).1 τ = act δ.1 (act γ.1 τ) := by
  obtain ⟨a1, a2, -, a4⟩ := l2 g
  rw [a1, a1, a1, ← ((a4 _ (a2 γ).1).2 τ h).2.2 _ (a2 δ).1]
  exact congrArg (rationalSiegelAction · τ) (symplecticCast_mul (R := ℚ) δ γ)

theorem act_one_siegel (l2 : L2) (τ : Pt g) : act (1 : Sp g).1 τ = τ := by
  obtain ⟨a1, -, a3, -⟩ := l2 g
  rw [a1]
  exact (congrArg (rationalSiegelAction · τ) (symplecticCast_one (R := ℚ))).trans (a3 τ).1

theorem AdR_inv_mem_iff_of_Cj {γ : Sp g} {𝔩 𝔩' : Lie g} (h : IsConjugateLieAlgebra (toQ γ.1) 𝔩 𝔩') (A : Mat g ℚ) : AdR ℚ γ⁻¹ A ∈ 𝔩 ↔ A ∈ 𝔩' := by
  have := h (AdR ℚ γ⁻¹ A)
  rw [show toQ γ.1 = spR ℚ γ from rfl, symplecticCast_inv] at this
  rw [this]
  exact iff_of_eq (congrArg (· ∈ 𝔩') (adjointAction_adjointAction_inv γ A))

theorem exists_conjugate_admissible_act (l2 : L2) (l12 : LieTransportOfStructure) (α : Sp g) {τ : Pt g} {𝔥 : Lie g} (h : Adm' 𝔥 τ) :
    ∃ 𝔥', IsConjugateLieAlgebra (toQ α.1) 𝔥 𝔥' ∧ Adm' 𝔥' (act α.1 τ) ∧ ∀ N, Den (𝔥 : Set (Mat g ℚ)) N → Den (𝔥' : Set (Mat g ℚ)) N := by
  obtain ⟨b1, b2, b3⟩ := l12 g _ ((l2 g).2.1 α).1
  obtain ⟨𝔥', hc⟩ := b1 𝔥
  obtain ⟨-, b4, b5⟩ := b3 _ _ hc
  rw [(l2 g).1]
  refine ⟨𝔥', hc, ⟨(b5 τ h.1.1).2.2.1 h.1, fun A hA B hB => ?_⟩, b4 α rfl⟩
  rw [← AdR_inv_mem_iff_of_Cj (b2 τ h.1.1).1, adjointAction_map_sub, adjointAction_map_mul, adjointAction_map_mul]
  exact h.2 _ ((AdR_inv_mem_iff_of_Cj hc A).2 hA) _ ((AdR_inv_mem_iff_of_Cj hc B).2 hB)

theorem small_act₂ (l2 : L2) (l12 : LieTransportOfStructure) (α : Sp g) {τ : Pt g} {Y : ℝ} (h : Small τ Y) : Small (act α.1 τ) Y := by
  obtain ⟨𝔫, N, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨b1, b2, b3⟩ := l12 g _ ((l2 g).2.1 α).1
  obtain ⟨𝔫', hc⟩ := b1 𝔫
  obtain ⟨-, b4, b5⟩ := b3 _ _ hc
  rw [(l2 g).1]
  refine ⟨𝔫', N, fun h => h1 (eq_bot_iff.2 fun A hA => ?_), (b5 τ h2.1.1).2.1 h2,
    fun A hA => (AdR_inv_mem_iff_of_Cj (b2 τ h2.1.1).1 A).1 (h3 ((AdR_inv_mem_iff_of_Cj hc A).2 hA)), b4 α rfl N h4, h5⟩
  have h6 := (AdR_inv_mem_iff_of_Cj hc (AdR ℚ α A)).1 (by rwa [adjointAction_inv_adjointAction])
  rw [h, LieSubalgebra.mem_bot] at h6
  rw [LieSubalgebra.mem_bot, ← adjointAction_inv_adjointAction α A, h6]
  simp [AdR]

theorem tensorToReal_mul_mul_mem_realSpanTensor (P Q : MatrixTensorSquare₂ g ℤ) {Λ Λ' : Set (MatrixTensorSquare₂ g ℤ)} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ') :
    ∀ y ∈ realSpanTensor Λ, tR P * y * tR Q ∈ realSpanTensor Λ' := fun y hy => by
  refine Submodule.span_le (p := (realSpanTensor Λ').comap ((LinearMap.mulRight ℝ (tR Q)).comp (LinearMap.mulLeft ℝ (tR P))))
    |>.2 ?_ hy
  rintro _ ⟨z, hz, rfl⟩
  exact Submodule.subset_span ⟨_, h z hz, by rw [tR_mul, tR_mul]; rfl⟩

theorem conjugateHom_eq_mul_mul_inv {G : Type} [Group G] (α : Sp g) (ρ : G →* Sp g) (γ : G) : conjugateHom₂ α ρ γ = α * ρ γ * α⁻¹ := rfl

theorem act_conj_act (l2 : L2) (α δ : Sp g) {τ : Pt g} (h : τ ∈ siegel g) :
    act (α * δ * α⁻¹).1 (act α.1 τ) = act α.1 (act δ.1 τ) := by
  rw [← act_mul_of_mem_siegel l2 _ _ h, ← act_mul_of_mem_siegel l2 _ _ h, inv_mul_cancel_right]

theorem family_conjugateHom_image (l2 : L2) {G : Type} [Group G] {ρ : Bool → G →* Sp g} {𝒯 : Set (Bool → Pt g)} (h : Fam ρ 𝒯)
    (α : Bool → Sp g) : Fam (fun j => conjugateHom₂ (α j) (ρ j)) (mv α '' 𝒯) where
  mem := by
    rintro _ ⟨τ, hτ, rfl⟩ j
    exact (act_mem_siegel_and_complexStructure_act l2 _ (h.mem τ hτ j)).1
  stab := by
    rintro γ _ ⟨τ, hτ, rfl⟩
    exact ⟨_, h.stab γ τ hτ, funext fun j => (act_conj_act l2 _ _ (h.mem τ hτ j)).symm⟩
  conn := h.conn.image _ (continuousOn_pi.2 fun j => by
    simp only [mv, (l2 g).1]
    exact ContinuousOn.comp (f := fun τ : Bool → Pt g => τ j) ((l2 g).2.2.2 _ ((l2 g).2.1 (α j)).1).1
      (continuous_apply j).continuousOn fun τ hτ => h.mem τ hτ j)
  four := fun j γ => by
    have e : (α j * ρ j γ * (α j)⁻¹).1 - 1 = (α j).1 * ((ρ j γ).1 - 1) * ((α j)⁻¹).1 := by
      rw [mul_sub, sub_mul, mul_one, symplectic_val_mul_inv]
      rfl
    have : DvdEntries 4 ((α j * ρ j γ * (α j)⁻¹).1 - 1) := e ▸ dvdEntries_mul_right (dvdEntries_mul_left _ (h.four j γ)) _
    exact this
  key := by
    rintro i j Λ hΛ _ ⟨τ, hτ, rfl⟩ _ ⟨τ', hτ', rfl⟩ y hy
    have h1 := h.key i j {z | AdjointTensor (α j) * z * AdjointTensor (α i)⁻¹ ∈ Λ} (fun γ z hz => by
      have := hΛ γ _ hz
      simp only [conjugateHom_eq_mul_mul_inv, _root_.mul_inv_rev, inv_inv, adjointTensor_mul, mul_assoc] at this
      rw [← mul_assoc (AdjointTensor (α j)⁻¹), adjointTensor_inv_mul, one_mul, ← mul_assoc (AdjointTensor (α i)⁻¹), adjointTensor_inv_mul, one_mul] at this
      simpa only [Set.mem_setOf_eq, mul_assoc] using this) τ hτ τ' hτ' _
      (tensorToReal_mul_mul_mem_realSpanTensor (AdjointTensor (α j)⁻¹) (AdjointTensor (α i)) (fun z hz => by
        simp only [Set.mem_setOf_eq, mul_assoc]
        rwa [adjointTensor_mul_inv, mul_one, ← mul_assoc, adjointTensor_mul_inv, one_mul]) y hy)
    have h2 := tensorToReal_mul_mul_mem_realSpanTensor (AdjointTensor (α j)) (AdjointTensor (α i)⁻¹) (Λ' := Λ) (fun z hz => hz) _ h1
    rw [← Dd_AdR_conj] at h2
    simp only [mul_assoc] at h2
    rw [tensorToReal_adjointTensor_mul_inv, mul_one, ← mul_assoc, tensorToReal_adjointTensor_mul_inv, one_mul] at h2
    simpa only [mv, (act_mem_siegel_and_complexStructure_act l2 _ (h.mem τ hτ _)).2, (act_mem_siegel_and_complexStructure_act l2 _ (h.mem τ' hτ' _)).2, adjointAction_map_sub] using h2
  split := fun j => by
    obtain ⟨Z, h1, h2⟩ := h.split j
    refine ⟨AdR ℝ (α j) Z, fun γ => by rw [conjugateHom_eq_mul_mul_inv, adjointAction_mul, adjointAction_mul, adjointAction_inv_adjointAction, h1], ?_⟩
    rintro U hU _ ⟨τ, hτ, rfl⟩ a ha
    have h3 : AdR ℝ (α j) _ ∈ U := h2 (U.comap ((LinearMap.mulRight ℝ (spR ℝ (α j)⁻¹)).comp
      (LinearMap.mulLeft ℝ (spR ℝ (α j))))) (fun γ x hx => by
        have := hU γ (AdR ℝ (α j) x) hx
        rw [conjugateHom_eq_mul_mul_inv, adjointAction_mul, adjointAction_mul, adjointAction_inv_adjointAction] at this
        exact this) τ hτ (AdR ℝ (α j)⁻¹ a) (by
        show AdR ℝ (α j) _ ∈ U
        rwa [adjointAction_adjointAction_inv])
    simpa only [mv, (act_mem_siegel_and_complexStructure_act l2 _ (h.mem τ hτ _)).2, adjointAction_map_sub, adjointAction_map_mul, adjointAction_adjointAction_inv] using h3

theorem functionElement_map_apply (f : SymmetricCoordinateSpace g → SymmetricCoordinateSpace g) (a : El g) (t : ℂ) : (a.map f).β t = f (a.β t) := rfl
theorem pairAction_apply (α : Bool → Sp g) (τ : Bool → Pt g) (j : Bool) : mv α τ j = act (α j).1 (τ j) := rfl

theorem functionElement_adj_map_map {a : El g} {f₁ f₂ f₃ f₄ : SymmetricCoordinateSpace g → SymmetricCoordinateSpace g} (h : ((a.map f₁).map f₂).ok)
    (he : ∀ t ∈ ball a.c a.R, f₂ (f₁ (a.β t)) = f₄ (f₃ (a.β t))) : Adj ((a.map f₁).map f₂) ((a.map f₃).map f₄) :=
  adj_of_eqOn_ball h rfl rfl he

theorem changeOfFrameOfParts_holds : ChangeOfFrameOfParts := by
  intro j2 j3 l2 l12 stp eq1 _ _ g
  refine ⟨fun c₀ G _ ρ 𝒯 A a τ₀ Y α h => ?_, fun α τ hτ => ⟨fun Y h => ?_, fun 𝔥 h =>
    (exists_conjugate_admissible_act l2 l12 α h).imp fun _ h => ⟨h.1, h.2.1⟩⟩⟩
  swap
  · have := small_act₂ l2 l12 α⁻¹ h
    rwa [← act_mul_of_mem_siegel l2 _ _ hτ, inv_mul_cancel, act_one_siegel l2] at this
  obtain ⟨C, -, hE⟩ := eq1 g
  obtain ⟨b1, b2, b3, b4, b5⟩ := h.base
  have h2 := h.two
  have han : ∀ δ : Sp g, AnalyticOnNhd ℂ (actV δ) (HS g) := fun δ => ((j3 g).2.2 δ).1
  have hmp : ∀ δ : Sp g, Set.MapsTo (actV δ) (HS g) (HS g) := fun δ v hv => ((j2 g).2.2.2 δ v hv).2.1
  have hsy : ∀ τ ∈ 𝒯, ∀ t, τ false = sym (a.β t) → mv α τ false = sym ((a.map (actV (α false))).β t) :=
    fun τ hτ v hv => by rw [functionElement_map_apply, actV, ← hv, (j2 g).1 _ (act_mem_siegel_and_complexStructure_act l2 _ (h.fam.mem τ hτ _)).1, pairAction_apply]
  refine ⟨by linarith, family_conjugateHom_image l2 h.fam α, h.gen, ⟨chainElement_ok_map b1 (han _) (hmp _), b2,
    (Real.exp_le_exp.2 (by linarith)).trans b3, ⟨_, b4, rfl⟩, hsy _ b4 _ b5⟩, ?_, fun γ hγ j => ?_,
    fun m Q hQ hm hR => ?_⟩
  · obtain ⟨k, hk, hs⟩ := h.ch
    refine ⟨k + 1, by push_cast; linarith, fun γ hγ => ?_⟩
    refine (stp _ _ Adj (Adj (g := g)) k 1 _ _ _).2.1 (steps_adj_map (hs γ hγ) (han _) (hmp _))
      ((stp _ _ Adj (Adj (g := g)) 0 0 _ _ a).2.2.2.1.1
        (functionElement_adj_map_map (chainElement_ok_map (chainElement_ok_map b1 (han _) (hmp _)) (han _) (hmp _)) fun t ht => ?_))
    rw [← ((j2 g).2.2.2 _ _ (b1.2.2 ht)).2.2.2, ← ((j2 g).2.2.2 _ _ (b1.2.2 ht)).2.2.2, conjugateHom_eq_mul_mul_inv,
      inv_mul_cancel_right]
  · have m1 := h.fam.mem _ b4 j
    have m2 := (act_mem_siegel_and_complexStructure_act l2 (ρ j γ) m1).1
    have e1 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
    have e2 : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
    have h3 := (((hE _ m1).2.2.2 _ m2).2 _ e1 (h.eq γ hγ j)).2.1 _ e2
    have h4 := (((hE _ m1).2.2.2 _ m2).2 _ (e1.trans e2) h3).2.2.2.1 (α j)
    rwa [pairAction_apply, conjugateHom_eq_mul_mul_inv, act_conj_act l2 _ _ m1]
  · obtain ⟨τ, hτ, h3, 𝔥, N, h4, h5, h6⟩ := h.est m Q hQ hm hR
    obtain ⟨𝔥', -, h7, h8⟩ := exists_conjugate_admissible_act l2 l12 (α false) h4
    have := Real.log_natCast_nonneg Q
    exact ⟨_, ⟨τ, hτ, rfl⟩, hsy τ hτ _ h3, 𝔥', N, by rwa [pairAction_apply], h8 N h5,
      h6.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩

end SiegelZilberPink.SiegelHeightBound
