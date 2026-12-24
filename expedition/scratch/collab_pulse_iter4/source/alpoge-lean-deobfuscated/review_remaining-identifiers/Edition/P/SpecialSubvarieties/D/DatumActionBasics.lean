/- Reading edition
Records basic consequences of an automorphy datum, namely that the action is
multiplicative, preserves the domain and is inverted by inverse elements, plus a
separation criterion for closed sets.
-/

import P.SpecialSubvarieties.T.ThetaReductionSubstatements

set_option autoImplicit false
namespace Siegel4.uniformThetaSelfBound
open Matrix Siegel4.Uniformity2 Set
open Siegel2 hiding Closed2 Subvariety2 chains2 dim sectionMassDefect Optimal2 OptFinite2 AtypFinite2 forms2 IsSpecialSet IsForm2 IsHolomorphicAtIdentity
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → CoordinateFamily g → CoordinateFamily g} {j : G → CoordinateFamily g → ℂ} {w : ℕ}

theorem scaleFilter (l1 : coefficientNorm2) (d : ActionCompatibilityData 𝔥 a j w) {τ : CoordinateFamily g} (h : τ ∈ domain2 𝔥) : IsAdmissibleExtension 𝔥 τ :=
  ⟨h.1, d.sp, h.2.elim fun Y u => (((l1 g).1 τ h.1).2.2.2.2 Y).1 u.2 ▸ u.1⟩

theorem closed_iff_separating {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} :
    Closed2 X 𝓕 W ↔ W ⊆ X ∧ ∀ τ ∈ X, τ ∉ W → ∃ f ∈ 𝓕, f τ ≠ 0 ∧ ∀ σ ∈ W, f σ = 0 :=
  ⟨fun ⟨T, t, e⟩ => ⟨fun _ u => (e.subset u).1, fun τ h n => by_contra fun c => n (e.superset ⟨h, fun f hf =>
    by_contra fun u => c ⟨f, t hf, u, fun σ v => (e.subset v).2 f hf⟩⟩)⟩,
  fun ⟨h1, h2⟩ => ⟨{f ∈ 𝓕 | ∀ σ ∈ W, f σ = 0}, fun _ u => u.1, Set.ext fun τ => ⟨fun u => ⟨h1 u, fun f v => v.2 τ u⟩,
    fun u => by_contra fun n => (h2 τ u.1 n).elim fun f v => v.2.1 (u.2 f ⟨v.1, v.2.2⟩)⟩⟩⟩

theorem act_mul4 (d : ActionCompatibilityData 𝔥 a j w) (δ γ : G) {τ : CoordinateFamily g} (h : τ ∈ domain2 𝔥) : a (δ * γ) τ = a δ (a γ τ) :=
  (((d.mul τ h).2 γ).2 δ).1
theorem a_mem_Icc (d : ActionCompatibilityData 𝔥 a j w) (γ : G) {τ : CoordinateFamily g} (h : τ ∈ domain2 𝔥) : a γ τ ∈ domain2 𝔥 := ((d.mul τ h).2 γ).1
theorem act_inv_act2 (d : ActionCompatibilityData 𝔥 a j w) (γ : G) {τ : CoordinateFamily g} (h : τ ∈ domain2 𝔥) : a γ⁻¹ (a γ τ) = τ := by
  rw [← act_mul4 d _ _ h, inv_mul_cancel, (d.mul τ h).1]
theorem act_act_inv2 (d : ActionCompatibilityData 𝔥 a j w) (γ : G) {τ : CoordinateFamily g} (h : τ ∈ domain2 𝔥) : a γ (a γ⁻¹ τ) = τ := by
  rw [← act_mul4 d _ _ h, mul_inv_cancel, (d.mul τ h).1]
theorem saturate_eq_self_iff (d : ActionCompatibilityData 𝔥 a j w) {Γ : Subgroup G} {W : Set (CoordinateFamily g)} (h : W ⊆ domain2 𝔥) :
    hom_isSaturated a Γ W = W ↔ ∀ γ ∈ Γ, ∀ τ ∈ W, a γ τ ∈ W :=
  ⟨fun e γ u τ v => e.subset ⟨γ, u, τ, v, rfl⟩, fun e => Subset.antisymm (fun _ ⟨γ, u, τ, v, x⟩ => x ▸ e γ u τ v)
    fun τ v => ⟨1, Γ.one_mem, τ, v, (d.mul τ (h v)).1.symm⟩⟩

theorem closed_iff_common_zero_locus (l1 : coefficientNorm2) (hBlock5 : BlockLieProducts) (hFProp4 : F.ProductExpansionNormBounds) : uniformBoundFromThetaSelfPairs := by
  intro hBaseLemma hAuxLemma thetaZerosProved hFinalLemma g 𝔥 G _ a j w G₀ M 𝒯 st Γ hΓ W
  classical
  have d := st.chartData2
  refine ⟨fun h => ?_, fun ⟨h, hs⟩ => ?_⟩ <;> obtain ⟨h1, h2⟩ := closed_iff_separating.1 h
  · refine ⟨closed_iff_separating.2 ⟨h1, fun τ hτ n => ?_⟩, (saturate_eq_self_iff d h1).2 fun γ u τ v => by_contra fun n => ?_⟩
    · obtain ⟨f, ⟨k, f1⟩, f2, hFinite35⟩ := h2 τ hτ n
      obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := st.grading_rep
      obtain ⟨T, t1, t2⟩ := hB.ratIndicator τ hτ.1
      obtain ⟨e, b, e0, r⟩ := hAuxLemma g 𝔥 G a j w G₀ M 𝒯 st f ⟨k, f1.holo, fun γ u => f1.inv γ (hΓ u), f1.tagCoordMap⟩ T t1
      obtain ⟨hEmbed, e1, -⟩ := (hBlock5 g τ).2.1 𝔥 (scaleFilter l1 d hτ)
      have c := hBaseLemma g M 𝒯 st.grading_rep 𝔥 τ hEmbed b _ (e1 ▸ r)
      rw [← e1] at c
      obtain ⟨f', u1, hBoundLe11, hApprox53⟩ := (closed_iff_separating.1 c).2 τ hτ fun u => mul_ne_zero t2 (pow_ne_zero e f2) u.2
      exact ⟨f', u1, hBoundLe11, fun σ v => hApprox53 σ ⟨h1 v, mul_eq_zero_of_right _ ((pow_eq_zero_iff e0.ne').2 (hFinite35 σ v))⟩⟩
    · obtain ⟨f, ⟨k, f1⟩, f2, hFinite35⟩ := h2 _ (a_mem_Icc d γ (h1 v)) n
      exact f2 ((f1.inv γ u τ (h1 v)).trans (mul_eq_zero_of_right _ (hFinite35 τ v)))
  refine closed_iff_separating.2 ⟨h1, fun τ hτ n => ?_⟩
  obtain ⟨Λ, hLambdaMem, -, hΛ⟩ := thetaZerosProved g 𝔥 G a j w G₀ M 𝒯 st
  obtain ⟨s, hq⟩ : ∃ s : Finset Γ, ∀ γ : Γ, ∃ γ' ∈ s, (QuotientGroup.mk γ'.1⁻¹ : G ⧸ Λ) = QuotientGroup.mk γ.1⁻¹ :=
    ⟨(toFinite (univ : Set (G ⧸ Λ))).toFinset.image (Function.invFun fun γ : Γ => (QuotientGroup.mk γ.1⁻¹ : G ⧸ Λ)),
      fun γ => ⟨_, Finset.mem_image_of_mem _ ((Finite.mem_toFinset _).2 (mem_univ _)), Function.invFun_eq
        (f := fun γ : Γ => (QuotientGroup.mk γ.1⁻¹ : G ⧸ Λ)) ⟨γ, rfl⟩⟩⟩
  obtain ⟨h, u1, hBoundLe11, hApprox53⟩ := ((hFProp4 _ _ (domain2 𝔥) (thetaConstantAtLevel M)).1 W h).2.2 (s.image fun γ => a γ.1 τ) fun σ v => by
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 v
    exact ⟨a_mem_Icc d _ hτ, fun u => n (act_inv_act2 d γ.1 hτ ▸ (saturate_eq_self_iff d h1).1 hs _ (Γ.inv_mem γ.2) _ u)⟩
  obtain ⟨f, ⟨k, f1⟩, f2⟩ := hΛ h u1
  obtain ⟨f', v1, v2⟩ := (hFinalLemma g 𝔥 G a j w d Λ f ⟨k, f1⟩).2 hLambdaMem Γ
  refine ⟨f', v1, fun z => ?_, fun σ v => (v2 σ (h1 v)).2 ⟨1, Γ.one_mem, by
    rw [(d.mul σ (h1 v)).1]; exact (f2 σ (h1 v)).2 (hBoundLe11 σ v)⟩⟩
  obtain ⟨γ, x1, hGammaEq⟩ := (v2 τ hτ).1 z
  obtain ⟨γ', hGammaPrimeMem, y2⟩ := hq ⟨γ, x1⟩
  have := f1.inv _ (QuotientGroup.eq.1 y2) _ (a_mem_Icc d γ hτ)
  rw [hGammaEq, mul_zero, ← act_mul4 d _ _ hτ, inv_inv, inv_mul_cancel_right] at this
  exact hApprox53 _ (Finset.mem_image_of_mem _ hGammaPrimeMem) ((f2 _ (a_mem_Icc d _ hτ)).1 this)

end Siegel4.uniformThetaSelfBound
