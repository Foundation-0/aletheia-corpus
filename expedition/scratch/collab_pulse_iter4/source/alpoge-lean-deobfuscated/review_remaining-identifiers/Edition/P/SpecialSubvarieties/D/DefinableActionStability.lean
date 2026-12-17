/- Reading edition
Shows that growth-controlled functions on the Siegel space remain growth-controlled after
composing with the group action. This feeds into the definability argument for orbit
images of Lie domains.
-/

import P.SpecialSubvarieties.H.HermitianDomainTransferConditions
import P.SpecialSubvarieties.T.TopLevelAssemblyLemmas
import P.SpecialSubvarieties.S.SlashOperatorGrowthBounds

set_option autoImplicit false
namespace HermitianTransfer.DefinableActionStability
open Matrix Siegel4 Siegel4.Uniformity2 Siegel4.uniformThetaSelfBound Siegel4.Top Set
open Siegel2 hiding Closed2 Subvariety2 chains2 dim sectionMassDefect Optimal2 OptFinite2 AtypFinite2 forms2 IsSpecialSet IsForm2 IsHolomorphicAtIdentity
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → CoordinateFamily g → CoordinateFamily g} {j : G → CoordinateFamily g → ℂ} {ν : CoordinateFamily g → ℝ}

theorem hermitianDomain2 (l1 : coefficientNorm2) (D : GaussianFiltrationData 𝔥 a j ν) (γ : G) (𝔨 : Lie g) (le : 𝔨 ≤ 𝔥) : ∃ imageSubalg ≤ 𝔥, a γ '' domain2 𝔨 = domain2 imageSubalg := by
  obtain ⟨φ, ψ, h1, h3⟩ := D.rat γ
  have h2 : ∀ τ ∈ domain2 𝔥, ∀ Y, isComplexStructureAt τ Y → isComplexStructureAt (a γ τ) (ψ Y) := fun τ h Y c =>
    (((l1 g).1 _ ((D.mul τ h).2 γ).1.1).2.2.2.2 _).2 (by rw [h3 τ h, (((l1 g).1 τ h.1).2.2.2.2 Y).1 c])
  have mp : ∀ U V : Set (MatrixFamily g ℚ), U ⊆ 𝔥 → (∀ B, B ∈ V ↔ ∃ A : 𝔥, A.1 ∈ U ∧ (φ A).1 = B) →
      (realSpan2 U).map ψ = realSpan2 V := fun U V s h => by
    rw [realSpan2, realSpan2, Submodule.map_span]; congr 1; ext Y
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨_, (h _).2 ⟨⟨A, s hA⟩, hA, rfl⟩, (h1 ⟨A, s hA⟩).symm⟩
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨A, hA, rfl⟩ := (h B).1 hB
      exact ⟨_, ⟨A, hA, rfl⟩, h1 A⟩
  have mono : ∀ 𝔩 : Lie g, 𝔩 ≤ 𝔥 → realSpan2 (𝔩 : Set (MatrixFamily g ℚ)) ≤ realSpan2 𝔥 := fun 𝔩 h =>
    Submodule.span_mono (Set.image_mono h)
  let imageSubalg : Lie g := ((𝔨.comap 𝔥.incl).map φ.toLieHom).map 𝔥.incl
  have le' : imageSubalg ≤ 𝔥 := by rintro _ ⟨A, -, rfl⟩; exact A.2
  have m1 := mp 𝔨 imageSubalg le fun B => ⟨by rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨A, hA, rfl⟩,
    by rintro ⟨A, hA, rfl⟩; exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩⟩
  have hEquivTransfer := mp 𝔥 𝔥 subset_rfl fun B => ⟨fun h => ⟨φ.symm ⟨B, h⟩, (φ.symm ⟨B, h⟩).2, by simp⟩,
    by rintro ⟨A, -, rfl⟩; exact (φ A).2⟩
  have inj : Function.Injective (ψ.restrict (p := realSpan2 𝔥) (q := realSpan2 𝔥) fun Y h => hEquivTransfer.le ⟨Y, h, rfl⟩) :=
    LinearMap.injective_iff_surjective.2 fun Y => by
      obtain ⟨Z, hDataZ, e⟩ := hEquivTransfer.ge Y.2
      exact ⟨⟨Z, hDataZ⟩, Subtype.ext e⟩
  refine ⟨imageSubalg, le', Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨τ, ⟨hτ, Y, hY, c⟩, rfl⟩
    have m : τ ∈ domain2 𝔥 := ⟨hτ, Y, mono _ le hY, c⟩
    exact ⟨((D.mul τ m).2 γ).1.1, ψ Y, m1.le ⟨Y, hY, rfl⟩, h2 τ m Y c⟩
  · rintro τ ⟨hτ, Y, hY, c⟩
    obtain ⟨e1, e2⟩ := D.mul τ ⟨hτ, Y, mono _ le' hY, c⟩
    obtain ⟨m, hActionMulInv⟩ := e2 γ⁻¹
    have e : a γ (a γ⁻¹ τ) = τ := by rw [← (hActionMulInv γ).1, mul_inv_cancel, e1]
    obtain ⟨Z, hDataZ, rfl⟩ := m1.ge hY
    obtain ⟨Z', hZ', c'⟩ := m.2
    have c2 := h2 _ m Z' c'
    rw [e] at c2
    have u := ((l1 g).1 τ hτ).2.2.2.2
    have : (⟨Z', hZ'⟩ : realSpan2 (𝔥 : Set (MatrixFamily g ℚ))) = ⟨Z, mono _ le hDataZ⟩ :=
      inj (Subtype.ext (((u _).1 c2).trans ((u _).1 c).symm))
    obtain rfl : Z' = Z := congrArg Subtype.val this
    exact ⟨_, ⟨m.1, Z', hDataZ, c'⟩, e⟩

theorem growth_function_comp_action (D : GaussianFiltrationData 𝔥 a j ν) (γ : G) {f : CoordinateFamily g → ℂ} (h : f ∈ polynomialGrowthFunctions 𝔥) : (fun τ => f (a γ τ)) ∈ polynomialGrowthFunctions 𝔥 := by
  obtain ⟨h1, C, n, h2⟩ := h
  obtain ⟨-, ψ, -, h3⟩ := D.rat γ
  obtain ⟨C', h4⟩ := GaloisEquivThetaRatios.exists_trace_bound_linear ψ
  refine ⟨DifferentiableOn.comp (f := fun (τ : Fin g → Fin g → ℂ) p q => a γ (Matrix.of τ) p q) h1
    (differentiableOn_pi.2 fun p => differentiableOn_pi.2 fun q => (D.holomorphic γ).2 p q) fun τ hτ => ((D.mul _ hτ).2 γ).1,
    |C| * C' ^ n, n, fun τ hτ => (h2 _ ((D.mul τ hτ).2 γ).1).trans ?_⟩
  have hActionHeightNonneg : 0 ≤ growthWeight (a γ τ) := add_nonneg zero_le_one (GaloisEquivThetaRatios.trace_transpose_mul_self_nonneg _)
  have h7 : growthWeight (a γ τ) ≤ C' * growthWeight τ := by rw [growthWeight, h3 τ hτ]; exact h4 _
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ hActionHeightNonneg h7 n) (pow_nonneg hActionHeightNonneg n) (abs_nonneg C)

theorem adjoin_eq_top_of_tower_generators (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hQuadPrinciple : F.ApproximateQuadraticFormPrinciple) (q : F.QuotientByGroupTransfer) : AutomorphicZilberPinkReduction := by
  intro baseDatum actionDatum groupDatum g 𝔥 G _ a j ν d hDown τ hτ
  have am := fun γ x hx => ((d.mul x hx).2 γ).1
  have mu := fun δ γ x hx => (((d.mul x hx).2 γ).2 δ).1
  have hInvActionAction : ∀ γ, ∀ x ∈ domain2 𝔥, a γ⁻¹ (a γ x) = x := fun γ x h => by rw [← mu _ _ x h, inv_mul_cancel, (d.mul x h).1]
  have hActionInvAction : ∀ γ, ∀ x ∈ domain2 𝔥, a γ (a γ⁻¹ x) = x := fun γ x h => by rw [← mu _ _ x h, mul_inv_cancel, (d.mul x h).1]
  obtain ⟨d0, exists_mod_coloring_of_rank_le⟩ := actionDatum g 𝔥 τ ⟨hτ.1, d.sp, hτ.2.elim fun Y u => (((l1 g).1 τ hτ.1).2.2.2.2 Y).1 u.2 ▸ u.1⟩
  obtain ⟨G₁, f1, hNormal, up⟩ : ∃ G₁ : Subgroup G, G₁.FiniteIndex ∧ G₁.Normal ∧
      ∀ γ ∈ G₁, ∃ δ ∈ arithmeticSubgroup 𝔥, ∀ x ∈ domain2 𝔥, a γ x = act2 δ.1 x :=
    d.up.elim fun G₀ ⟨_, u⟩ => ⟨G₀.normalCore, inferInstance, inferInstance, fun γ h => u γ (G₀.normalCore_le h)⟩
  have hInvActionAgreement : ∀ γ (δ : SubFamily g), (∀ x ∈ domain2 𝔥, a γ x = act2 δ.1 x) → ∀ x ∈ domain2 𝔥, a γ⁻¹ x = act2 (δ⁻¹).1 x :=
    fun γ δ h x hx => by rw [← action_inv_action routing_lower_bound δ (am γ⁻¹ x hx).1, ← h _ (am γ⁻¹ x hx), hActionInvAction γ x hx]
  have hMulActionAgreement : ∀ γ γ' (δ δ' : SubFamily g), (∀ x ∈ domain2 𝔥, a γ x = act2 δ.1 x) → (∀ x ∈ domain2 𝔥, a γ' x = act2 δ'.1 x) →
      ∀ x ∈ domain2 𝔥, a (γ * γ') x = act2 (δ * δ').1 x := fun γ γ' δ δ' h h' x hx => by
    rw [mu _ _ x hx, action_mul routing_lower_bound _ _ hx.1, h _ (am γ' x hx), h' x hx]
  let Γ : Subgroup (arithmeticSubgroup 𝔥) :=
    { carrier := {δ | ∃ γ ∈ G₁, ∀ x ∈ domain2 𝔥, a γ x = act2 δ.1.1 x}
      one_mem' := ⟨1, one_mem _, fun x h => (d.mul x h).1.trans (action_one routing_lower_bound x).symm⟩
      mul_mem' := fun ⟨γ, u, v⟩ ⟨γ', u', v'⟩ => ⟨γ * γ', mul_mem u u', hMulActionAgreement _ _ _ _ v v'⟩
      inv_mem' := fun ⟨γ, u, v⟩ => ⟨γ⁻¹, inv_mem u, hInvActionAgreement _ _ v⟩ }
  have hGammaFiniteIndex : Γ.FiniteIndex := by
    obtain ⟨Λ, hLambdaFiniteIndex, h⟩ := hDown
    choose c hc using fun δ : Λ => h δ δ.2
    have : Finite (Λ ⧸ Γ.subgroupOf Λ) := Finite.of_injective (fun y => (QuotientGroup.mk (c y.out) : G ⧸ G₁)) fun y y' e => by
      rw [← y.out_eq', ← y'.out_eq']
      exact QuotientGroup.eq.2 ⟨_, QuotientGroup.eq.1 e, hMulActionAgreement _ _ _ _ (hInvActionAgreement _ _ (hc _)) (hc _)⟩
    have h1 : (Γ ⊓ Λ).index ≠ 0 := by
      rw [← Subgroup.relIndex_mul_index (inf_le_right : Γ ⊓ Λ ≤ Λ), Subgroup.inf_relIndex_right]
      exact mul_ne_zero Subgroup.index_ne_zero_of_finite hLambdaFiniteIndex.1
    exact ⟨fun e => h1 (Nat.eq_zero_of_zero_dvd (e ▸ Subgroup.index_dvd_of_le inf_le_left))⟩
  have st : ∀ E ⊆ domain2 𝔥, hom_isSaturated (fun δ : arithmeticSubgroup 𝔥 => act2 δ.1.1) Γ E = hom_isSaturated a G₁ E := fun E h => Subset.antisymm
    (fun _ ⟨_, ⟨γ, u, v⟩, x, w, e⟩ => ⟨γ, u, x, w, e.trans (v x (h w)).symm⟩) fun _ ⟨γ, u, x, w, e⟩ =>
      (up γ u).elim fun δ v => ⟨⟨δ, v.1⟩, ⟨γ, u, v.2⟩, x, w, e.trans (v.2 x (h w))⟩
  have hTopSaturation : ∀ E ⊆ domain2 𝔥, hom_isSaturated a ⊤ (hom_isSaturated a G₁ E) = hom_isSaturated a ⊤ E := fun E h =>
    Subset.antisymm (fun _ ⟨γ, _, _, ⟨δ, _, x, u, e⟩, e'⟩ => ⟨γ * δ, trivial, x, u, by rw [mu _ _ x (h u), ← e, e']⟩)
      fun _ ⟨γ, _, x, u, e⟩ => ⟨γ, trivial, x, ⟨1, one_mem _, x, u, (d.mul x (h u)).1.symm⟩, e⟩
  have hImageSaturation : ∀ γ, ∀ E ⊆ domain2 𝔥, a γ '' hom_isSaturated a G₁ E = hom_isSaturated a G₁ (a γ '' E) := fun γ E h => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
      exact ⟨_, hNormal.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by rw [← mu _ _ x (h u), ← mu _ _ x (h u), inv_mul_cancel_right]⟩
    · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, hNormal.conj_mem' s s1 γ, x, u, rfl⟩, by
        rw [← mu _ _ x (h u), ← mu _ _ x (h u), ← mul_assoc, mul_inv_cancel_left]⟩
  have cl : ∀ W, Closed2 (domain2 𝔥) (forms2 𝔥 (fun δ : arithmeticSubgroup 𝔥 => act2 δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 Γ) W ↔
      Closed2 (domain2 𝔥) (polynomialGrowthFunctions 𝔥) W ∧ hom_isSaturated a G₁ W = W := fun W =>
    (exists_mod_coloring_of_rank_le Γ W).trans (and_congr_right fun h => by rw [st W (closed_iff_separating.1 h).1])
  obtain ⟨p1, p⟩ := groupDatum g 𝔥 _ _ _ 1 d0 Γ hGammaFiniteIndex
  obtain ⟨⟨p2, -, hPointSpec, hPointBound, hMulAux4⟩, hTauSpec, -⟩ := p τ hτ
  obtain ⟨formDatum, formFamily, formParam, hFormSpec, hFormConclusion⟩ := q _ G a ⊤ (domain2 𝔥) _ (boundedAutomorphicForms 𝔥 a j ν ⊤) _ (IsSpecialSet 𝔥 a ⊤) p1
    (fun x hx => ⟨(d.mul x hx).1, fun γ _ => ⟨am γ x hx, fun δ _ => mu δ γ x hx⟩⟩)
    (fun W h => by
      obtain ⟨h0, h3⟩ := (cl W).1 h
      obtain ⟨h1, h2⟩ := closed_iff_separating.1 h0
      refine ⟨(finite_range fun y : G ⧸ G₁ => a y.out '' W).subset ?_, fun γ _ => (cl _).2 ⟨closed_iff_separating.2
        ⟨fun _ ⟨x, u, e⟩ => e ▸ am γ x (h1 u), fun x u n => ?_⟩, by rw [← hImageSaturation γ W h1, h3]⟩⟩
      · rintro _ ⟨γ, -, rfl⟩
        obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul G₁ γ
        refine ⟨(γ : G ⧸ G₁), ?_⟩
        simp only [hs]
        exact Subset.antisymm (fun _ ⟨x, u, e⟩ => ⟨_, h3.subset ⟨s, s.2, x, u, rfl⟩, (mu γ s x (h1 u)).symm.trans e⟩)
          fun _ ⟨x, u, e⟩ => ⟨_, h3.subset ⟨_, inv_mem s.2, x, u, rfl⟩,
            (mu _ _ x (h1 u)).symm.trans (by rw [mul_inv_cancel_right, e])⟩
      obtain ⟨f, u1, hFAtInv, hFOnSet⟩ := h2 _ (am γ⁻¹ x u) fun v => n ⟨_, v, hActionInvAction γ x u⟩
      refine ⟨_, growth_function_comp_action d γ⁻¹ u1, hFAtInv, ?_⟩
      rintro _ ⟨y, hYMem, rfl⟩
      exact (congrArg f (hInvActionAction γ y (h1 hYMem))).trans (hFOnSet y hYMem))
    (fun W => (baseDatum g 𝔥 G a j ν d ⊤ W).trans (and_congr_left fun e => ⟨fun h => (cl W).2 ⟨h, Subset.antisymm
      (fun _ ⟨γ, _, u⟩ => e.subset ⟨γ, trivial, u⟩) fun x u =>
        ⟨1, one_mem _, x, u, (d.mul x ((closed_iff_separating.1 h).1 u)).1.symm⟩⟩, fun h => ((cl W).1 h).1⟩))
    (by
      rintro _ ⟨𝔨, k1_2, k2, rfl⟩ γ -
      obtain ⟨imageSubalg, hTransformSpec, hTransformBound⟩ := hermitianDomain2 l1 d γ 𝔨 k1_2
      exact ⟨imageSubalg, hTransformSpec, hTransformBound ▸ k2.image _, by rw [st _ (domain_mono2 k1_2), st _ (domain_mono2 hTransformSpec), hImageSaturation γ _ (domain_mono2 k1_2), hTransformBound]⟩)
    (fun S' => ⟨fun ⟨𝔨, k1_2, k2, e⟩ => ⟨_, ⟨𝔨, k1_2, k2, rfl⟩, by
      rw [st _ (domain_mono2 k1_2)]; exact e.trans (hTopSaturation _ (domain_mono2 k1_2)).symm⟩, by
      rintro ⟨_, ⟨𝔨, k1_2, k2, rfl⟩, rfl⟩
      exact ⟨𝔨, k1_2, k2, by rw [st _ (domain_mono2 k1_2)]; exact hTopSaturation _ (domain_mono2 k1_2)⟩⟩) ⟨hPointSpec, hMulAux4⟩
  have hu : ∀ W, hull2 (fun p q => ∃ γ, q = a γ p) W = hom_isSaturated a ⊤ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, e⟩ => ⟨γ, trivial, x, u, e⟩, fun ⟨γ, _, x, u, e⟩ => ⟨x, u, γ, e⟩⟩
  refine ⟨⟨fun x hx => ?_, fun W h => (hu W).trans ((baseDatum g 𝔥 G a j ν d ⊤ W).1 h).2, hFormSpec.1, ?_, hFormSpec.2⟩, hFormConclusion hTauSpec,
    hQuadPrinciple _ _ _ _ formDatum hFormSpec (hFormConclusion hTauSpec)⟩
  · have s := singleton_subset_iff.2 hx
    have b := p2 x hx
    rw [show hull2 (fun p q => ∃ γ ∈ Γ, q = act2 γ.1.1 p) {x} = hom_isSaturated (fun δ : arithmeticSubgroup 𝔥 => act2 δ.1.1) Γ {x} from Set.ext fun _ =>
      ⟨fun ⟨x, u, γ, v, e⟩ => ⟨γ, v, x, u, e⟩, fun ⟨γ, v, x, u, e⟩ => ⟨x, u, γ, v, e⟩⟩, st _ s] at b
    rw [hu, ← hTopSaturation _ s]
    exact formFamily _ b
  · rw [show chains2 _ _ _ = _ from formParam]
    exact hPointBound

end HermitianTransfer.DefinableActionStability
