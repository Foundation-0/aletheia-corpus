/- Reading edition
Shows the rational Lie subalgebra data in each genus form a countable type, and assembles
many imported hypotheses into the Zilber–Pink style conclusion for zero loci of forms on a
domain.
-/

import P.SpecialSubvarieties.C.CompatibleGroupPairsForForms
set_option autoImplicit false
namespace Siegel4.FiniteIndexZilberPink
open Matrix Set Siegel4.Uniformity2 Siegel4.uniformThetaSelfBound Siegel4.commonModelFieldGenerator
open Siegel2 (CoordinateFamily MatrixFamily Lie domain2 siegelProof diagonal_equalizer_stable hFinMod partner orbitSet thetaForms)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem countable_lie (g : ℕ) : Countable (Lie g) := by
  have : Countable (MatrixFamily g ℚ) := inferInstanceAs (Countable (Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℚ))
  have : Countable (Submodule ℚ (MatrixFamily g ℚ)) := Function.Surjective.countable
    (f := fun s : Finset (MatrixFamily g ℚ) => Submodule.span ℚ (s : Set (MatrixFamily g ℚ))) fun U => IsNoetherian.noetherian U
  exact LieSubalgebra.toSubmodule_injective.countable

theorem bounds_pull (o : Top.IsTrivialOn) (hF : Siegel2.AlgebraicLocusFromLocalCharts) (H : ThetaModularProducts.PointCountHypotheses) (mod : Siegel2.DefiningMatrixHeightBound) (p2 : Siegel2.F.BinaryPolynomial2) (del : LevelCongruenceNormalizes) (cl : uniformThetaSelfBound) (dom : embeddingDomainCorrespondence)
    (main : Quantitative2) (g : ℕ) (𝔥 : Lie g) (G : Type) [Group G] (a : G → CoordinateFamily g → CoordinateFamily g) (j : G → CoordinateFamily g → ℂ) (w : ℕ)
    (d : ActionCompatibilityData 𝔥 a j w) (Λ : Subgroup G) (fin : Λ.FiniteIndex) : Siegel2.F.NoetherianClosedSystem (domain2 𝔥) (forms2 𝔥 a j w Λ) ∧
    ∀ τ ∈ domain2 𝔥, ZilberPinkHolds2 (domain2 𝔥) (forms2 𝔥 a j w Λ) (IsSpecialSet 𝔥 a Λ) (fun p q => ∃ γ ∈ Λ, q = a γ p) (hFinMod 𝔥 τ) := by
  obtain ⟨M, m0, hM⟩ := (o.zp g).conj2 (Top.frobeniusData_localProductExpansion o.l1 o.routing_lower_bound del d)
  obtain ⟨⟨𝒯, l, hN, hS, -⟩, hs⟩ := hM M m0 dvd_rfl
  obtain ⟨G₀, st⟩ := hs 𝒯 l
  obtain ⟨Λ₀, le, Δ, P⟩ := exists_pair_of_finiteIndex st fin
  have zp := fun τ t => main g 𝔥 G a j w d τ t _ ((((o.l1 g).1 τ t.1).2.2.2.2 _).2 rfl)
  obtain ⟨τ₀, t₀⟩ := d.ne
  have inv := (o.a2 g M 𝒯 l).2.2.2.2.2.1
  obtain ⟨hFormsWitness, hFormsSpec⟩ := dropUnit (D := domain2 𝔥) (S := orbitSet (diagonal_equalizer_stable g M) (domain2 𝔥)) (𝓕' := forms2 𝔥 a j w ⊤) o.n1 hN
    (generalPosition_of_model p2 (mod g M 𝒯 l)) (hS.1 _ ⟨𝔥, d.ne, rfl⟩).1 (fun x u => ⟨1, one_mem _, x, u, arithmeticAction_one_apply.symm⟩)
    (fun _ ⟨s, u, y, v, e⟩ => ⟨y, v, fun Z z => ⟨fun b => (inv Z z).subset ⟨s⁻¹, inv_mem u, _, b, by
      rw [e, commonModelFieldGenerator.inv_action_action _ v.1]⟩, fun b => (inv Z z).subset ⟨s, u, y, b, e⟩⟩⟩)
    empty_closed union_closed fun W h => ((cl g 𝔥 G a j w G₀ M 𝒯 st ⊤ le_top W).1 h).1
  have c := periodRepresentation_of_normal d P.left_combined_of_linear_input P.fin
  have n := c.closed_set_dimension_axioms hFormsWitness (zp τ₀ t₀).1.2.2.2.1.bddAbove
  have := countable_lie g
  have hFormsTail : Siegel2.F.hasSpecialClosure (domain2 𝔥) (forms2 𝔥 a j w Λ₀) (IsSpecialSet 𝔥 a Λ₀) := exists_local_minimal_denominator (c.gen o.n1 n hFormsSpec)
    ((countable_range fun 𝔨 : Lie g => hom_isSaturated a Λ₀ (domain2 𝔨)).mono fun _ h => h.imp fun _ e => e.2.2.symm) (by
      rintro _ ⟨𝔨, k1_2, ⟨x, hxMemDomain⟩, rfl⟩
      obtain ⟨imageSubalg, b1, b2⟩ := (o.hBlock5 g x).1 𝔨 hxMemDomain
      obtain ⟨hPartnerSpec2, hDomainEq, -⟩ := (o.hBlock5 g x).2.1 imageSubalg b1
      have hTopMono := Top.domain_mono2 k1_2
      rw [← b2, hDomainEq] at hTopMono ⊢
      exact saturate_isSubvariety hF H st P hPartnerSpec2 hTopMono) fun p u => by
      obtain ⟨m1, hPartnerSpec⟩ := (o.locUnif g).2.2.2.2 p u.1
      have hPartnerLe : ∀ 𝔨 : Lie g, p ∈ domain2 𝔨 → partner p ≤ 𝔨 := fun 𝔨 ⟨_, Y, v, y⟩ =>
        hPartnerSpec 𝔨 ((((o.l1 g).1 p u.1).2.2.2.2 Y).1 y ▸ v)
      have hpMemPartnerDomain := (((o.hBlock5 g p).2.1 _ m1).2.2.2.1 p).2 m1
      refine ⟨hom_isSaturated a Λ₀ (domain2 (partner p)), ⟨⟨_, hPartnerLe 𝔥 u, ⟨p, hpMemPartnerDomain⟩, rfl⟩, 1, one_mem _, p, hpMemPartnerDomain, (d.mul p u).1.symm⟩, ?_⟩
      rintro _ ⟨⟨𝔨, k1_2, -, rfl⟩, γ, v, x, t, e⟩ _ ⟨δ, v', y, t', rfl⟩
      obtain ⟨imageSubalg, -, b⟩ := dom g 𝔥 G a j w d γ 𝔨 k1_2
      obtain ⟨z, t'', rfl⟩ := b.ge (Top.domain_mono2 (hPartnerLe imageSubalg (b.le ⟨x, t, e.symm⟩)) t')
      exact ⟨δ * γ, mul_mem v' v, z, t'', (act_mul4 d _ _ (Top.domain_mono2 k1_2 t'')).symm⟩
  have op := c.opt o.n1 n (fun S h γ _ => weaklySpecial_image d dom P.left_combined_of_linear_input h γ) (heightLeftTail_iff_exists d le_top) hFormsTail (zp τ₀ t₀).2.1
  obtain ⟨hBaseForms, hTargetForms, hDeltaLe, hFormsRelation, hTailSpec⟩ := o.q _ G a Λ (domain2 𝔥) (forms2 𝔥 a j w Λ₀) (forms2 𝔥 a j w Λ) _ (IsSpecialSet 𝔥 a Λ) n
    (domain_isAction d Λ) (fun W h => ⟨(c.finite_top W h).1.subset fun _ ⟨γ, _, e⟩ => ⟨γ, trivial, e⟩, fun γ _ => c.mv W h γ⟩)
    (closed_iff_closed_and_saturated d P.left_combined_of_linear_input P.fin le) (fun S h γ _ => weaklySpecial_image d dom P.left_combined_of_linear_input h γ) (heightLeftTail_iff_exists d le) hFormsTail
  have hu : ∀ W, hull2 (fun p q => ∃ γ ∈ Λ, q = a γ p) W = hom_isSaturated a Λ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, v, e⟩ => ⟨γ, v, x, u, e⟩, fun ⟨γ, v, x, u, e⟩ => ⟨x, u, γ, v, e⟩⟩
  refine ⟨hBaseForms, fun τ t => ⟨⟨fun x u => ?_, fun W h => (hu W).trans ((closed_iff_closed_and_saturated d P.left_combined_of_linear_input P.fin le W).1 h).2, hFormsRelation.1, ?_, hFormsRelation.2⟩,
    hTailSpec op, o.hQuadPrinciple _ _ _ _ hBaseForms hFormsRelation (hTailSpec op)⟩⟩
  · obtain ⟨b1, b2, -⟩ := (o.hBlock5 g x).2.2.2 u.1
    have s := singleton_subset_iff.2 u
    rw [hu, ← saturate_saturate_of_le d le s, ← b2]
    exact hTargetForms _ (saturate_isSubvariety hF H st P b1 (b2.le.trans s))
  · rw [show chains2 _ _ _ = _ from hDeltaLe.trans
      (chains_eq_of_saturated c.cl o.n1 n c.act c.finite_top (saturate_subset c.act subset_rfl)).symm]
    exact (zp τ t).1.2.2.2.1

end Siegel4.FiniteIndexZilberPink
