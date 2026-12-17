/- Reading edition
Reduces finitely generated extensions to countable base fields and combines many
structural hypotheses to show full embedding families contain general-type subfields over
which the target is algebraic.
-/

import P.AdditionalResults.G.GeneralTypeDescentAndProducts
import P.AdditionalResults.T.TowerTransitivityReduction
import P.AdditionalResults.I.IntermediateFieldsAndOrbitDegreeBounds

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.GeneralTypeDescentAndProducts
open IntermediateField GT Set
open Coordinates4 (Qbar)

theorem transportModel (q : Type) {Ω R : Type} [Field q] [Field Ω] [Field R] [Algebra q Ω] [Algebra Ω R] (f : FinitelyGeneratedExtension Ω R) (interp : FinitenessOverClosure Ω R) :
    ∃ (Ω₀ : IntermediateField q Ω) (R₀ : IntermediateField Ω₀ R), GridBoundary Ω R₀.val ∧ FinitelyGeneratedExtension q Ω₀ ∧ FinitelyGeneratedExtension Ω₀ R₀ ∧ FinitenessOverClosure Ω₀ R₀ := by
  let _ : Algebra q R := ((algebraMap Ω R).comp (algebraMap q Ω)).toAlgebra
  have : IsScalarTower q Ω R := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s, G, fs, hFs, -, top, tr⟩ := TowerTransitivityReduction.exists_finite_descent_trdeg_eq f finite_empty
  obtain ⟨R₁, f₁, hs, hG⟩ : ∃ R₁ : IntermediateField q R, R₁.FG ∧ (∀ x ∈ s, algebraMap Ω R x ∈ R₁) ∧ ∀ a ∈ G, a ∈ R₁ :=
    ⟨adjoin q (algebraMap Ω R '' s ∪ G), fg_adjoin_of_finite ((fs.image _).union hFs), fun x m => subset_adjoin _ _ (.inl ⟨x, m, rfl⟩), fun a m => subset_adjoin _ _ (.inr m)⟩
  obtain ⟨Ω₀, h₀⟩ : ∃ Ω₀ : IntermediateField q Ω, ∀ x, x ∈ Ω₀ ↔ algebraMap Ω R x ∈ R₁ := ⟨R₁.comap (IsScalarTower.toAlgHom q Ω R), fun _ => Iff.rfl⟩
  refine ⟨Ω₀, adjoin Ω₀ G, ⟨top_unique (top.ge.trans (adjoin.mono _ _ _ fun a m => ⟨⟨a, subset_adjoin _ _ m⟩, rfl⟩)), tr Ω₀ fun x m => ⟨⟨x, (h₀ x).2 (hs x m)⟩, rfl⟩⟩,
    ?_, TowerTransitivityReduction.fg_top_adjoin_finite hFs, fun a al => ?_⟩
  · have l : Ω₀.map (IsScalarTower.toAlgHom q Ω R) ≤ R₁ := by
      rintro _ ⟨x, m, rfl⟩
      exact (h₀ x).1 m
    have := essFiniteType_iff.2 (GT.IntermediateFieldTheory.fg_of_le_of_fg l f₁)
    exact fg_top_iff.2 (Algebra.EssFiniteType.of_surjective (Ω₀.equivMap (IsScalarTower.toAlgHom q Ω R)).symm.toAlgHom (AlgEquiv.surjective _))
  · obtain ⟨x, hx⟩ := mem_bot.1 (interp a ((al.algebraMap (A := R)).tower_top Ω))
    have m : (a : R) ∈ R₁ := map_mem_of_mem_adjoin4 (RingHom.id R) R₁.toSubfield (fun c => (h₀ c.1).1 c.2) hG a.2
    exact mem_bot.2 ⟨⟨x, (h₀ x).2 (hx.symm ▸ m)⟩, Subtype.ext hx⟩

theorem gen (hDualDerivations : DualDerivationsAndJacobianChange) (sub : GeneralTypeStableUnderBaseChange) (down : GeneralTypeDescends) (hBaseChange : BaseChangeProperties2) (pow : GenericCompositumExists) (cmp : HolomorphicCoordinateHeightComparison) (is_galois_of_algebraic_alg_closed : GeneralTypeSubfieldsBoundedByDescent) (hCompat59 : FiberPowerGeneralTypeSubfield) (q : Type) {k Ω R : Type} [Field q] [Field k] [Field Ω] [Field R] [CharZero q]
    [Algebra q Qbar] [Algebra.IsAlgebraic q Qbar] [Algebra q k] [Algebra k Ω] [Algebra Ω R] (interp : FinitenessOverClosure Ω R) (g : GeneralType2 Ω R) :
    ∃ n₀, ∀ n ≥ n₀, ForAllIndependentEmbeddings k Ω R (Fin n) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, GeneralType2 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  let _ : Algebra q Ω := ((algebraMap k Ω).comp (algebraMap q k)).toAlgebra
  obtain ⟨Ω₀, R₀, fr, f, f₀, hfSpec⟩ := transportModel q g.1 interp
  have e (x : q) : algebraMap Ω₀ Ω (algebraMap q Ω₀ x) = algebraMap k Ω (algebraMap q k x) := (IsScalarTower.algebraMap_apply q Ω₀ Ω x).symm
  exact fin (q := q) (k := k) (Ω₀ := Ω₀) (R₀ := R₀) hDualDerivations sub down hBaseChange pow is_galois_of_algebraic_alg_closed hCompat59 cmp e R₀.val fr f f₀ hfSpec interp g

theorem finiteness_of_components : UniformBounds2.MainReductionChain := by
  intro left_supplement_of_base sub down toTensor2 pow cmp is_galois_of_algebraic_alg_closed hCompat59 k Ω R _ _ _ _ _ _ _ _ interp g
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  exact gen (k := k) left_supplement_of_base sub down toTensor2 pow cmp is_galois_of_algebraic_alg_closed hCompat59 ℚ interp g
end UniformBounds2.GeneralTypeDescentAndProducts
