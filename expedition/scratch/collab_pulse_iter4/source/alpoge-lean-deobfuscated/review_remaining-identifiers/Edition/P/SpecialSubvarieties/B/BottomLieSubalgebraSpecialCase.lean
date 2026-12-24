/- Reading edition
Treats the zero Lie subalgebra as a special subalgebra, transports coordinate rank
embeddings to the trivial datum, and uses this with closedness inputs to derive the
infinitesimal action statement.
-/

import P.SpecialSubvarieties.H.HermitianDomainOrbitClosedness
import P.Shimura.M.ModularActionOrbitBasics
import P.Shimura.A.ArithmeticSaturationOfAdmissibleLoci
import P.PureShimura.C.CountableClosedCoversOfSubvarieties

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.FinitenessStatement
open Matrix PureShimura2 MixedShimura3 Set
open MixedShimura3.MixedDatum (IsAdmissibleExtension TorsionMatrixCompatibility pairedLocus specialHull SpecialSet2 stateAt)
open MixedShimura2.ProjectiveTransfer (closed_subset_ambient mem_closed_of_proportional proportional_refl)
open Siegel2.F (coordForm)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g r M : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r}
theorem bottom_generated_lie_le (𝔥 : Siegel2.Lie (g + r)) : MixedShimura2.modular_uniform_below_budget g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, h, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 h]; simp)
theorem bot_symmetric : MixedShimura2.Special2.depth4 (⊥ : MixedShimura2.Sub r) := fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero
def toBot (e : CoordinateRankEmbedding D μ₀ r B 𝔲) : CoordinateRankEmbedding D.trivialValue2 μ₀ r B ⊥ := ⟨e.ρ, e.α, e.σ, ⟨bot_symmetric, fun A => ⟨fun h => ⟨0, zero_mem _,
  ((LieSubalgebra.mem_bot _).1 (bottom_generated_lie_le ⊥ h)).trans (map_zero _).symm⟩, fun ⟨x, u, h⟩ => by
    rw [h, show x = 0 from u, map_zero]; exact zero_mem _⟩⟩, e.monoElt, e.inj, e.pt, e.col, e.localShiftPoint⟩

variable {κ : Type} [Fintype κ] {θ : Vec2 B.D.n ℝ → κ → ℂ}
theorem sound (a : OptimalSubvarietyInputs) (t : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (lm : RationalPeriodMap B r M θ) : Siegel2.F.hasSpecialClosure (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) (SpecialSet2 M ⊥) := by
  obtain ⟨𝒯, hFinMod⟩ := lm.mod
  obtain ⟨L1, L2⟩ := l1 g r B
  have := @MixedShimura3.HasLocalProductExpansion.countable_rat_submodule
  have : Countable (Siegel2.MatrixFamily (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have : Countable (Siegel2.Lie (g + r)) := (Function.Surjective.countable (f := fun s : Finset (Siegel2.MatrixFamily (g + r) ℚ) =>
    LieSubalgebra.lieSpan ℚ _ (Submodule.span ℚ (s : Set (Siegel2.MatrixFamily (g + r) ℚ)))) fun U => (IsNoetherian.noetherian U.toSubmodule).imp
      fun s h => by simp only [h]; exact U.lieSpan_eq)
  refine Siegel4.FiniteIndexZilberPink.exists_local_minimal_denominator (fun V v _ => PureShimura2.PrimeFiltrationFamily.subset_member_of_countable_cover a.G.f.binaryTag hFinMod v) ((countable_range fun l : B.L r => MixedDatum.levelOrbit M {z | IsAdmissibleExtension l z}).mono ?_) ?_
    fun p u => have w := (L1 ⊥ bot_symmetric p u).1; ⟨_, ⟨⟨_, p, w, bottom_generated_lie_le _, rfl⟩, MixedShimura3.mem_orbit_hull ((((L2 _ _).1 w).2 _).2 w)⟩, ?_⟩
  · rintro _ ⟨l, x, h, -, rfl⟩; exact ⟨l, congrArg _ (Set.ext ((L2 l x).1 h).2).symm⟩
  · rintro _ ⟨l, x, h, -, rfl⟩; exact (lm.alg l x ((L2 _ _).1 h).1).1
  · rintro _ ⟨⟨l, q, h, -, rfl⟩, m⟩
    obtain ⟨l', k, -⟩ := ThetaConjugacy.exists_admissible_locus_in_saturation a t l1 lm.level2.2.1 h m
    exact ThetaConjugacy.orbit_is_invariant_family a ((L2 _ _).2 ((L2 _ _).1 h).1).2.1 ((ThetaConjugacy.locus_mono (canonical_le_of_admissible a k.1 (bottom_generated_lie_le _)) p).trans k.2)

theorem closedness_statement (a : OptimalSubvarietyInputs) (t : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (domainCorr2 : embeddingDomainCorrespondence) : GrowthDataFromUniform := by
  intro n D μ₀ p g r B 𝔲 e M κ _ θ Γ lm gp
  have s0 := sound a t l1 lm
  obtain ⟨⟨-, hModelCond, -⟩, ⟨𝒯, hFinMod⟩, sep, -⟩ := lm
  beta_reduce
  generalize stateAt (MixedShimura2.co M) θ = Θ at s0 hFinMod sep ⊢
  obtain ⟨-, -, d3, hBottomCase⟩ := domainCorr2 n D.trivialValue2 μ₀ p g r B ⊥ (toBot e)
  have m : ∀ μ ∈ MixedShimura3.hermitianDomain2 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have hThetaEqvIff : ∀ μ ∈ MixedShimura3.hermitianDomain2 D μ₀, ∀ μ' ∈ MixedShimura3.hermitianDomain2 D μ₀, Siegel2.NonzeroScalarProportional (Θ (e.σ μ)) (Θ (e.σ μ')) ↔ Eqv D.trivialValue2 Γ μ μ' := fun μ u μ' v =>
    (sep _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).1
  have hImageEq : ∀ W ⊆ MixedShimura3.hermitianDomain2 D μ₀, hom_isSaturated (B.X r) Θ e.σ W = MixedDatum.levelOrbit M (e.σ '' W) := fun W s => Subset.antisymm
    (fun z ⟨u, x, v, q⟩ => MixedShimura3.orbit_hull_mono (singleton_subset_iff.2 (mem_image_of_mem _ v)) ((sep _ (m x (s v)) _ u).1 q)) (by
      rintro _ ⟨γ, u, δ, v, _, ⟨x, w, rfl⟩, rfl⟩
      obtain ⟨η, -, -, k, -⟩ := (t g r B).1 γ (MixedShimura2.fixes_low_of_mem_level_group a.l u) δ (LinearGroup.roundedWeight_le_scaled hModelCond v)
      have z := (k _ (m x (s w))).1
      exact ⟨z, x, w, (sep _ (m x (s w)) _ z).2 ⟨γ, u, δ, v, _, rfl, rfl⟩⟩)
  have ul : ∀ {W Z}, W ⊆ MixedShimura3.hermitianDomain2 D μ₀ → Siegel2.F.Closed2 (B.X r) (coordForm Θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → hom_isSaturated (B.X r) Θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (mem_closed_of_proportional c (m x (s u)) t q).2 (h x u)
  have sU : ∀ U, MixedShimura3.HasLocalProductExpansion.IsLieStableSubspace D.trivialValue2 U → (MixedShimura3.domain2 D.trivialValue2 μ₀ U).Nonempty → SpecialSet2 M ⊥ (hom_isSaturated (B.X r) Θ e.σ (MixedShimura3.domain2 D.trivialValue2 μ₀ U)) ∧
      hom_isSaturated (B.X r) Θ e.σ (MixedShimura2.hull2 (Eqv D.trivialValue2 Γ) (MixedShimura3.domain2 D.trivialValue2 μ₀ U)) = hom_isSaturated (B.X r) Θ e.σ (MixedShimura3.domain2 D.trivialValue2 μ₀ U) := fun U u ⟨μ, v⟩ =>
    have s : SpecialSet2 M ⊥ (hom_isSaturated (B.X r) Θ e.σ (MixedShimura3.domain2 D.trivialValue2 μ₀ U)) := ⟨_, _, (d3 U u.1 μ v).1, bottom_generated_lie_le _,
      (hImageEq (MixedShimura3.domain2 D.trivialValue2 μ₀ U) fun _ x => x.1).trans (congrArg (MixedDatum.levelOrbit M) (d3 U u.1 μ v).2.2.symm)⟩
    have c : MixedShimura2.hull2 (Eqv D.trivialValue2 Γ) (MixedShimura3.domain2 D.trivialValue2 μ₀ U) ⊆ MixedShimura3.hermitianDomain2 D μ₀ := fun x ⟨y, q, w⟩ => by
      obtain ⟨γ, i, rfl⟩ := eqv_bot_iff.1 w
      exact MixedShimura3.HasLocalProductExpansion.IsIntegralAutomorph.mem_hom_iff_intertwines (γ := γ) (gp.1.1 γ i) q.1
    ⟨s, Subset.antisymm (ul c (s0.1 _ s).1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (hThetaEqvIff _ q.1.1 _ (c v)).2 q.2⟩)
      (hom_isSaturated_mono fun x v => ⟨x, v, MixedShimura3.HasLocalProductExpansion.equiv_refl x⟩)⟩
  refine ⟨s0, ⟨m, fun μ u μ' v => (hThetaEqvIff μ u μ' v).trans eqv_bot_iff, ?_, fun Z z s => ?_⟩,
    fun c h => ⟨fun δ V v => by rw [hImageEq V (closed_subset_ambient (closed_of_index (D := D.trivialValue2) v))]; exact (h δ).1 V v, fun δ => (h δ).2⟩⟩
  · rintro _ ⟨U, u, u', v, rfl⟩
    rw [(sU U ⟨u, u'⟩ v).2]
    exact (sU U ⟨u, u'⟩ v).1
  · have := @MixedShimura3.HasLocalProductExpansion.countable_rat_submodule
    have c := s0.1 Z s
    obtain ⟨_, ⟨U, ⟨u, v, l⟩, rfl⟩, q⟩ := PureShimura2.PrimeFiltrationFamily.subset_member_of_countable_cover a.G.f.binaryTag hFinMod (𝒞 := (fun U => hom_isSaturated (B.X r) Θ e.σ (MixedShimura3.domain2 D.trivialValue2 μ₀ U)) ''
      {U | MixedShimura3.HasLocalProductExpansion.IsLieStableSubspace D.trivialValue2 U ∧ (MixedShimura3.domain2 D.trivialValue2 μ₀ U).Nonempty ∧ ∀ x ∈ MixedShimura3.domain2 D.trivialValue2 μ₀ U, e.σ x ∈ Z}) c ((to_countable _).image _)
      (forall_mem_image.2 fun U u => (s0.1 _ (sU U u.1 u.2.1).1).1) fun T i => by
        obtain ⟨j, x, v, q⟩ := z i
        replace i := (mem_closed_of_proportional c.1 (m x v) j q).1 i
        obtain ⟨l, y, h, -, rfl⟩ := s
        obtain ⟨l', w, -⟩ := ThetaConjugacy.exists_admissible_locus_in_saturation a t l1 hModelCond h i
        obtain ⟨U, u, u', k⟩ := hBottomCase l' x v w.1 (bottom_generated_lie_le _)
        have o := k.ge ⟨v, ((((l1 g r B).2 _ _).1 w.1).2 _).2 w.1⟩
        exact ⟨_, ⟨U, ⟨⟨u, u'⟩, ⟨x, o⟩, fun y z => w.2 (k.le z).2⟩, rfl⟩, j, x, o, q⟩
    exact ⟨_, ⟨U, u.1, u.2, v, rfl⟩, (q.antisymm (ul (W := MixedShimura3.domain2 D.trivialValue2 μ₀ U) (fun _ x => x.1) c.1 l)).trans (sU U u v).2.symm⟩
end ShimuraComponentBounds.FinitenessStatement
