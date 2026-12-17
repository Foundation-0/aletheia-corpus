/- Reading edition
Proves countability of orbits, symmetry and transitivity of orbit membership, and that the
trivial Lie slice through a point is the minimal special set containing it.
-/

import P.SpecialSubvarieties.P.ProductEmbeddingsAndPeriodMaps
import P.MixedShimura.A.AlgebraicClosureAndBoundedPolynomials
import P.SpecialPoints.F.FinitePowersOfPeriodDomains
import P.Shimura.M.ModularActionOrbitBasics
import P.Shimura.L.LieBlockProjectionsAndLocusDimensions
import P.PureShimura.C.CountableClosedCoversOfSubvarieties
import P.MixedShimura.C.ComplexStructuresOnMixedPeriods
import P.MixedShimura.P.ProductsStayInSiegelDomain

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.B
open PureShimura2 hiding orbitSet
open MixedShimura3 MixedShimura3.MixedDatum Function
open Siegel2.F (coordForm)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r j M M' : ℕ} {B : MixedDatum g} {κ κ' : Type} [Fintype κ] [Fintype κ'] {θ : Vec2 B.D.n ℝ → κ → ℂ} {l : B.L r} {x z w : B.P r}

theorem countable_submodule2 (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Surjective.countable (show Surjective fun s : Finset V => Submodule.span ℚ (s : Set V) from fun U => IsNoetherian.noetherian U)
theorem countable_lieLattice : Countable (B.L r) :=
  have : Countable (Siegel2.MatrixFamily (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := countable_submodule2 (Siegel2.MatrixFamily (g + r) ℚ)
  have : Countable (Siegel2.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := countable_submodule2 (Vec2 B.E.n ℚ)
  inferInstance
theorem orbit_singleton_countable2 (x : B.P r) : (levelOrbit M {x}).Countable := by
  have : Countable (SquareMatrix B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (IntGL B.D.n) := Units.val_injective.countable
  have : Countable (Siegel2.MatrixFamily (g + r) ℤ) := inferInstanceAs (Countable (Siegel2.SymplecticIndex (g + r) → Siegel2.SymplecticIndex (g + r) → ℤ))
  have : Countable (Siegel2.SubFamily (g + r)) := Subtype.countable
  refine (Set.countable_range fun c : Siegel2.SubFamily (g + r) × IntGL B.D.n => modularAction c.1 c.2 x).mono ?_
  rintro _ ⟨γ, -, δ, -, _, rfl, rfl⟩
  exact ⟨(γ, δ), rfl⟩
theorem hyPolar : MixedShimura2.Special2.depth4 (⊥ : MixedShimura2.Sub r) := fun _ u => (Submodule.mem_bot ℚ).1 u ▸ Matrix.isSymm_zero
theorem bot_le_lie (𝔩 : Siegel2.Lie (g + r)) : MixedShimura2.modular_uniform_below_budget g ⊥ ≤ 𝔩 :=
  LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h])
open LinearGroup.isChartPlace PureShimuraBounds2.U in
theorem exists_product_congruence_element (lv : F.CanonicalHeights2) (D : Datum2) : ∀ j (E : Datum2) (e : Fin j × Fin D.n ≃ Fin E.n), PeriodDomainPowers.PowerOfTwoConstraints e → ∀ δ : Fin j → IntGL D.n,
    (∀ i, δ i ∈ D.level2 3) → ∃ η ∈ E.level2 3, ∀ p, act2 η (PeriodDomainPowers.shiftedVertexProduct e p) = PeriodDomainPowers.shiftedVertexProduct e fun i => act2 (δ i) (p i)
  | 0, _, e, _, _, _ => ⟨1, one_mem _, fun _ => funext fun k => (e.symm k).1.elim0⟩
  | j + 1, E', e', h', δ, m => by
    obtain ⟨E, e, h⟩ := PeriodDomainPowers.scale2 D j
    obtain ⟨η, u, v⟩ := exists_product_congruence_element lv D j E e h (Fin.tail δ) fun _ => m _
    refine ⟨_, (mem_congruence_product_iff (h.levelPowerOperator_prod.2 h') lv dvd_rfl _).2 ⟨_, m 0, η, u, rfl⟩, fun p => ?_⟩
    rw [PeriodDomainPowers.flatten_eq_append_head_tail e, PeriodDomainPowers.flatten_eq_append_head_tail e, action_pair_concat, v]; rfl

variable (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (t : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms)
include a
theorem exists_product_lowFixing_element : ∀ j (γ : Fin j → Siegel2.SubFamily (g + r)), (∀ i, MixedShimura2.FixesLowVectors (γ i)) → ∃ η : Siegel2.SubFamily (g * j + r * j), MixedShimura2.FixesLowVectors η ∧
    ∀ p, (∀ i, p i ∈ MixedShimura2.siegelBlockMatrices g r) → Siegel2.act2 η.1 (MixedShimura2.periodMatrix3.shiftedVertexProduct j p) = MixedShimura2.periodMatrix3.shiftedVertexProduct j fun i => Siegel2.act2 (γ i).1 (p i)
  | 0, _, _ => ⟨1, MixedShimura2.fixes_low_of_mem_level_group (M := 1) a.l (one_mem _), fun _ _ => Matrix.ext fun i => i.elim0⟩
  | j + 1, γ, m => by
    obtain ⟨η, u, v⟩ := exists_product_lowFixing_element j (Fin.init γ) fun _ => m _
    obtain ⟨δ, s, -, q⟩ := (a.l.orbitEquiv (g * j) (r * j) g r).2.1 η _ u (m (Fin.last j))
    exact ⟨δ, s, fun p h => (q _ (MixedShimura2.periodMatrix3.iterProduct_mem_domain j (Fin.init p) fun _ => h _) _ (h _)).trans
      (congrArg (MixedShimura2.reindexedBlockDiagonal · _) (v _ fun _ => h _))⟩
theorem orbit_mem_symm (h : x ∈ B.X r) (u : z ∈ levelOrbit M {x}) : x ∈ levelOrbit M {z} := by
  obtain ⟨_, rfl, v, -⟩ := exists_mutual_orbit_mem a (Set.singleton_subset_iff.2 h) u
  exact v
theorem orbit_mem_trans {W} (h : W ⊆ B.X r) (u : z ∈ levelOrbit M W) (v : w ∈ levelOrbit M {z}) : w ∈ levelOrbit M W :=
  orbit_is_invariant_family a h (orbit_hull_mono (Set.singleton_subset_iff.2 u) v)
theorem trivial_slice_eq_singleton (h : x ∈ B.X r) : pairedLocus (MixedShimura2.modular_uniform_below_budget g ⊥, ⊥) x = {x} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨MixedShimura2.mem_own_lie_domain _ h.1, L.paired_point_mem_domain h, by simp⟩, fun z u => Prod.ext ?_ ?_⟩
  · refine MixedShimura2.LocalUniformization.eq_of_graph_eq (a.l.hMFourth g r _ u.1.1).1 (a.l.hMFourth g r _ h.1).1 (sub_eq_zero.1 ((Submodule.span_le (p := ⊥)).2 ?_ u.1.2))
    rintro _ ⟨A, v, rfl⟩
    rw [(LieSubalgebra.mem_bot A).1 (bot_le_lie ⊥ v)]
    exact Matrix.map_zero _ Rat.cast_zero
  · exact (L.paired_vector_comp_right _ _).symm.trans ((congrArg (· ∘ (B.e ∘ Sum.inr)) (sub_eq_zero.1 (L.real_span_bot.le u.2.2))).trans (L.paired_vector_comp_right _ _))
include l1
omit a in
theorem admissible_bot_span (h : x ∈ B.X r) : IsAdmissibleExtension (specialHull ⊥ x) x := ((l1 g r B).1 ⊥ hyPolar x h).1
omit a in
theorem admissible_slice_properties (h : IsAdmissibleExtension l x) : TorsionMatrixCompatibility l x ∧ x ∈ pairedLocus l x ∧ pairedLocus l x ⊆ B.X r ∧ pairedLocus l x = {z | IsAdmissibleExtension l z} :=
  have u := ((l1 g r B).2 l x).1 h
  have v := ((l1 g r B).2 l x).2 u.1
  ⟨u.1, v.1, v.2.1, Set.ext u.2⟩
theorem bot_slice_subset_slice (h : IsAdmissibleExtension l x) : pairedLocus (specialHull ⊥ x) x ⊆ pairedLocus l x := fun _ u =>
  have s := canonical_le_of_admissible a h (bot_le_lie _)
  ⟨⟨u.1.1, MixedShimura2.complex_lie_span_mono s.1 u.1.2⟩, L.locus_mono s.2 u.2⟩
variable (L : RationalPeriodMap B r M θ)
include L
theorem orbit_subvariety_dim_zero (h : x ∈ B.X r) : Siegel2.F.Subvariety2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) (levelOrbit M {x}) ∧
    Siegel2.F.dim (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) (levelOrbit M {x}) = 0 := by
  obtain ⟨-, n, e, -⟩ := (l1 g r B).1 ⊥ hyPolar x h
  have := L.alg _ _ n
  rwa [trivial_slice_eq_singleton a h, e, finrank_bot] at this
theorem mem_X_of_mem_contraction (h : x ∈ B.X r) (u : z ∈ levelOrbit M {x}) : z ∈ B.X r := MixedShimura2.ProjectiveTransfer.closed_subset_ambient (orbit_subvariety_dim_zero a l1 L h).1.1 u
theorem hom_isSaturated {W} (c : Siegel2.F.Closed2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) W) (h : x ∈ W) (u : z ∈ levelOrbit M {x}) : z ∈ W := by
  obtain ⟨T, s, rfl⟩ := c
  have m := mem_X_of_mem_contraction a l1 L h.1 u
  exact ⟨m, fun f v => (MixedShimura2.eq_zero_iff_of_proportional (s v) ((L.sep x h.1 z m).2 u)).2 (h.2 f v)⟩
theorem exists_point_slice_containing {W P} (s : Siegel2.F.Subvariety2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) W) (h : P ⊆ B.X r) (c : W ⊆ levelOrbit M P) :
    ∃ z ∈ P, W ⊆ toFamily2 M ⊥ z := by
  obtain ⟨𝒯, hModel⟩ := L.mod
  have := countable_lieLattice (B := B) (r := r)
  obtain ⟨_, ⟨z, u, rfl⟩, v⟩ := PrimeFiltrationFamily.subset_member_of_countable_cover a.G.f.binaryTag hModel (𝒞 := toFamily2 M ⊥ '' P) s
    ((Set.countable_range fun l : B.L r => levelOrbit M {z | IsAdmissibleExtension l z}).mono (by
      rintro _ ⟨z, u, rfl⟩
      exact ⟨_, congrArg _ (admissible_slice_properties l1 (admissible_bot_span l1 (h u))).2.2.2.symm⟩))
    (by rintro _ ⟨z, u, rfl⟩; exact (L.alg _ _ (admissible_slice_properties l1 (admissible_bot_span l1 (h u))).1).1.1) fun w m => by
      obtain ⟨z, u, -, v⟩ := exists_mutual_orbit_mem a h (c m)
      exact ⟨_, ⟨z, u, rfl⟩, orbit_hull_mono (Set.singleton_subset_iff.2 (admissible_slice_properties l1 (admissible_bot_span l1 (h u))).2.1) v⟩
  exact ⟨z, u, v⟩
include y t
theorem isLeast_special_containing (h : x ∈ B.X r) : IsLeast {S | SpecialSet2 M ⊥ S ∧ x ∈ S} (toFamily2 M ⊥ x) := by
  refine ⟨⟨⟨_, _, admissible_bot_span l1 h, bot_le_lie _, rfl⟩, mem_orbit_hull (admissible_slice_properties l1 (admissible_bot_span l1 h)).2.1⟩, ?_⟩
  rintro _ ⟨⟨l, z, o, -, rfl⟩, γ, u, δ, v, w, m, rfl⟩
  obtain ⟨-, -, s, e⟩ := admissible_slice_properties l1 o
  refine (orbit_hull_mono fun p q => ?_).trans (orbit_is_invariant_family a s)
  obtain ⟨p', q', rfl⟩ := (modular_action_preserves_canonical t l1 hyPolar (MixedShimura2.fixes_low_of_mem_level_group a.l u) (roundedWeight_le_scaled y.lv _ L.level2.2.1 v) (s m)).2.1.ge q
  exact ⟨γ, u, δ, v, p', e.ge ((admissible_slice_properties l1 (e.le m)).2.2.2.le (bot_slice_subset_slice a l1 (e.le m) q')), rfl⟩
end ShimuraComponentBounds.B
