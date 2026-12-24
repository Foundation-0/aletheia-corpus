/- Reading edition
Shows that two families attached to the zero subspace consist of subvarieties and provide
a least containing member for every subvariety of the ambient product.
-/

import P.SpecialSubvarieties.S.SymplecticGrowthComponentBounds
import P.Shimura.S.SliceGrowthReductionAssembly
import P.Shimura.A.ArithmeticSaturationOfAdmissibleLoci

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.OptimalSubvarietyBounds
open PureShimura2 MixedShimura3 MixedShimura3.MixedDatum MixedShimura3.LevelStructure4 Matrix
open Siegel2.F (coordForm)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : MixedDatum g} {κ : Type} [Fintype κ] {θ : Vec2 B.D.n ℝ → κ → ℂ}

theorem hyPolar : MixedShimura2.Special2.depth4 (⊥ : MixedShimura2.Sub r) := fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero
variable (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (t : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (h : RationalPeriodMap B r M θ)
include a y t l1 h
theorem auxiliary_special_closure_bot : Siegel2.F.hasSpecialClosure (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) (uniformAuxiliaryCoordinateData M ⊥) := by
  obtain ⟨𝒯, normExponent⟩ := h.mod
  have hPropPart := h.level2.2.1
  have hSubvariety2 : ∀ S, uniformAuxiliaryCoordinateData M ⊥ S → Siegel2.F.Subvariety2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) S := by
    rintro _ ⟨l, x, n, -, rfl⟩
    exact (h.alg l x n).1
  clear h
  refine ⟨hSubvariety2, fun W w => ?_⟩
  have hWSubset5 : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨x₁, h₁⟩ := w.2.1
  obtain ⟨𝔭, p1, p2⟩ := (a.l.hMatrixInput g r).2.1
  obtain ⟨_, ⟨⟨l, x, n, u, rfl⟩, hSetMem⟩, hMinimal⟩ := (a.G.f.hFieldInput _ _ _ _ _ normExponent).1.wf {S | uniformAuxiliaryCoordinateData M ⊥ S ∧ W ⊆ S}
    ⟨_, ⟨(𝔭, ⊤), x₁, ⟨(p2 _ (hWSubset5 h₁).1).1.left_combined_of_linear_input a.l, MixedShimura3.L.paired_point_mem_domain (hWSubset5 h₁), fun _ _ _ _ => trivial, fun _ _ => PureShimura2.L.mem_realSpan_top⟩,
      fun A h => (p1 A).2 (((l1 g r B).1 ⊥ hyPolar x₁ (hWSubset5 h₁)).2.1.1.2.1 A h), rfl⟩,
      fun v h => mem_orbit_hull ⟨(p2 _ (hWSubset5 h₁).1).2.1.ge (hWSubset5 h).1, MixedShimura3.L.paired_point_mem_domain (hWSubset5 h), PureShimura2.L.mem_realSpan_top⟩⟩ fun S h => (hSubvariety2 S h.1).1
  refine ⟨_, ⟨⟨l, x, n, u, rfl⟩, hSetMem⟩, ?_⟩
  rintro _ ⟨⟨k, z, n', u', rfl⟩, hZMem⟩
  have : Countable (SquareMatrix B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (IntGL B.D.n) := Units.val_injective.countable
  have : Countable (Siegel2.MatrixFamily (g + r) ℤ) := inferInstanceAs (Countable (Siegel2.SymplecticIndex (g + r) → Siegel2.SymplecticIndex (g + r) → ℤ))
  have : Countable (Siegel2.SubFamily (g + r)) := Subtype.countable
  have hLx := (((l1 g r B).2 l x).2 n).2.1
  have hKz := (((l1 g r B).2 k z).2 n').2.1
  have key : ∀ p : MixedShimura2.degree_closure_realization g r M × B.D.level2 M, (pairedLocus l x ∩ modularAction p.1.1 p.2.1 '' pairedLocus k z).Nonempty →
      uniformAuxiliaryCoordinateData M ⊥ (MixedDatum.levelOrbit M (pairedLocus l x ∩ modularAction p.1.1 p.2.1 '' pairedLocus k z)) := fun p ⟨v, h, h'⟩ => by
    obtain ⟨k', m, e, hNeighbor⟩ := exists_transported_lie a y t hPropPart p.1.2 p.2.2 n'
    obtain ⟨a1, a2, -⟩ := (((l1 g r B).2 l x).2 n).2.2.1 v h
    obtain ⟨hScaledLe, hTagCapacity, -⟩ := (((l1 g r B).2 k' _).2 m).2.2.1 v (e.le h')
    obtain ⟨c1, c2⟩ := MixedShimura3.L.inf_compatible_and_locus_inter a a1 hScaledLe
    exact ⟨_, v, c1, le_inf u (hNeighbor _ u'), by rw [c2, a2, hTagCapacity, e]⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, c⟩ := PureShimura2.PrimeFiltrationFamily.subset_member_of_countable_cover a.G.f.binaryTag normExponent w ((Set.to_countable
    {p : MixedShimura2.degree_closure_realization g r M × B.D.level2 M | (pairedLocus l x ∩ modularAction p.1.1 p.2.1 '' pairedLocus k z).Nonempty}).image
      fun p => MixedDatum.levelOrbit M (pairedLocus l x ∩ modularAction p.1.1 p.2.1 '' pairedLocus k z)) (by rintro _ ⟨p, hp, rfl⟩; exact (hSubvariety2 _ (key p hp)).1) fun v hvMem => by
    obtain ⟨p, hp, o, o'⟩ := exists_mutual_orbit_mem a hLx (hSetMem hvMem)
    obtain ⟨γ, h1, δ, h2, q, hq, e⟩ := orbit_is_invariant_family a hKz (orbit_hull_mono (Set.singleton_subset_iff.2 (hZMem hvMem)) o)
    have m : p ∈ pairedLocus l x ∩ modularAction γ δ '' pairedLocus k z := ⟨hp, q, hq, e.symm⟩
    exact ⟨_, ⟨(⟨γ, h1⟩, ⟨δ, h2⟩), ⟨p, m⟩, rfl⟩, orbit_hull_mono (Set.singleton_subset_iff.2 m) o'⟩
  refine Set.Subset.trans (hMinimal ⟨key p hp, c⟩ (orbit_hull_mono Set.inter_subset_left)) ((orbit_hull_mono ?_).trans (orbit_is_invariant_family a hKz))
  rintro _ ⟨-, q, hq, rfl⟩
  exact ⟨_, p.1.2, _, p.2.2, q, hq, rfl⟩
omit y in
theorem top : Siegel2.F.Subvariety2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) (B.X r) := by
  obtain ⟨𝔭, -, q⟩ := (a.l.hMatrixInput g r).2.1
  obtain ⟨τ, hτ⟩ := (a.G.f.hCoefficientNorm g).2.2.2
  have m : (_, B.D.y₀) ∈ B.X r := ⟨((a.l.hSymmetricInput g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
  have A : ∀ p ∈ B.X r, IsAdmissibleExtension (𝔭, ⊤) p := fun p u => ⟨(q p.1 u.1).1, MixedShimura3.L.paired_point_mem_domain u, fun _ _ _ _ => trivial, PureShimura2.L.mem_realSpan_top⟩
  obtain ⟨n, e⟩ := ((l1 g r B).2 _ _).1 (A _ m)
  have s := (h.alg _ _ n).1
  obtain ⟨T, -, c⟩ := s.1
  rwa [Set.Subset.antisymm (fun _ u => (c.le u).1) fun p u => mem_orbit_hull (M := M) ((e p).2 (A p u))] at s
omit y in
theorem special_closure_bot : Siegel2.F.hasSpecialClosure (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) (SpecialSet2 M ⊥) := by
  obtain ⟨𝒯, normExponent⟩ := h.mod
  obtain ⟨L1, L2⟩ := l1 g r B
  have hSubvariety2 : ∀ S, SpecialSet2 M ⊥ S → Siegel2.F.Subvariety2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) S := by
    rintro _ ⟨l, x, n, -, rfl⟩
    exact (h.alg l x ((L2 _ _).1 n).1).1
  refine ⟨hSubvariety2, fun W w => ?_⟩
  have hWSubset5 : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  have hBaseMem : ∀ p ∈ W, SpecialSet2 M ⊥ (toFamily2 M ⊥ p) := fun p m => ⟨_, p, (L1 ⊥ hyPolar p (hWSubset5 m)).1, le_sup_right, rfl⟩
  have cs : ∀ (E : Type) [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E] [Countable E], Countable (Submodule ℚ E) := fun E _ _ _ _ =>
    Function.Surjective.countable (f := fun s : Finset E => Submodule.span ℚ (s : Set E)) IsNoetherian.noetherian
  have : Countable (Siegel2.MatrixFamily (g + r) ℚ) := inferInstanceAs (Countable (Siegel2.SymplecticIndex (g + r) → Siegel2.SymplecticIndex (g + r) → ℚ))
  have := cs (Siegel2.MatrixFamily (g + r) ℚ)
  have : Countable (Siegel2.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := cs (Vec2 B.E.n ℚ)
  have : Countable (B.L r) := inferInstanceAs (Countable (Siegel2.Lie (g + r) × Submodule ℚ (Vec2 B.E.n ℚ)))
  obtain ⟨_, ⟨p, m, rfl⟩, c⟩ := PureShimura2.PrimeFiltrationFamily.subset_member_of_countable_cover a.G.f.binaryTag normExponent w (𝒞 := toFamily2 M ⊥ '' W) ((Set.countable_range
    fun l : B.L r => MixedDatum.levelOrbit M {z | IsAdmissibleExtension l z}).mono (Set.forall_mem_image.2 fun p m =>
      Set.mem_range.2 ⟨specialHull ⊥ p, congrArg (MixedDatum.levelOrbit M) (Set.ext ((L2 _ _).1 (L1 ⊥ hyPolar p (hWSubset5 m)).1).2).symm⟩)) (Set.forall_mem_image.2 fun p m => (hSubvariety2 _ (hBaseMem p m)).1)
    fun p m => ⟨_, ⟨p, m, rfl⟩, mem_orbit_hull ((L2 _ _).2 ((L2 _ _).1 (L1 ⊥ hyPolar p (hWSubset5 m)).1).1).1⟩
  refine ⟨_, ⟨hBaseMem p m, c⟩, ?_⟩
  rintro _ ⟨⟨l, q, k, u, rfl⟩, s⟩
  obtain ⟨l', i, j⟩ := ThetaConjugacy.exists_admissible_locus_in_saturation a t l1 h.level2.2.1 k (s m)
  exact ThetaConjugacy.orbit_is_invariant_family a ((L2 _ _).2 ((L2 _ _).1 k).1).2.1 ((ThetaConjugacy.locus_mono (canonical_le_of_admissible a i.1 (j ⊥ u)) p).trans i.2)
end ShimuraComponentBounds.OptimalSubvarietyBounds
