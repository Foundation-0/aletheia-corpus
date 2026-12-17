/- Reading edition
Shows that bounded admissible Lie data and arithmetic translates meeting a compact set
form finite families, then combines these with continuity of coordinates to derive local
finiteness of translates.
-/

import P.Shimura.L.LieBlockProjectionsAndLocusDimensions
import P.PureShimura.P.ProductDatumBlockConstructions
import P.PureShimura.S.SymplecticLieAlgebraIntegralBasis
import P.MixedShimura.L.LieSubalgebraBoundAssembly

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.LocalUniformization
open Matrix PureShimura2 Filter Topology MixedShimura3.L
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} (a : OptimalSubvarietyInputs)
include a
section
open Siegel2 (CoordinateFamily SubFamily HasBoundedDuplicationModel intToRat IsReduced3)
open MixedShimura2
variable {K : Set (CoordinateFamily (g + r))} (s : K ⊆ siegelBlockMatrices g r) (k : IsCompact K)
include s k
theorem finite_bounded_admissible_lie (N : ℕ) : {𝔨 | SizeAtMost2 𝔨 N ∧ ∃ T ∈ K, IsAdmissibleExtension 𝔨 T}.Finite := by
  obtain ⟨c, G, c0, hG⟩ := (a.G.f.hTangentLift g).2.2.2.1 (tau2 '' K) (Set.image_subset_iff.2 fun T m => (s m).2)
    (k.image (continuous_id.matrix_submatrix _ _))
  obtain ⟨𝒩, f, h⟩ := (a.l.closureProp g r).2.1 c N c0
  refine k.induction_on (p := fun K => {𝔨 | SizeAtMost2 𝔨 N ∧ ∃ T ∈ K, IsAdmissibleExtension 𝔨 T}.Finite) (by simp)
    (fun _ _ u v => v.subset fun _ ⟨i, T, m, j⟩ => ⟨i, T, u m, j⟩)
    (fun _ _ u v => (u.union v).subset fun _ ⟨i, T, m, j⟩ => m.imp (fun m => ⟨i, T, m, j⟩) fun m => ⟨i, T, m, j⟩) fun T₀ m => ?_
  choose δ hδ hEventually35 using fun γ => ParabolicLieAlgebraBounds.exists_subfamily_eventually_isReducedMixedPoint a.G.f.hLTwo a.l.hML2 a.l.hOptimalInput a.l.hSymmetricInput γ (s m)
  refine ⟨_, (((G.eventually_all.2 fun γ _ => hEventually35 γ).filter_mono (nhdsWithin_mono _ s)).and self_mem_nhdsWithin),
    (G.finite_toSet.biUnion fun γ _ => f.biUnion (t := fun 𝔫 => {𝔨 | HasBoundedDuplicationModel (intToRat (δ γ).1) 𝔨 𝔫}) fun 𝔫 _ => Set.Subsingleton.finite
      fun 𝔨 h hSub h' => LieSubalgebra.ext _ _ fun A => (h A).trans (h' A).symm).subset fun 𝔨 ⟨i, T, ⟨u, v⟩, j⟩ => ?_⟩
  obtain ⟨γ, g1, g2⟩ := hG _ ⟨T, v, rfl⟩
  obtain ⟨𝔫, e⟩ := exists_conjugate_lie2 a.G (δ γ) 𝔨
  obtain ⟨t, -, t'⟩ := eq_zero_of_posDef_adjoint_trace a.G a.l (hδ γ) e
  exact Set.mem_biUnion g1 (Set.mem_biUnion ((h 𝔫 _ (u γ g1 c g2) (t N i)).1 ((t' T j.1).2.1 j)) e)
theorem finite_translates_meeting {𝔩 : Siegel2.Lie (g + r)} {T : CoordinateFamily (g + r)} (n : TorsionMatrixCompatibility 𝔩 T) :
    {Z | (∃ γ, FixesLowVectors γ ∧ Z = Siegel2.act2 γ.1 '' lieLocus 𝔩 T) ∧ (Z ∩ K).Nonempty}.Finite := by
  obtain ⟨hOrbitFirst, hOrbitSecond, -, hOrbitLast⟩ := a.l.orbitEquiv g r g r
  obtain ⟨𝔭, p, q⟩ := (a.l.hMatrixInput g r).2.1
  have m := (q T n.1).1.admissible_inf_normalizer a.l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  obtain ⟨𝔥, h⟩ := hOrbitLast _ 𝔩 _ m.2.1 le inf_le_right le_rfl
  obtain ⟨N, z⟩ := (a.l.closureProp _ _).1 𝔥
  have h' : ∀ X ∈ lieLocus 𝔩 T, IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal T X) := fun X u => (h _).2 ⟨T, X, rfl, m, m.mem_lie_domain_iff_admissible.1 (locus_mono le T u), u⟩
  refine ((finite_bounded_admissible_lie a (K := reindexedBlockDiagonal T '' K) (Set.image_subset_iff.2 fun X u => (hOrbitFirst T X).1.2 ⟨n.1, s u⟩) (k.image
    ((continuous_const.matrix_fromBlocks continuous_const continuous_const continuous_id).matrix_reindex _ _)) N).image
      fun 𝔪 => {X | IsAdmissibleExtension 𝔪 (reindexedBlockDiagonal T X)}).subset ?_
  rintro _ ⟨⟨γ, u, rfl⟩, X, v, v'⟩
  obtain ⟨δ, d, -, d'⟩ := hOrbitSecond 1 γ (fun _ => one_mulVec _) u
  simp only [arithmeticAction_one_apply] at d'
  obtain ⟨𝔪, e⟩ := exists_conjugate_lie2 a.G δ 𝔥
  obtain ⟨t, -, t'⟩ := eq_zero_of_posDef_adjoint_trace a.G a.l d e
  have w : ∀ X ∈ Siegel2.act2 γ.1 '' lieLocus 𝔩 T, IsAdmissibleExtension 𝔪 (reindexedBlockDiagonal T X) := Set.forall_mem_image.2 fun X u =>
    d' T n.1 X u.1 ▸ (t' _ (h' X u).1).2.1 (h' X u)
  refine ⟨𝔪, ⟨t N z, _, ⟨X, v', rfl⟩, w X v⟩, Set.ext fun X => ⟨fun u => ?_, w X⟩⟩
  have i := h' T (mem_own_lie_domain 𝔩 n.1)
  obtain ⟨Y, j, e⟩ := (t' _ i.1).2.2.1.ge (((t' _ i.1).2.1 i).mem_lie_domain_iff_admissible.2 u)
  obtain ⟨T₁, T₂, rfl, hTOneSpec, hTTwoSpec, hLastCond⟩ := (h _).1 (i.mem_lie_domain_iff_admissible.1 j)
  rw [d' _ hTOneSpec.1 _ hTTwoSpec.1] at e
  obtain ⟨rfl, -, -, rfl⟩ := fromBlocks_inj.1 ((reindex _ _).injective e)
  exact ⟨_, hLastCond, rfl⟩
end
open MixedDatum
theorem continuousOn_coordMap (B : MixedDatum g) : ContinuousOn B.flipFirstBlock (B.X r) := by
  obtain ⟨b, -, s⟩ := LinearGroup.ResidueSubspaceFamily.exists_basis_of_siegelModel B.sum_single_mul_eq
  obtain ⟨l, hl⟩ := (LinearGroup.ResidueSubspaceFamily.taggedConsistencyRows ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 s.toAuxVar2.basisCombination_injective)
  refine (LinearGroup.isChartPlace.concatLinear ℝ B.e).continuous_of_finiteDimensional.comp_continuousOn (.prodMk (.congr
    (((2 : ℝ)⁻¹ • l).continuous_of_finiteDimensional.comp_continuousOn ((a.G.f.hCoefficientNorm g).2.2.1.comp (f := fun z : B.P r => MixedShimura2.tau2 z.1)
      (continuous_fst.matrix_submatrix _ _).continuousOn fun z m => m.1.2)) fun z m => ?_) continuousOn_snd)
  simp [s.hcLe2 (MixedShimura2.tau2 z.1) m.1.2, ← LinearMap.comp_apply l, hl]

theorem local_finiteness_of_translates (y : LieAndAnalyticInputs) (t : frameTransportUnderBasisChange) : LocalFinitenessOfTranslates := fun g r B M l x _ n K s k => by
  have c := (continuousOn_coordMap a B).mono s
  refine ⟨((finite_translates_meeting a (K := Prod.fst '' K) (Set.image_subset_iff.2 fun z m => (s m).1) (k.image continuous_fst) n.1).image2
    (fun Z Z' => {z | z.1 ∈ Z ∧ B.flipFirstBlock z ∈ Z'}) ((y.localFinite _ _ _ n.2).1 _ (Set.image_subset_iff.2 fun z m => paired_point_mem_domain (s m))
      (k.image_of_continuousOn c))).subset ?_, ?_⟩
  · rintro _ ⟨⟨γ, u, δ, v, rfl⟩, z, w, w'⟩
    replace u := MixedShimura2.fixes_low_of_mem_level_group a.l u
    replace v := (((y.lv _ M).1 δ).1 v).1
    obtain ⟨η, e1, -, e2, -⟩ := (t g r B).1 γ u 1 (one_mem _)
    have i : ∀ (D : Datum2) γ, γ ∈ D.level2 1 ↔ PureShimura2.IsAut2 D.L D.y₀ γ := fun D γ => ((y.lv D 1).1 γ).trans (and_iff_left fun _ _ => one_dvd _)
    have hMulMem := (i _ _).1 (mul_mem ((i _ _).2 ((LinearGroup.isChartPlace.isAut_pair_iff B.levelPowerOperator_prod 1 δ).2 ⟨(i _ _).1 (one_mem _), v⟩)) ((i _ _).2 e1))
    have o : ∀ {n} (u : Vec2 n ℝ), act2 1 u = u := fun u => (congrArg (· *ᵥ u) PureShimura2.L.cast_integral_matrix_one).trans (one_mulVec u)
    have mu : ∀ γ δ (u : Vec2 B.E.n ℝ), act2 (γ * δ) u = act2 γ (act2 δ u) := fun γ δ u =>
      (congrArg (· *ᵥ u) (PureShimura2.L.cast_integral_matrix_mul γ δ)).trans (mulVec_mulVec _ _ _).symm
    have hFlipModularAct : ∀ z ∈ B.X r, B.flipFirstBlock (modularAction γ δ z) = act2 (LinearGroup.isChartPlace.pair2 B.e 1 δ * η) (B.flipFirstBlock z) := fun z m => by
      rw [mu, ← (e2 z m).2]
      exact ((LinearGroup.isChartPlace.action_pair_concat 1 δ _ _).trans (congrArg₂ _ (o _) (congrArg _ (o _)))).symm
    generalize LinearGroup.isChartPlace.pair2 B.e 1 δ * η = η at hMulMem hFlipModularAct
    have j : ∀ z ∈ modularAction γ δ '' pairedLocus l x, z.1 ∈ Siegel2.act2 γ.1 '' MixedShimura2.lieLocus l.1 x.1 ∧ B.flipFirstBlock z ∈ act2 η '' B.E.subspaceSlice l.2 (B.flipFirstBlock x) :=
      Set.forall_mem_image.2 fun z m => ⟨⟨_, m.1, rfl⟩, _, m.2, (hFlipModularAct z (mem_domain_of_paired_point m.1.1 m.2.1)).symm⟩
    refine ⟨_, ⟨⟨γ, u, rfl⟩, _, (j z w).1, z, w', rfl⟩, _, ⟨⟨η, hMulMem, rfl⟩, _, (j z w).2, z, w', rfl⟩,
      Set.ext fun z => ⟨fun ⟨⟨T, p, e⟩, q, p', e'⟩ => ?_, j z⟩⟩
    obtain ⟨b, m, f⟩ := v.2.ge ((B.levelPowerOperator_prod.2.1 _ _).1 (e'.subst (motive := (· ∈ B.E.X)) (hMulMem.2.le ⟨q, p'.1, rfl⟩))).2
    obtain rfl : modularAction γ δ (T, b) = z := Prod.ext e f
    replace e' := congrArg (act2 η⁻¹) (e'.trans (hFlipModularAct _ ⟨p.1, m⟩))
    rw [← mu, ← mu, inv_mul_cancel, o, o] at e'
    exact ⟨_, ⟨p, e' ▸ p'⟩, rfl⟩
  · convert (isClosed_closure.preimage continuous_fst (t := closure (MixedShimura2.lieLocus l.1 x.1))).inter
      ((c.sub (continuousOn_const (c := B.flipFirstBlock x))).preimage_isClosed_of_isClosed k.isClosed (project2 l.2).closed_of_finiteDimensional) using 1
    exact Set.ext fun z => ⟨fun u => ⟨subset_closure u.1.1, u.2, u.1.2.2⟩,
      fun u => ⟨⟨(a.l.hPartitionInput g r _ _ n.1).2.2.1 _ (s u.2.1).1 u.1, paired_point_mem_domain (s u.2.1), u.2.2⟩, u.2.1⟩⟩
end MixedShimura3.LocalUniformization
