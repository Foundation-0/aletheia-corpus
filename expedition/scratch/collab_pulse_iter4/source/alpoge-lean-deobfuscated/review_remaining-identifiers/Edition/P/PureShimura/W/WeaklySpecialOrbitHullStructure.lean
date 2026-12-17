/- Reading edition
Develops defect and dimension properties of optimal subvarieties and the orbit hulls of
weakly special sets under an arithmetic group, relating special subvarieties to admissible
Lie subalgebras.
-/

import P.PureShimura.W.WeaklySpecialStrataAndDefect
import P.PureShimura.A.ArithmeticSaturationUnderSubgroups
import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BoundedEquationFamily
open Matrix Set PureShimura2.HasLocalProductExpansion
open Siegel4.FiniteIndexZilberPink (closed_iff2 subset_of_closed3 GeneralPosition2)
open Siegel2.F (coordForm NoetherianClosedSystem hasSpecialClosure)

structure Environment : Prop where
  n1 : Siegel2.F.hNPos4
  k1_2 : Siegel2.F.AdjointPairs
  k2 : Siegel2.F.OperatorAnticommutators
  tensor2 : Siegel2.F.ModelDimensionFormula
  hLower8 : Siegel2.F.ProductExpansionNormBounds
  p2 : Siegel2.F.BinaryPolynomial2
  hStep16 : Siegel2.F.hErrorNonneg2
  hLocal47 : Siegel2.F.hProductNonneg2
  unramified : Siegel2.F.hRate2
  tr : Siegel2.F.HasPairedFlagTransfer
  hTrans9 : Siegel2.F.domainAutomorphismProperties
  a2 : Siegel2.F.GaloisTransitivity
  lv : F.CanonicalHeights2
  overflow_le_bucket_capacity : F.SpecialLieStructure
  energyBounds : F.SubvarietyBasicProperties
  hComp28 : F.MinimalLieDomainProperties
  hBlock5 : F.BlockLieProducts
  map_arithmeticAction2 : F.LieDomainTransportByIsomorphism
  base19 : F.SpecialPointCountabilityAndDensity
  t0 : F.LevelThreeSpecialSetDescription
  ch : N.BoundedFrobeniusPrime
  hDistLe6 : ThetaBaseExistence
  al : ThetaAlgebraicityFromTorsion
  algRoot : CharacterizationStatement
  re : AdaptedPolynomialBasis
  aux6 : QuadraticProjectionBound
  spec : LevelThreeSpecialSetSpec
  finiteIndex : ComponentBoundsTransfer
  ho : HolomorphicFunctionAxioms
  hOrderAux : AutomorphicClosedSetCriterion
  fr : LocalStructureStatement
  coordForm : AnalyticFrameCoordinates
  sp : HomogeneousHeightComparison
  nu : NumericalBounds
  core10 : LinearGroup.ProductClosedSetsViaThetaProducts
  blocks2 : LinearGroup.BlockStatementFamily
  exists_iterated_contraction : LinearGroup.BoundedSymplecticDiagonalization

section
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {SpecialSet2 : Set A → Prop} {V W S : Set A} (n1 : Siegel2.F.hNPos4) (n : NoetherianClosedSystem X 𝓕)
theorem defect_le_dim_sub2 (s : SpecialSet2 S) (l : W ⊆ S) : Siegel2.F.sectionMassDefect X 𝓕 SpecialSet2 W ≤ Siegel2.F.dim X 𝓕 S - Siegel2.F.dim X 𝓕 W :=
  sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (Exists.intro S ⟨s, l, rfl⟩))) _
include n1 n
theorem dim_mono10 (l : W ⊆ V) : Siegel2.F.dim X 𝓕 W ≤ Siegel2.F.dim X 𝓕 V := (n1 _ _ _ n).2.2.2.1 _ _ l
theorem eq_of_subset_dim_le (a : Siegel2.F.Subvariety2 X 𝓕 W) (b : Siegel2.F.Subvariety2 X 𝓕 V) (l : W ⊆ V) (d : Siegel2.F.dim X 𝓕 V ≤ Siegel2.F.dim X 𝓕 W) :
    W = V := by_contra fun z => d.not_gt (((n1 _ _ _ n).2.2.2.2 W a).2 V b (l.ssubset_of_ne z))
theorem massDefect_eq_dim_sub (h : IsLeast {S | SpecialSet2 S ∧ W ⊆ S} S) : Siegel2.F.sectionMassDefect X 𝓕 SpecialSet2 W = Siegel2.F.dim X 𝓕 S - Siegel2.F.dim X 𝓕 W :=
  congrArg (fun m : ℕ => (m : ℤ) - _) (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, fun _ ⟨_, a, b, e⟩ => e ▸ dim_mono10 n1 n (h.2 ⟨a, b⟩)⟩)
theorem exists_optimal_superset_le_defect (w : Siegel2.F.Subvariety2 X 𝓕 W) (l : W ⊆ V) :
    ∃ Y, Siegel2.F.Optimal2 X 𝓕 SpecialSet2 V Y ∧ W ⊆ Y ∧ Siegel2.F.sectionMassDefect X 𝓕 SpecialSet2 Y ≤ Siegel2.F.sectionMassDefect X 𝓕 SpecialSet2 W := by
  obtain ⟨Y, ⟨a, b, c, d⟩, e⟩ := Nat.sSup_mem (s := Siegel2.F.dim X 𝓕 '' {Y | Siegel2.F.Subvariety2 X 𝓕 Y ∧ Y ⊆ V ∧ W ⊆ Y ∧
    Siegel2.F.sectionMassDefect X 𝓕 SpecialSet2 Y ≤ Siegel2.F.sectionMassDefect X 𝓕 SpecialSet2 W}) ⟨_, W, ⟨w, l, subset_rfl, le_rfl⟩, rfl⟩
    ⟨_, forall_mem_image.2 fun Y y => dim_mono10 n1 n y.2.1⟩
  refine ⟨Y, ⟨a, b, fun Z z u v => d.trans_lt (not_le.1 fun t => ?_)⟩, c, d⟩
  exact (((n1 _ _ _ n).2.2.2.2 Y a).2 Z z u).not_ge (e ▸ le_csSup ⟨_, forall_mem_image.2 fun Y y => dim_mono10 n1 n y.2.1⟩
    ⟨Z, ⟨z, v, c.trans u.1, t⟩, rfl⟩)
theorem exists_closed_avoiding (v : Siegel2.F.Subvariety2 X 𝓕 V) (f : {W | Siegel2.F.Optimal2 X 𝓕 SpecialSet2 V W}.Finite) : ∃ Z, Siegel2.F.Closed2 X 𝓕 Z ∧ ¬ V ⊆ Z ∧
    ∀ W, Siegel2.F.Subvariety2 X 𝓕 W → W ⊆ V → ¬ W ⊆ Z → Siegel2.F.sectionMassDefect X 𝓕 SpecialSet2 V ≤ Siegel2.F.sectionMassDefect X 𝓕 SpecialSet2 W := by
  obtain ⟨a, b⟩ := (n1 _ _ _ n).2.2.1 _ (f.inter_of_left {W | W ≠ V}) fun _ u => u.1.1.1
  refine ⟨_, a, fun u => ?_, fun W w l z => ?_⟩
  · obtain ⟨Y, y, u⟩ := b V v u
    exact y.2 (y.1.2.1.antisymm u)
  · obtain ⟨Y, y, c, d⟩ := exists_optimal_superset_le_defect n1 n (SpecialSet2 := SpecialSet2) w l
    exact (by_contra fun t => z (subset_sUnion_of_subset _ _ c ⟨y, t⟩) : Y = V) ▸ d
end

structure OrbitClosureModel (D : Datum2) (Γ : Subgroup (IntGL D.n)) (𝓕 : Set (Vec2 D.n ℝ → ℂ)) : Prop where
  ar : IsArithmeticSubgroup D.L D.y₀ Γ
  g1 : Γ ≤ D.level2 1
  e : Closed2 D.L D.y₀ Γ = Siegel2.F.Closed2 D.X 𝓕
  cl : ∀ W, Siegel2.F.Closed2 D.X 𝓕 W ↔ Siegel2.F.Closed2 D.X D.polynomialGrowthFunctions W ∧ orbitSet Γ W = W
  n : NoetherianClosedSystem D.X 𝓕
  gen : GeneralPosition2 D.X 𝓕
  hFiberDim : ∀ U y, D.TorsionMatrixCompatibility U y → Siegel2.F.Subvariety2 D.X 𝓕 (orbitSet Γ (D.subspaceSlice U y)) ∧ Siegel2.F.dim D.X 𝓕 (orbitSet Γ (D.subspaceSlice U y)) = D.hFinMod U y

variable {D : Datum2} {Γ : Subgroup (IntGL D.n)} {𝓕 𝓕' : Set (Vec2 D.n ℝ → ℂ)} {V W S : Set (Vec2 D.n ℝ)} {p : Vec2 D.n ℝ} {U : RationalSubspace D.n}
theorem OrbitClosureModel.congr (h : OrbitClosureModel D Γ 𝓕) (c : ∀ W, Siegel2.F.Closed2 D.X 𝓕' W ↔ Siegel2.F.Closed2 D.X D.polynomialGrowthFunctions W ∧ orbitSet Γ W = W) : OrbitClosureModel D Γ 𝓕' := by
  have e : Siegel2.F.Closed2 D.X 𝓕 = Siegel2.F.Closed2 D.X 𝓕' := funext fun W => propext ((h.cl W).trans (c W).symm)
  obtain ⟨a, b, d, -, ⟨n1, hN1Spec, sampleDegrees, hSampleSpec⟩, g, l⟩ := h
  unfold Siegel2.F.chains2 Siegel2.F.Subvariety2 at hSampleSpec
  unfold GeneralPosition2 Siegel2.F.Subvariety2 at g
  unfold Siegel2.F.dim Siegel2.F.chains2 Siegel2.F.Subvariety2 at l
  rw [e] at d n1 hN1Spec sampleDegrees hSampleSpec g l
  exact ⟨a, b, d, c, ⟨n1, hN1Spec, sampleDegrees, hSampleSpec⟩, g, l⟩
theorem grading_rep (v : Environment) (ar : IsArithmeticSubgroup D.L D.y₀ Γ) : OrbitClosureModel D Γ (adjugateTracePairing D Γ) := by
  obtain ⟨r, θ, 𝒯, B⟩ := v.hDistLe6 D 3 three_pos dvd_rfl
  obtain ⟨Λ, g1, hRoutingCountLe, le, hIndexAux, nm, c, c', n0, n, gen, sp, e⟩ := exists_auxiliaryLevel v.n1 v.tensor2 v.p2 v.lv v.algRoot v.finiteIndex v.ho v.hOrderAux v.coordForm v.sp B ar
  refine ⟨ar, g1, e, (v.hOrderAux D Γ g1).2.1, ⟨(c'.cl _).2 ⟨n.empty, Siegel4.FiniteIndexZilberPink.saturate_empty⟩, fun Y Z y z => (c'.cl _).2
    ⟨n.union _ _ ((c'.cl _).1 y).1 ((c'.cl _).1 z).1, by rw [Siegel4.FiniteIndexZilberPink.saturate_union, ((c'.cl _).1 y).2, ((c'.cl _).1 z).2]⟩,
    fun 𝒞 a b => n.wf 𝒞 a fun Y y => ((c'.cl _).1 (b Y y)).1, ?_⟩, fun V w 𝒵 a b u => ?_, fun U y u => ?_⟩
  · rw [Siegel4.FiniteIndexZilberPink.chains_eq_of_saturated c'.cl v.n1 n c'.act c'.finite_top (Siegel4.FiniteIndexZilberPink.saturate_subset c'.act subset_rfl)]
    exact n.bdd
  · obtain ⟨Y, y, rfl⟩ := Siegel4.FiniteIndexZilberPink.exists_preimage_optimal c'.cl v.n1 n c'.act c'.finite_top w
    obtain ⟨Z, z, l⟩ := gen Y y 𝒵 a (fun Z z => ((c'.cl _).1 (b Z z)).1)
      ((Siegel4.FiniteIndexZilberPink.subset_saturate c'.act (subset_of_closed3 y.1)).trans u)
    exact ⟨Z, z, (Siegel4.FiniteIndexZilberPink.saturate_mono l).trans ((c'.cl _).1 (b Z z)).2.le⟩
  · have a := c'.sub2 (sp U y u)
    have b := Siegel4.FiniteIndexZilberPink.dim_saturation c'.cl v.n1 n c'.act c'.finite_top (sp U y u)
    rw [← Siegel4.FiniteIndexZilberPink.dim_saturation c.cl v.n1 n c.act c.finite_top (sp U y u), saturation_eq_orbitSet, saturation_eq_orbitSet, orbit_is_invariant_family le, orbit_is_invariant_family hIndexAux,
      (v.al D 3 _ θ 𝒯 three_pos dvd_rfl B U y u).2] at b
    rw [saturation_eq_orbitSet, orbit_is_invariant_family le] at a
    exact ⟨a, b⟩
theorem admissible_of_index (lv : F.CanonicalHeights2) (f : IntegralOverCoordinates D 1 Γ) : IsArithmeticSubgroup D.L D.y₀ Γ := by
  have := f.2
  refine ⟨fun _ g => isAut_unipotent_real lv (f.1 g), _, finite_range fun a : D.level2 1 ⧸ Γ.subgroupOf (D.level2 1) => a.out.1, fun γ g => ?_⟩
  obtain ⟨ρ, e⟩ := QuotientGroup.mk_out_eq_mul (Γ.subgroupOf (D.level2 1)) ⟨γ, mem_level_one_of_isAut lv g⟩
  exact ⟨_, ⟨_, congrArg Subtype.val e⟩, by simpa using Γ.inv_mem ρ.2⟩
theorem orbitClosureModel_principal (v : Environment) {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) : OrbitClosureModel D (D.level2 3) (coordForm θ) :=
  (grading_rep v (admissible_of_index v.lv ((v.finiteIndex D).1 3 three_pos))).congr (v.algRoot D 3 _ θ 𝒯 three_pos dvd_rfl B)

instance : Countable (RationalSubspace D.n) := Function.Surjective.countable
  (f := fun s : Finset (Vec2 D.n ℚ) => Submodule.span ℚ (s : Set (Vec2 D.n ℚ))) fun U => IsNoetherian.noetherian U
theorem orbitClosure_mono (l : W ⊆ V) : orbitSet Γ W ⊆ orbitSet Γ V := fun _ ⟨γ, g, x, u, e⟩ => ⟨γ, g, x, l u, e⟩
theorem orbitClosure_image_eq {γ} (g : γ ∈ Γ) (W : Set (Vec2 D.n ℝ)) : orbitSet Γ (act2 γ '' W) = orbitSet Γ W := Subset.antisymm
  (by rintro _ ⟨δ, d, _, ⟨x, u, rfl⟩, rfl⟩; exact ⟨_, mul_mem d g, x, u, (arithmeticAction_mul_apply _ _ x).symm⟩)
  (by rintro _ ⟨δ, d, x, u, rfl⟩; exact ⟨_, mul_mem d (inv_mem g), _, ⟨x, u, rfl⟩, by rw [arithmeticAction_mul_apply, arithmetic_action_inv_apply2]⟩)
theorem reduce_bot_eq_bot {n : ℕ} : project2 (⊥ : RationalSubspace n) = ⊥ := eq_bot_iff.2 (L.realSpan_le_iff.2 fun x u => by
  rw [(Submodule.mem_bot ℚ).1 u]; exact funext fun _ => Rat.cast_zero)
theorem bot_point_properties (u : p ∈ D.X) : D.TorsionMatrixCompatibility ⊥ p ∧ D.subspaceSlice ⊥ p = {p} ∧ D.hFinMod ⊥ p = 0 :=
  ⟨⟨u, fun _ _ _ v => by rw [(Submodule.mem_bot ℚ).1 v, mulVec_zero]; rfl, fun x v => by
    rw [(Submodule.mem_bot ℝ).1 (reduce_bot_eq_bot.le (L.cast_mem_realSpan v)), mulVec_zero]; exact zero_mem _⟩,
  Set.ext fun x => ⟨fun a => sub_eq_zero.1 (reduce_bot_eq_bot.le a.2), fun a => by rw [show x = p from a]; exact ⟨u, by simp⟩⟩,
  by rw [Datum2.hFinMod, reduce_bot_eq_bot, bot_inf_eq, finrank_bot]⟩
theorem periodDim_mono {U' : RationalSubspace D.n} (l : U ≤ U') : D.hFinMod U p ≤ D.hFinMod U' p :=
  Nat.div_le_div_right (Submodule.finrank_mono (inf_le_inf_right _ (L.realSpan_le_realSpan_iff.2 l)))
theorem minimal_le_of_admissible (h : D.IsAdmissibleExtension U p) : D.partner p ≤ U := sInf_le h.2
theorem heightLeftTail_of (h : D.IsAdmissibleExtension U p) : IsSpecialSet D.L D.y₀ Γ (orbitSet Γ (D.subspaceSlice U p)) :=
  ⟨U, h.2.1, ⟨p, h.1, h.2.2⟩, congrArg (orbitSet Γ) (admissible_compatible_and_domain_eq h).2.symm⟩
theorem special_eq_orbit_hull : leftLeaf D.L D.y₀ Γ = fun U y => orbitSet Γ (D.subspaceSlice U y) := funext fun _ => funext fun _ => Set.ext fun _ =>
  ⟨fun ⟨γ, g, x, a, b, e⟩ => ⟨γ, g, x, ⟨a, b⟩, e⟩, fun ⟨γ, g, x, a, e⟩ => ⟨γ, g, x, a.1, a.2, e⟩⟩

namespace OrbitClosureModel
variable (h : OrbitClosureModel D Γ 𝓕)
include h
theorem inv2 (w : Siegel2.F.Closed2 D.X 𝓕 W) {γ} (g : γ ∈ Γ) (u : p ∈ W) : act2 γ p ∈ W := orbit_eq_saturation.1 ((h.cl W).1 w).2 γ g p u
theorem orbit_hull_subset_closed (w : Siegel2.F.Closed2 D.X 𝓕 W) (l : V ⊆ W) : orbitSet Γ V ⊆ W := (orbitClosure_mono l).trans ((h.cl W).1 w).2.le
theorem point2 (u : p ∈ D.X) : Siegel2.F.Subvariety2 D.X 𝓕 (orbitSet Γ {p}) ∧ Siegel2.F.dim D.X 𝓕 (orbitSet Γ {p}) = 0 := by
  have := h.hFiberDim ⊥ p (bot_point_properties u).1
  rwa [(bot_point_properties u).2.1, (bot_point_properties u).2.2] at this
theorem opt (zp : ZilberPink2) : Siegel2.F.OptFinite2 D.X 𝓕 (IsSpecialSet D.L D.y₀ Γ) := by
  have := (zp D.n D.L D.y₀ Γ D.mem h.ar).2.1
  unfold Optimal2 sectionMassDefect dim chains2 Subvariety2 at this
  rw [h.e] at this
  exact this
variable (v : Environment)
include v
theorem exists_chart_of_mem (s : IsSpecialSet D.L D.y₀ Γ S) (u : p ∈ S) : ∃ U, D.IsAdmissibleExtension U p ∧ S = orbitSet Γ (D.subspaceSlice U p) := by
  obtain ⟨U, a, -, rfl⟩ := s
  obtain ⟨γ, g, x, t, rfl⟩ := u
  obtain ⟨U', a', e⟩ := exists_sub_image_domain v.lv (h.g1 g) a
  have b : D.IsAdmissibleExtension U' (act2 γ x) := let k := e.le ⟨x, t, rfl⟩; ⟨k.1, a', k.2⟩
  exact ⟨U', b, by rw [← (admissible_compatible_and_domain_eq b).2, ← e, orbitClosure_image_eq g]; rfl⟩
theorem exists_local_minimal_denominator (u : p ∈ D.X) : IsLeast {S | IsSpecialSet D.L D.y₀ Γ S ∧ p ∈ S} (orbitSet Γ (D.subspaceSlice (D.partner p) p)) :=
  ⟨⟨heightLeftTail_of (L.admissible_minimal_subspace u), subset_arithmetic_saturation _ _ (mem_own_lie_domain (L.compatible_of_admissible (L.admissible_minimal_subspace u)))⟩, fun _ s =>
    let ⟨_, a, e⟩ := h.exists_chart_of_mem v s.1 s.2; e ▸ orbitClosure_mono fun _ t => ⟨t.1, L.realSpan_le_realSpan_iff.2 (minimal_le_of_admissible a) t.2⟩⟩
theorem snd : hasSpecialClosure D.X 𝓕 (IsSpecialSet D.L D.y₀ Γ) := Siegel4.FiniteIndexZilberPink.exists_local_minimal_denominator h.gen
  ((countable_range fun U => orbitSet Γ (domain2 D.L D.y₀ U)).mono fun _ h => h.imp fun _ e => e.2.2.symm)
  (fun _ s => let ⟨_, _, ⟨_, b⟩, e⟩ := id s; let ⟨U, a, e⟩ := h.exists_chart_of_mem v s (e.ge (subset_arithmetic_saturation _ _ b)); e ▸ (h.hFiberDim U _ (L.compatible_of_admissible a)).1)
  fun _ u => ⟨_, h.exists_local_minimal_denominator v u⟩
theorem sd_le_dim (s : IsSpecialSet D.L D.y₀ Γ S) (u : p ∈ S) : D.sd p ≤ Siegel2.F.dim D.X 𝓕 S := by
  obtain ⟨U, a, rfl⟩ := h.exists_chart_of_mem v s u
  exact (periodDim_mono (minimal_le_of_admissible a)).trans (h.hFiberDim U p (L.compatible_of_admissible a)).2.ge
theorem exists_closed_avoiding (zp : ZilberPink2) (w : Siegel2.F.Subvariety2 D.X 𝓕 V) : ∃ Z, Siegel2.F.Closed2 D.X 𝓕 Z ∧ ¬ V ⊆ Z ∧
    ∀ p ∈ V, p ∉ Z → Siegel2.F.sectionMassDefect D.X 𝓕 (IsSpecialSet D.L D.y₀ Γ) V ≤ D.sd p := by
  obtain ⟨Z, a, b, c⟩ := BoundedEquationFamily.exists_closed_avoiding v.n1 h.n w (h.opt zp V w)
  refine ⟨Z, a, b, fun p u z => ?_⟩
  have x := subset_of_closed3 w.1 u
  have k := h.hFiberDim _ p (L.compatible_of_admissible (L.admissible_minimal_subspace x))
  have := (c _ (h.point2 x).1 (h.orbit_hull_subset_closed w.1 (singleton_subset_iff.2 u)) fun t => z (t (subset_arithmetic_saturation _ _ rfl))).trans
    (defect_le_dim_sub2 (h.exists_local_minimal_denominator v x).1.1 (h.orbit_hull_subset_closed k.1.1 (singleton_subset_iff.2 (h.exists_local_minimal_denominator v x).1.2)))
  rw [k.2, (h.point2 x).2] at this
  simpa [Datum2.sd] using this
end OrbitClosureModel

end PureShimura2.BoundedEquationFamily
