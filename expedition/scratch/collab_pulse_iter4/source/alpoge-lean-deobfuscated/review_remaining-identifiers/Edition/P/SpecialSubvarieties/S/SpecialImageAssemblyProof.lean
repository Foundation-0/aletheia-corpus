/- Reading edition
Proves the special image assembly implication. It covers weakly special sets by countable
families, controls pullbacks along coordinate maps, and lifts definable sets through
bounded-complexity products.
-/

import P.SpecialSubvarieties.H.HBranchStatementInterfaces
import P.Shimura.M.ModularActionOrbitBasics
import P.PureShimura.P.ProductDomainsAndBlockMatrices
import P.MixedShimura.H.HolomorphicDiscsInSpecialLoci
import P.SpecialSubvarieties.F.FactorialLevelDivisibility
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.H.RationalSlTwoWeights
open Matrix PureShimura2 PureShimuraBounds2.K PureShimuraBounds2.K.P
open PureShimuraBounds2 (ScaleAtLeast65536 A MonotoneWithAckermannLowerBound hxPolar coeffBound2 isBoundedDatum ExplicitInequalities2 scaledThetaPairs complexEquality FiniteCoords)
open Siegel2 (NonzeroScalarProportional thetaConstantAtLevel)
open Siegel2.F (coordForm dim)

theorem one2 {P κ ι : Type} [Fintype κ] [Countable ι] {X W : Set P} {θ : P → κ → ℂ} {𝒯} (p2 : Siegel2.F.BinaryPolynomial2) (hLower8 : Siegel2.F.ProductExpansionNormBounds)
    (m : Siegel2.F.ImportedModel X θ 𝒯) (w : Siegel2.F.Subvariety2 X (coordForm θ) W) (C : ι → Set P) {d : ℕ}
    (h : ∀ p ∈ W, ∃ i, p ∈ C i ∧ Siegel2.F.Closed2 X (coordForm θ) (C i) ∧ dim X (coordForm θ) (C i) ≤ d) : ∃ i, W ⊆ C i ∧ dim X (coordForm θ) (C i) ≤ d := by
  choose! s hs using fun i (c : Siegel2.F.Closed2 X (coordForm θ) (C i)) => ((hLower8 _ _ X θ).1 _ c).1
  obtain ⟨p, a, b⟩ := (p2 _ _ X θ 𝒯 m).1 W (⋃ i, (Subfield.closure (s i : Set ℂ) : Set ℂ)) w (Set.countable_iUnion fun i =>
    Set.countable_coe_iff.1 (Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))))
  obtain ⟨i, c, d, e⟩ := h p a
  obtain ⟨T, t, o⟩ := hs i d
  refine ⟨i, fun z y => o.ge ⟨(b y).1, fun f u => (b y).2 f ?_ ((o.le c).2 f u)⟩, e⟩
  obtain ⟨k, Q, h1, h2, h3⟩ := t u
  exact ⟨k, Q, h1, fun m => Set.mem_iUnion.2 ⟨i, h2 m⟩, h3⟩
theorem inducedMap {F S} (N : ExplicitInequalities2 F S) {D E : Datum2} {M R : ℕ} (d : isBoundedDatum D R) (d' : isBoundedDatum E R) (l : PureShimuraBounds2.logT M R) (c : Fin D.n → Fin E.n)
    (h : ∀ x y : Vec2 E.n ℚ, (fun a => (ad E.L ℚ x *ᵥ y) (c a)) = ad D.L ℚ (fun a => x (c a)) *ᵥ fun a => y (c a))
    (m : ∀ z ∈ E.X, (fun a => z (c a)) ∈ D.X) : coeffBound2 (F R) (scaledThetaPairs E.X ((S.C E).θ 3) fun z => (S.C D).θ M fun a => z (c a)) := by
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin D.n) (Fin E.n) ℚ, ∀ a k, α a k = if c a = k then 1 else 0 := ⟨of _, fun _ _ => rfl⟩
  have k : ∀ z, α *ᵥ z = fun a => z (c a) := fun z => funext fun a => by simp [e, mulVec, dotProduct]
  have k' : ∀ z, realMatrix α *ᵥ z + 0 = fun a => z (c a) := fun z => funext fun a => by
    simp [e, realMatrix, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  have p : 1 ≤ R := le_trans (by decide) d.1
  have := N.inducedMap E D α 0 3 M R d' d ⟨three_pos, dvd_rfl, le_trans (by decide) d.1⟩ l (fun a k => by
      rw [e]; split_ifs
      exacts [PureShimuraBounds2.AlgebraicHeight.of_int_cast_abs_le (c := 1) (Int.ofNat_le.2 p) p, PureShimuraBounds2.AlgebraicHeight.bounded_zero3 p]) (fun _ => PureShimuraBounds2.AlgebraicHeight.bounded_zero3 p)
    ⟨fun x => ext_iff_mulVec.2 fun y => by rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, h], ⟨by simp [ad],
      Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => by
        rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨fun _ _ _ z => by rw [(Submodule.mem_bot ℚ).1 z, mulVec_zero]; exact zero_mem _,
          zero_mem _⟩ : D.partner 0 ≤ ⊥) u), mulVec_zero]⟩, fun z u => k' z ▸ m z u⟩
  simpa only [k'] using this
theorem lift {s : PureShimuraBounds2.K.Sc} {β : Type} [FiniteCoords ℂ β] {C : β → Prop} (h : coeffBound2 (s.affineLineGrading 4) C) (c : PureShimuraBounds2.lexKey ℂ β ≤ s.affineLineGrading 9) (α : Type) [FiniteCoords ℂ α] (f : α → β)
    (j : ℕ) [polyQbar ℂ s f j] : IsBoundedDefinable complexEquality s (fun _ a => C (f a)) (max 9 j + 1) := IsBoundedDefinable.comp (S := fun _ => C) ⟨c, predicate_bound_mono h s.up⟩ α f j
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem cone2 {s : PureShimuraBounds2.K.Sc} [CompatibleData complexEquality s] {κ level8 μ ν ν' : Type} [Fintype κ] [Fintype level8] [Fintype μ] [Fintype ν] [Fintype ν']
    [levelPowerOperator s (Fintype.card κ) 4] [levelPowerOperator s (Fintype.card level8) 4] [levelPowerOperator s (Fintype.card μ) 4] [levelPowerOperator s (Fintype.card ν) 4] [levelPowerOperator s (Fintype.card ν') 4]
    {C : (κ → ℂ) → Prop} {Q : (ν → ℂ) → Prop} {G₁ : (ν → ℂ) × (ν' → ℂ) → Prop} {G₂ : (ν → ℂ) × (μ → ℂ) → Prop}
    {G : (level8 → ℂ) × (ν' → ℂ) → Prop} (ι : level8 → κ) (c : coeffBound2 (s.affineLineGrading 4) C) (q : coeffBound2 (s.affineLineGrading 4) Q) (g₁ : coeffBound2 (s.affineLineGrading 4) G₁) (g₂ : coeffBound2 (s.affineLineGrading 4) G₂)
    (g : coeffBound2 (s.affineLineGrading 4) G) : coeffBound2 (s.affineLineGrading 40) fun z : κ × μ → ℂ =>
      ∃ u v w b, C u ∧ Q w ∧ G₁ (w, b) ∧ G₂ (w, v) ∧ G (u ∘ ι, b) ∧ ∀ i, z i = u i.1 * v i.2 := by
  have c := lift c (le_affineLineGrading_of_le s _ _)
  have q := lift q (le_affineLineGrading_of_le s _ _)
  have g₁ := lift g₁ (le_affineLineGrading_of_le s _ _)
  have g₂ := lift g₂ (le_affineLineGrading_of_le s _ _)
  have g := lift g (le_affineLineGrading_of_le s _ _)
  exact predicate_bound_at_level s 40

open MixedShimura3 MixedShimura3.MixedDatum PureShimura2.LinearGroup.SubmoduleModel
theorem special_image_bound_assembly (a : OptimalSubvarietyInputs) (xs : LieAndAnalyticInputs) (lp : LinearGroup.productCompat) : SpecialImageBoundAssembly := by
  rintro cmp con theta_base_compat closedPullback_of_inputs coordinate_comparison_holds F S regularOfDiff N special_orbit_image_bound groupExists tgt g M lv ⟨r, 𝔲, 𝒟, B⟩ - R ⟨⟨hMRBounds, -⟩, hSizeData⟩ l x ad sz
  dsimp only at hMRBounds hSizeData l x ad sz ⊢
  have hThreeDvdM : 3 ∣ M := lv.dvd_of_le three_pos (le_trans (by omega) (GrowthBounds.le_E 8 _))
  have hMLeR : M ≤ R := (GrowthBounds.le_E 95 M).trans hMRBounds.1
  have hGLeR : g ≤ R := le_self_add.trans hMRBounds.2
  have hCoreMR : PureShimuraBounds2.logT M R := ⟨lv.1, hThreeDvdM, hMLeR⟩
  have hBaseD := ((S.C B.D).base M lv.1 hThreeDvdM).1
  have hBaseE := ((S.C B.E).base 3 three_pos dvd_rfl).1
  have lm := theta_base_compat g M (lv.mono (by omega) le_rfl) r B _ _ _ hBaseD
  obtain ⟨U, hUMem, hUCover, hUBound, H⟩ := tgt g r B R l x hSizeData hMRBounds.2 ad sz
  obtain ⟨G, hGMem, hG⟩ := groupExists g B.IsDirectSumDecomposition B.ρ B.π B.sum_single_mul_eq M R lv hMRBounds.1 hGLeR hSizeData.2.1 hSizeData.2.2.2
  obtain ⟨𝒯, hTMod⟩ := lm.mod
  have n1 := a.G.f.hNSucc _ _ _ (a.G.f.hFieldInput _ _ _ _ _ hTMod).1
  have hImplies : ∀ {k}, IsAdmissibleExtension k x → TorsionMatrixCompatibility k x := fun h => ⟨(((a.l.hMatrixInput g r).2.2 _ h.1.1).2.2.1 _ h.1).1, PureShimura2.L.compatible_of_admissible h.2⟩
  have hEThree : LinearGroup.approxClosure B.E 3 (PureShimura2.orbitSet (B.E.level2 3) (B.E.subspaceSlice U (B.flipFirstBlock x))) := (xs.hPrimeCase _ _ _ _ _ three_pos dvd_rfl hBaseE _).1
    (xs.alg _ _ _ _ _ three_pos dvd_rfl hBaseE U _ (PureShimura2.L.compatible_of_admissible hUMem.2)).1.1
  have hSubset : ∀ {P : Type} {X W : Set P} {𝓕}, Siegel2.F.Closed2 X 𝓕 W → W ⊆ X := fun ⟨_, _, e⟩ => e ▸ Set.sep_subset _ _
  have πX : ∀ T ∈ MixedShimura2.siegelBlockMatrices g r, B.π (MixedShimura2.tau2 T) ∈ B.IsDirectSumDecomposition.X := fun T h => B.sum_single_mul_eq.2.2.2.2.1.1 h.2
  have hProjMem : ∀ z ∈ B.X r, B.flipFirstBlock z ∈ B.E.X := fun z h => (B.levelPowerOperator_prod.2.1 _ _).2 ⟨πX _ h.1, h.2⟩
  have hFiberSub : pairedLocus l x ⊆ B.X r := fun z h => ⟨h.1.1, ((B.levelPowerOperator_prod.2.1 _ _).1 h.2.1).2⟩
  have hMemIff : ∀ z ∈ B.X r, z ∈ MixedDatum.levelOrbit M (pairedLocus (l.1, ⊤) x) ↔ z.1 ∈ Siegel2.orbitSet (MixedShimura2.degree_closure_realization g r M) (MixedShimura2.lieLocus l.1 x.1) := fun z h =>
    ⟨fun ⟨γ, u, _, _, w, v, e⟩ => ⟨γ, u, w.1, v.1, congrArg Prod.fst e⟩, fun ⟨γ, u, T, v, e⟩ =>
      ⟨γ, u, 1, one_mem _, (T, z.2), ⟨v, hProjMem (T, z.2) ⟨v.1, h.2⟩, PureShimura2.L.mem_realSpan_top⟩, Prod.ext e (arithmetic_action_one4 _).symm⟩⟩
  have hAlgTop := n1.1 _ _ (lm.alg (l.1, ⊤) x (hImplies ⟨ad.1, ad.2.1, fun _ _ _ _ => trivial, PureShimura2.L.mem_realSpan_top⟩)).1.1
    ((((coordinate_comparison_holds g M lv r 𝔲 𝒟 hThreeDvdM B _ _ _ hBaseD).2.1 ⊤).1 _).1 (closedPullback_of_inputs g M lv r 𝔲 𝒟 hThreeDvdM B _ _ _ hBaseD _ hEThree)).1
  have hAlg := lm.alg l x (hImplies ad)
  have cn : ∀ T ∈ MixedShimura2.siegelBlockMatrices g r, ∀ t : ℂ, t ≠ 0 → NonzeroScalarProportional (thetaConstantAtLevel M (MixedShimura2.tau2 T)) ((t • MixedShimura2.co M T) ∘ fun c => (none, c)) := fun T h t t0 =>
    ⟨t, t0, funext fun c => congrArg (t * ·) (((a.b.hB1 g r).1 T h).2.2.2 M (none, c)).2⟩
  let s := scaleOfGrowthBound regularOfDiff hSizeData.1.1
  have u0 : R ≤ F R := s.up (i := 0) (j := 1)
  have u1 : F R ≤ s.affineLineGrading 4 := s.up (i := 1)
  have := everyAtom.complex_equivalence_extension.scaleOfGrowthBound regularOfDiff hSizeData.1.1
  have : PureShimuraBounds2.K.levelPowerOperator s g 0 := ⟨hGLeR⟩
  have : PureShimuraBounds2.K.levelPowerOperator s r 0 := ⟨le_add_self.trans hMRBounds.2⟩
  have : PureShimuraBounds2.K.levelPowerOperator s M 0 := ⟨hMLeR⟩
  have hCardBound : PureShimuraBounds2.K.levelPowerOperator s (Fintype.card (MixedShimura2.PreservesUpper g r M)) 4 := ⟨le_affineLineGrading_of_le s _ _⟩
  have hCardBoundM : PureShimuraBounds2.K.levelPowerOperator s (Fintype.card (Siegel2.LayeredIndex g M)) 4 := ⟨le_affineLineGrading_of_le s _ _⟩
  have hLower8 := fun D M' (d : isBoundedDatum D R) (v : PureShimuraBounds2.logT M' R) =>
    (⟨(Fintype.card_fin _).trans_le ((N.nm D M' R d v).r.trans u1)⟩ : PureShimuraBounds2.K.levelPowerOperator s (Fintype.card (Fin ((S.C D).r M'))) 4)
  have := hLower8 _ _ hSizeData.1 hCoreMR
  have := hLower8 _ _ hSizeData.2.1 hCoreMR
  have := hLower8 _ 3 hSizeData.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) hSizeData.1.1⟩
  have g1 := inducedMap N hSizeData.2.1 hSizeData.2.2.1 hCoreMR (fun i => B.e (.inl i)) (fun x y => by
    obtain ⟨x, x', rfl⟩ := exists_paired_vector B.e x
    obtain ⟨y, y', rfl⟩ := exists_paired_vector B.e y
    simp only [B.levelPowerOperator_prod.1, block_diagonal_mulVec_pair, baseChangePointMap_inl]) fun z m => by
      obtain ⟨x, x', rfl⟩ := exists_paired_vector B.e z
      simpa only [baseChangePointMap_inl] using ((B.levelPowerOperator_prod.2.1 _ _).1 m).1
  have g2 := inducedMap N hSizeData.1 hSizeData.2.2.1 hCoreMR (fun i => B.e (.inr i)) (fun x y => by
    obtain ⟨x, x', rfl⟩ := exists_paired_vector B.e x
    obtain ⟨y, y', rfl⟩ := exists_paired_vector B.e y
    simp only [B.levelPowerOperator_prod.1, block_diagonal_mulVec_pair, baseChangePointMap_inr]) fun z m => by
      obtain ⟨x, x', rfl⟩ := exists_paired_vector B.e z
      simpa only [baseChangePointMap_inr] using ((B.levelPowerOperator_prod.2.1 _ _).1 m).2
  have hConMap := cone2 (s := s) (fun c => (none, c)) (predicate_bound_mono (con g M lv r R hMRBounds _ _ ad.1 sz.1) (aLeM regularOfDiff (n := 4) (by omega) R))
    (predicate_bound_mono (special_orbit_image_bound B.E (F R) ⟨s.exists_model_with_given_periods 1, ⟨hSizeData.2.2.1.2.1.1.trans u0, fun i j k => (hSizeData.2.2.1.2.1.2 i j k).trans (Int.ofNat_le.2 u0)⟩,
      fun j => PureShimuraBounds2.AlgebraicHeight.alg_bound_mono (hSizeData.2.2.1.2.2 j) u0⟩ U _ hUMem.2 hUBound) (s.up (i := 2))) (predicate_bound_mono g1 u1) (predicate_bound_mono g2 u1) (predicate_bound_mono hGMem u1)
  refine predicate_bound_mono (cmp _ _ _ _ 𝒯 (s.affineLineGrading 40) _ _ hTMod (s.exists_model_with_given_periods 40) (le_affineLineGrading_of_le s _ _) hAlgTop ⟨⟨hAlg.1, fun z h => ?_⟩, fun W ⟨w, hWSpec⟩ hWProp => ?_⟩
    ((congrArg (coeffBound2 _) (funext fun z => propext ⟨?_, ?_⟩)).mpr hConMap)) ((regularOfDiff.le _).trans ((s.succ_of_scale_by_q 40).ge.trans (s.up (j := 99))))
  · have hMemCons := hSubset hAlg.1.1 h
    obtain ⟨γ, u, δ, v, w, m, e⟩ := h
    exact MixedShimura2.N.mem_closed_of_proportional hAlgTop ⟨mem_orbit_hull ⟨m.1, m.2.1, PureShimura2.L.mem_realSpan_top⟩, hFiberSub m, 1, one_mem _, _, (hUCover.ge m).2, (arithmetic_action_one4 _).symm⟩ hMemCons
      ((lm.sep w (hFiberSub m) z hMemCons).2 ⟨γ, u, δ, v, w, rfl, e⟩)
  · have : Countable (Siegel2.MatrixFamily (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have : Countable (Siegel2.SubFamily (g + r)) := Subtype.countable
    have : Countable (SquareMatrix B.E.n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have : Countable (IntGL B.E.n) := Units.val_injective.countable
    obtain ⟨i, hIMem, le⟩ := one2 a.G.f.binaryTag a.G.f.hBinaryInput hTMod w (fun i : Siegel2.SubFamily (g + r) × IntGL B.E.n => MixedDatum.levelOrbit M {w ∈ B.X r |
        w.1 ∈ Siegel2.act2 i.1.1 '' MixedShimura2.lieLocus l.1 x.1 ∧ B.flipFirstBlock w ∈ act2 i.2 '' B.E.subspaceSlice U (B.flipFirstBlock x)}) (d := hFinMod l x) fun p h => by
      obtain ⟨theta_mem_projective_cone, hPairMem11, η, hη, y, hy, e⟩ := hWSpec h
      obtain ⟨γ, hγ, T, hT, e'⟩ := (hMemIff p hPairMem11).1 theta_mem_projective_cone
      obtain ⟨k, hKMem, le, hKEq⟩ := H γ (MixedShimura2.fixes_low_of_mem_level_group a.l hγ) η hη p hPairMem11 ⟨T, hT, e'.symm⟩ ⟨y, hy, e.symm⟩
      have := lm.alg k p hKMem
      rw [hKEq] at this
      exact ⟨(γ, η), mem_orbit_hull ⟨hPairMem11, ⟨T, hT, e'.symm⟩, y, hy, e.symm⟩, this.1.1, this.2.trans_le le⟩
    by_contra nn
    exact ((n1.2.2.2.2 _ hAlg.1).2 W w ⟨hWProp, nn⟩).not_ge ((n1.2.2.2.1 _ _ hIMem).trans (le.trans hAlg.2.ge))
  · rintro ⟨p, ⟨theta_mem_projective_cone, hPairMem11, hyX⟩, t, t0, rfl⟩
    exact ⟨t • MixedShimura2.co M p.1, (S.C B.D).θ M p.2, (S.C B.E).θ 3 (B.flipFirstBlock p), (S.C B.IsDirectSumDecomposition).θ M (B.π (MixedShimura2.tau2 p.1)),
      ⟨p.1, (hMemIff p hPairMem11).1 theta_mem_projective_cone, t, t0, rfl⟩, ⟨_, hyX, 1, one_ne_zero, (one_smul _ _).symm⟩,
      ⟨B.flipFirstBlock p, hProjMem p hPairMem11, 1, 1, one_ne_zero, one_ne_zero, by simp only [one_smul, flipFirstBlock, baseChangePointMap_inl]⟩,
      ⟨B.flipFirstBlock p, hProjMem p hPairMem11, 1, 1, one_ne_zero, one_ne_zero, by simp only [one_smul, flipFirstBlock, baseChangePointMap_inr]⟩,
      (hG _ hPairMem11.1.2 _ (πX _ hPairMem11.1) _ _ (cn _ hPairMem11.1 t t0) ⟨1, one_ne_zero, (one_smul _ _).symm⟩).2 ⟨1, one_mem _, _, rfl, (arithmetic_action_one4 _).symm⟩,
      fun i => (mul_assoc _ _ _).symm⟩
  rintro ⟨_, v, w, b, ⟨T, hT, t, t0, rfl⟩, ⟨y, hyX, t', t1, p0⟩, ⟨theta_mem_projective_cone, m1, s1, s1', n1, hValAux, e1⟩, ⟨y2, hRhoInvMul, s2, s2', hSVal, hSAux, e2⟩, hg, hz⟩
  have hTMem2 : T ∈ MixedShimura2.siegelBlockMatrices g r := let ⟨_, u, _, v, e⟩ := hT; e ▸ MixedShimura2.arithmeticAction_mem_of_terms a.G a.l (MixedShimura2.fixes_low_of_mem_level_group a.l u) v.1
  obtain ⟨y, y', rfl⟩ := exists_paired_vector B.e y
  obtain ⟨l1, hLp, -⟩ := lp _ _ _ _ B.levelPowerOperator_prod
  have k : ∀ z ∈ B.E.X, ∀ c : ℂ, c ≠ 0 → w = c • (S.C B.E).θ 3 z →
      ∃ α ∈ B.IsDirectSumDecomposition.level2 3, ∃ β ∈ B.D.level2 3, z = LinearGroup.prob B.e (act2 α y) (act2 β y') := fun z m c c0 e => by
    obtain ⟨η, u, rfl⟩ := (hBaseE.sep _ (hSubset hEThree.1 hyX) z m).1 ⟨c⁻¹ * t', mul_ne_zero (inv_ne_zero c0) t1, by
      rw [mul_smul, eq_inv_smul_iff₀ c0, ← e, p0]⟩
    obtain ⟨α, u1, β, hBetaMem, e⟩ := (l1 3 η dvd_rfl).1 u
    exact ⟨α, u1, β, hBetaMem, arithmeticAction_baseChangePointMap e⟩
  obtain ⟨α, a1, _, -, rfl⟩ := k theta_mem_projective_cone m1 s1 n1 (congrArg Prod.fst e1 :)
  obtain ⟨_, -, β, a2, rfl⟩ := k y2 hRhoInvMul s2 hSVal (congrArg Prod.fst e2 :)
  simp only [baseChangePointMap_inl, baseChangePointMap_inr, Prod.mk.injEq] at e1 e2
  obtain ⟨c, a3, _, rfl, hCEq⟩ := (hG _ hTMem2.2 _ ((B.levelPowerOperator_prod.2.1 _ _).1 m1).1 _ _ (cn T hTMem2 t t0) ⟨s1', hValAux, e1.2⟩).1 hg
  obtain ⟨η, hEta⟩ := hLp (c⁻¹ * α) β
  have hPairMem11 : (T, act2 β y') ∈ B.X r := ⟨hTMem2, ((B.levelPowerOperator_prod.2.1 _ _).1 hRhoInvMul).2⟩
  refine ⟨_, ⟨(hMemIff _ hPairMem11).2 hT, hPairMem11, hEThree.2.le ⟨η, (l1 3 η dvd_rfl).2 ⟨_, mul_mem (inv_mem (roundedWeight_le_scaled xs.lv _ hThreeDvdM a3)) a1, β, a2, hEta⟩, _, hyX, ?_⟩⟩,
    t * s2', mul_ne_zero t0 hSAux, funext fun i => ?_⟩
  · rw [arithmeticAction_baseChangePointMap hEta, arithmetic_action_mul6, hCEq, ← arithmetic_action_mul6, inv_mul_cancel, arithmetic_action_one4]; rfl
  · simp only [hz, e2.2, stateAt, Pi.smul_apply, smul_eq_mul]; ring

end ShimuraComponentBounds.H.RationalSlTwoWeights
