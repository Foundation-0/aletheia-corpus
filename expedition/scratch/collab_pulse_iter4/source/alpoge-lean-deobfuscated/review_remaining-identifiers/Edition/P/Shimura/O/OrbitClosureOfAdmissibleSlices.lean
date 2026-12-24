/- Reading edition
Shows countability of integral matrix groups and combines covering, admissibility and
orbit hypotheses to locate a point in a slice whose orbit preserves dimension data, then
assembles the corresponding orbit statement.
-/

import P.Shimura.M.ModularActionOrbitBasics

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open PureShimura2 MixedDatum Siegel2.F SpecialPointSystem
open MixedShimura2 (EventuallyOnPositiveMultiples.mono EventuallyOnPositiveMultiples.conj2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

instance {G : ℕ} : Countable (Siegel2.SubFamily G) := have : Countable (Siegel2.MatrixFamily G ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Subtype.countable
instance {n : ℕ} : Countable (IntGL n) := have : Countable (SquareMatrix n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Units.val_injective.countable
theorem leftLeaf (a₀ : OptimalSubvarietyInputs) (lv : F.CanonicalHeights2) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) {g r M : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (hyPolar : MixedShimura2.Special2.depth4 𝔲) (h3 : 3 ∣ M)
    {𝓕 : Set (B.P r → ℂ)} (al : ∀ l x, TorsionMatrixCompatibility l x → MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l.1 → Closed2 (B.X r) 𝓕 (levelOrbit M (pairedLocus l x))) (em : Closed2 (B.X r) 𝓕 ∅)
    (cast_val_of_dvd : ∀ W (𝒞 : Set (Set (B.P r))), Subvariety2 (B.X r) 𝓕 W → 𝒞.Countable → (∀ Z ∈ 𝒞, Closed2 (B.X r) 𝓕 Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z)
    {l : B.L r} {x p : B.P r} {W : Set (B.P r)} (n1 : TorsionMatrixCompatibility l x) (neg_one_zpow_mul_self3 : MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l.1) (hp : p ∈ B.X r) (s0 : Subvariety2 (B.X r) 𝓕 W)
    (hpMem10 : p ∈ W) (hWidthBound : W ⊆ levelOrbit M (pairedLocus l x)) (periodVector3 : W ⊆ toFamily2 M 𝔲 p) : ∃ b ∈ pairedLocus l x, b ∈ levelOrbit M {p} ∧ hFinMod (specialHull 𝔲 b) b = hFinMod (specialHull 𝔲 p) p ∧
      TorsionMatrixCompatibility (l ⊓ specialHull 𝔲 b) b ∧ W ⊆ levelOrbit M (pairedLocus (l ⊓ specialHull 𝔲 b) b) := by
  have L := (l1 g r B).2
  have ad := fun x hx => ((l1 g r B).1 𝔲 hyPolar x hx).1
  have lx := (L l x).2 n1
  have nm := fun b hb => ((L _ b).1 (ad b hb)).1
  have mm := fun γ u δ v => modular_action_preserves_canonical (γ := γ) (δ := δ) trace_mul_neg l1 hyPolar (MixedShimura2.fixes_low_of_mem_level_group (M := M) a₀.l u) (roundedWeight_le_scaled lv _ h3 v) hp
  have hOrbitMem : ∀ γ ∈ MixedShimura2.degree_closure_realization g r M, ∀ δ ∈ B.D.level2 M, ∀ b ∈ pairedLocus l x ∩ modularAction γ δ '' pairedLocus (specialHull 𝔲 p) p,
      TorsionMatrixCompatibility l b ∧ IsAdmissibleExtension (specialHull 𝔲 (modularAction γ δ p)) b ∧ pairedLocus l x ∩ modularAction γ δ '' pairedLocus (specialHull 𝔲 p) p = pairedLocus l b ∩ pairedLocus (specialHull 𝔲 (modularAction γ δ p)) b ∧
        hFinMod (specialHull 𝔲 (modularAction γ δ p)) b = hFinMod (specialHull 𝔲 p) p := by
    intro γ u δ v b hb
    obtain ⟨t1, t2, hPairEq⟩ := mm γ u δ v
    rw [t2] at hb ⊢
    obtain ⟨hAdjointPairs, hkAddTwo⟩ := (L _ _).1 (ad _ t1)
    obtain ⟨b1, b2, -⟩ := lx.2.2.1 b hb.1
    obtain ⟨-, c2, hTagCap, -⟩ := ((L _ _).2 hAdjointPairs).2.2.1 b hb.2
    exact ⟨b1, (hkAddTwo b).1 hb.2, by rw [b2, c2], hTagCap.trans hPairEq⟩
  obtain ⟨_, ⟨⟨γ, δ⟩, ⟨u, v⟩, rfl⟩, hMemPair⟩ := cast_val_of_dvd _
    ((fun q : Siegel2.SubFamily (g + r) × IntGL B.D.n => levelOrbit M (pairedLocus l x ∩ modularAction q.1 q.2 '' pairedLocus (specialHull 𝔲 p) p)) ''
      {q | q.1 ∈ MixedShimura2.degree_closure_realization g r M ∧ q.2 ∈ B.D.level2 M}) s0 ((Set.to_countable _).image _) (by
      rintro _ ⟨⟨γ, δ⟩, ⟨u, v⟩, rfl⟩
      rcases (pairedLocus l x ∩ modularAction γ δ '' pairedLocus (specialHull 𝔲 p) p).eq_empty_or_nonempty with e0 | ⟨b, hb⟩
      · have : levelOrbit M (pairedLocus l x ∩ modularAction γ δ '' pairedLocus (specialHull 𝔲 p) p) = ∅ := by
          rw [e0]; exact Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, _, z, _⟩ => z
        show Closed2 _ _ (levelOrbit M (pairedLocus l x ∩ modularAction γ δ '' pairedLocus (specialHull 𝔲 p) p))
        rw [this]; exact em
      · obtain ⟨b1, b2, first_index_card_le_two_pow_T, -⟩ := hOrbitMem γ u δ v b hb
        obtain ⟨hNormPowBound2, hPeriodEq2, -⟩ := ((L l b).2 b1).2.2.2 _ ((L _ b).1 b2).1
        have := al _ b hNormPowBound2 (le_inf neg_one_zpow_mul_self3 le_sup_right)
        rwa [hPeriodEq2, ← first_index_card_le_two_pow_T] at this) (by
      intro w hw
      obtain ⟨γ₁, a1, δ₁, a2, b₁, a3, e1⟩ := hWidthBound hw
      obtain ⟨γ₂, hIterateLe, δ₂, hDeltaMem, b₂, hAckFourLe, e2⟩ := periodVector3 hw
      refine ⟨_, ⟨(γ₁⁻¹ * γ₂, δ₁⁻¹ * δ₂), ⟨mul_mem (inv_mem a1) hIterateLe, mul_mem (inv_mem a2) hDeltaMem⟩, rfl⟩, γ₁, a1, δ₁, a2, b₁, ⟨a3, b₂, hAckFourLe, ?_⟩, e1⟩
      have hRel := MixedShimura2.fixes_low_of_mem_level_group a₀.l a1
      rw [actOn_mul a₀ (MixedShimura2.fixes_low_of_mem_level_group a₀.l hIterateLe) (MixedShimura2.fixes_low_inv a₀.l hRel) _ _ (((L _ p).2 (nm p hp)).2.1 hAckFourLe),
        show modularAction γ₂ δ₂ b₂ = modularAction γ₁ δ₁ b₁ from e2.symm.trans e1, action_inv_cancel4 a₀ hRel _ (lx.2.1 a3)])
  obtain ⟨b, hb, hbSpec, -⟩ := exists_mutual_orbit_mem a₀ (fun _ z => lx.2.1 z.1) (hMemPair hpMem10)
  obtain ⟨γ', u', δ', v', p₀, hP0EqP, hPeriodEq⟩ := id hbSpec
  rw [show p₀ = p from hP0EqP] at hPeriodEq
  obtain ⟨b1, b2, first_index_card_le_two_pow_T, hNormPowBound2⟩ := hOrbitMem γ u δ v b hb
  have hbMem2 := lx.2.1 hb.1
  have hPeriodEq2 : hFinMod (specialHull 𝔲 b) b = hFinMod (specialHull 𝔲 p) p := by rw [hPeriodEq]; exact (mm γ' u' δ' v').2.2
  have hTagBound := (((L _ b).2 ((L _ b).1 b2).1).2.2.2 _ (nm b hbMem2)).2.2.2.2 (by rw [inf_eq_right.2 (canonical_le_of_admissible a₀ b2 le_sup_right)]; omega)
  obtain ⟨hInterp6, hCoordEq20, -⟩ := ((L l b).2 b1).2.2.2 _ (nm b hbMem2)
  exact ⟨b, hb.1, hbSpec, hPeriodEq2, hInterp6, hMemPair.trans (orbit_hull_mono (by rw [hCoordEq20]; exact first_index_card_le_two_pow_T.le.trans (Set.inter_subset_inter_right _ hTagBound)))⟩

theorem orbit_slice_statement_of_inputs (a₀ : OptimalSubvarietyInputs) (lv : F.CanonicalHeights2) : ComparisonAssembly := by
  intro trace_mul_neg l1 hStep al w0 ge sl S g
  refine EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (al g) (w0 g)) (EventuallyOnPositiveMultiples.conj2 (ge g) (sl S g))) ?_
  rintro M M0 ⟨⟨al, w0⟩, ge, sl⟩ h3 f a V hVOpen sV
  have bs := fun D => ((S.C D).base M M0 h3).1
  replace al := fun b : LayeredIndex g M => al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)
  have L := (l1 g a.r a.B).2
  have ad := fun (b : LayeredIndex g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have hDimFormula : ∀ (b : LayeredIndex g M), ∀ x ∈ b.B.X b.r, (f b).toFamily2.sd x + Module.finrank ℚ b.𝔲 = hFinMod (specialHull b.𝔲 x) x := fun b x hx =>
    (al b _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  obtain ⟨𝒰, u1, hCover⟩ := ge a.r a.𝔲 a.𝒟 h3 a.B _ _ _ (bs _) V sV
  have := (u1.inter_of_left {l | ∃ x, TorsionMatrixCompatibility l x ∧ MixedShimura2.modular_uniform_below_budget g a.𝔲 ≤ l.1}).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥(𝒰 ∩ {l | ∃ x, TorsionMatrixCompatibility l x ∧ MixedShimura2.modular_uniform_below_budget g a.𝔲 ≤ l.1})
  choose x₀ n₀ u₀ using fun i => (e.symm i).2.2
  choose 𝔮 ambientLie uPrime2 hAsymp t E' e' h s1 s2 R mulVec_eq_zero_of_det_ne_zero hIterAux5 using fun i => sl h3 f a _ _ (n₀ i) (u₀ i)
  refine ⟨_, _, R, fun p hpMem z0 => ?_⟩
  have no := closed_set_dimension_axioms a₀.G (f a).toFamily2
  have VX : V ⊆ a.B.X a.r := by obtain ⟨T, -, rfl⟩ := hVOpen; exact fun _ h => h.1
  have hp := VX hpMem
  have s0 := locus_irreducible_of_algClosed (S := (f a).toFamily2) (K := AlgNumbers) a₀.G hp
  obtain ⟨W, hWidthBound, periodVector3, hNoSub⟩ := exists_superset_mass_le a₀.G.f.hNSucc no (uniformAuxiliaryCoordinateData M a.𝔲) s0 (MixedShimura2.point_closure_subset_of_mem_closed hVOpen hpMem)
  obtain ⟨l, m1, x, n1, neg_one_zpow_mul_self3, hMaxBound⟩ := hCover W periodVector3
  obtain ⟨i, hi⟩ := e.symm.surjective ⟨l, m1, x, n1, neg_one_zpow_mul_self3⟩
  have hl : (e.symm i).1 = l := by rw [hi]
  have s1 := s1 i; have s2 := s2 i; have mulVec_eq_zero_of_det_ne_zero := mulVec_eq_zero_of_det_ne_zero i; have hIterAux5 := hIterAux5 i
  rw [hl] at s1 s2 mulVec_eq_zero_of_det_ne_zero hIterAux5
  have lx := (L l x).2 n1
  obtain ⟨b, hb, -, hPeriodEq2, hInterp6, hCoordEq20⟩ := leftLeaf a₀ lv trace_mul_neg l1 a.𝒟.symm h3 (fun l x u v => (al a l x u v).1.1) no.empty
    (w0 a.r a.𝔲 a.𝒟 h3 a.B _ _ _ (bs _)).2 n1 neg_one_zpow_mul_self3 hp s0 (MixedShimura2.mem_own_locus _ _ hp) (hWidthBound.trans hMaxBound.1.2)
    (MixedShimura2.point_closure_subset_of_mem_closed (special_closure_closed (S := (f a).toFamily2) a₀.G hp) ((f a).spec.least p hp).1.2)
  have b1 := (lx.2.2.1 b hb).1
  have ul : MixedShimura2.modular_uniform_below_budget g a.𝔲 ≤ (l ⊓ specialHull a.𝔲 b).1 := le_inf neg_one_zpow_mul_self3 le_sup_right
  have d1 := defect_le_dim_sub3 (X := a.B.X a.r) (𝓕 := coordForm (a.θ S)) (SpecialSet2 := uniformAuxiliaryCoordinateData M a.𝔲) ⟨_, b, hInterp6, ul, rfl⟩ hCoordEq20
  have d2 := defect_eq_dim_sub_of_least a₀.G.f.hNSucc no hMaxBound
  obtain ⟨hBoundedPreds, hBDomain, p', hDeltaLe⟩ := s2 b b1
  have hPMem : p' ∈ (a.B.up (h i)).X a.r := ⟨hDeltaLe.2.1.1, hDeltaLe.2.2.2.1.1⟩
  have rel : ∀ w ∈ W, (R i).R w p' := fun w hw => by
    obtain ⟨z, hTraceBounds, hZSpec, -⟩ := exists_mutual_orbit_mem a₀ lx.2.1 (hMaxBound.1.2 hw)
    exact (hIterAux5 w (VX (periodVector3.2.1 hw)) p' hPMem).2 ⟨z, hZSpec, p', mem_orbit_hull rfl, hDeltaLe.move l1 ((lx.2.2.1 b hb).2.1.ge hTraceBounds)⟩
  obtain ⟨w, hwSpec, y2⟩ := exists_trdeg_zero_mem_locus a₀.G a₀.k (f a).toFamily2 hp
  have hModelRel := MixedShimura2.ratio_rank_le_of_dependence a₀.k.hRK ((f a).model.ne _ hwSpec.1) ((f ⟨_, _, hAsymp i, a.B.up (h i)⟩).model.ne _ hPMem) ((R i).mem _ _ (rel w (hWidthBound hwSpec))).2.2.1
  have hDimEq : (f a).toFamily2.complexDimension2 ((f a).toFamily2.projectiveLocus AlgNumbers p) = (f a).toFamily2.thetaRatioTrDeg p := dim_locus_eq_trdeg a₀.G a₀.k hp
  have hDimLe : (f a).toFamily2.complexDimension2 ((f a).toFamily2.projectiveLocus AlgNumbers p) ≤ (f a).toFamily2.complexDimension2 W := mono a₀.G hWidthBound
  refine ⟨i, p', W, periodVector3.1, hWidthBound (MixedShimura2.mem_own_locus _ _ hp), periodVector3.2.1, rel, Nat.le_zero.1 (hModelRel.trans y2.le), lt_of_lt_of_le z0 (hDimEq.ge.trans hDimLe), ?_⟩
  have hEstimate := (hStep g a.r a.B _ _ (h i) l _ _ a.𝔲 _ _ b p' s1 neg_one_zpow_mul_self3 hBoundedPreds hDeltaLe).1
  have hRelP := hDimFormula ⟨_, _, hAsymp i, a.B.up (h i)⟩ p' hPMem
  have hDimP := hDimFormula a p hp
  have hDimSum : (f a).toFamily2.complexDimension2 (levelOrbit M (pairedLocus l x)) + Module.finrank ℚ a.𝔲 = hFinMod l x := (al a l x n1 neg_one_zpow_mul_self3).2
  have hInfDimEq : (f a).toFamily2.complexDimension2 (levelOrbit M (pairedLocus (l ⊓ specialHull a.𝔲 b) b)) + Module.finrank ℚ a.𝔲 = hFinMod (l ⊓ specialHull a.𝔲 b) b := (al a _ b hInterp6 ul).2
  have hDimAux3 := (s2 x n1).2.1
  have hDimDiffLe : ((f a).toFamily2.complexDimension2 (levelOrbit M (pairedLocus l x)) : ℤ) - (f a).toFamily2.complexDimension2 W ≤
      (f a).toFamily2.complexDimension2 (levelOrbit M (pairedLocus (l ⊓ specialHull a.𝔲 b) b)) - (f a).toFamily2.complexDimension2 ((f a).toFamily2.projectiveLocus AlgNumbers p) := (d2.ge.trans hNoSub).trans d1
  exact (by omega : ∀ s' la t s w z z' o u u₁ m m' m₀ m₁ k k' : ℕ, o = t → m₁ + k = k' + u₁ → s' + u₁ = m₁ → s + u = m' → z + u = m →
    z' + u = k → m = m₀ → (z : ℤ) - w ≤ z' - o → la + u = m₀ → k' = m' → s' + la + t ≤ s + w) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hDimEq hEstimate hRelP hDimP hDimSum hInfDimEq hDimAux3 hDimDiffLe mulVec_eq_zero_of_det_ne_zero hPeriodEq2
end MixedShimura3
