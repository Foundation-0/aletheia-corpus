/- Reading edition
Establishes equivariance of transfer and finite box sums and invariance of norms and Gram
pairings under renaming, supporting an exact stage-chain symmetry.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Analytic.Z.ZerosLibraryPublicUmbrella
public import P.Zeta.S.StarSubtractionEstimate
public import P.Zeta.F.FrobeniusPowersAndReductionKernels
public import P.Zeta.B.BoundedCongruentShiftSeparation
public import P.Zeta.I.IndexSwapConstructionAndCertificate
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.StageChainComparisons
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem transfer_smul_renaming {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {p : Place2 L} (S : ImportedHeightTransferSite h c p) (g : finiteRenamingGroup CoordSlot)
    (y : h.W.M.F) : S.reduce2 (g • y) = g • S.reduce2 y := by
  refine Filtration2.ext_of_dense (D := Set.univ) dense_univ fun a _ => ?_
  show (Filtration2.map2 _ _ _ _).step a = (FiniteRankModel.mapFiltration (S.renamingAction.hom g) (S.renamingAction.size2 g Unit) (Filtration2.map2 _ _ _ _)).step a
  rw [Filtration2.step_map, EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_step, FiniteRankModel.isoTransfer_step, Filtration2.step_map]
  exact S.map_renaming_eq_action g (y.step a)

private theorem norm_renaming_smul {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {p : Place2 L} (S : ImportedHeightTransferSite h c p) (g : finiteRenamingGroup CoordSlot)
    (z : S.R.F) : norm2 (g • z) = norm2 z := by
  have h0 : g • (0 : S.R.F) = 0 := FiniteRankModel.isoTransfer_zero (S.renamingAction.hom g) (S.renamingAction.size2 g Unit)
  unfold norm2
  conv_lhs => rw [← h0]
  exact _root_.dist_smul g z 0

private theorem gram_renaming_smul2 {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {p : Place2 L} (S : ImportedHeightTransferSite h c p) (g : finiteRenamingGroup CoordSlot)
    (z z' : S.R.F) : pairing2 (g • z) (g • z') = pairing2 z z' := by
  unfold pairing2
  rw [norm_renaming_smul, norm_renaming_smul, _root_.dist_smul]

omit [NumberField L] [IsGalois ℚ L] in
private theorem renaming_smul_finset_box_sum (A : EquivariantModel L) {σ : Type} (g : finiteRenamingGroup CoordSlot) (s : Finset σ) (u : σ → A.M.F) :
    g • coneSum s u = coneSum s fun i => g • u i := by
  unfold coneSum
  induction s.toList with
  | nil => simp only [List.map_nil, List.foldr_nil]; rw [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_add, ← EquivariantModel.smul_eq_actOn, ← EquivariantModel.smul_eq_actOn, ih]

open Classical in
theorem exists_uniform_gram_eq (hH : Quantitative2.BandApproximantExists L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → DepthProfile L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.IsBoundedIncrementSequence m r₁ F → E.IsBoundedIncrementSequence m r₂ F' → E.disjointSupports (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.AdmissibleModulus m (r₁ + r₂) Q →
      E.AdmissibleModulus m (r₁ + r₂) (Q * E.Υ ^ 2) → E.AdmissibleModulus m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, IsAdmissibleExtension E.w E.sc m (q z)) → E.jointlyNondegenerate X → j₁ < E.index7 → j₂ < E.index7 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    (E.w.shiftByIntegralVector 1 (X x) fun o => (0 : 𝓞 L) * E.w.galoisIntegerLift 1 (X y) o) = X x ∧ ∀ u : 𝓞 L,
      norm2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => u * E.w.galoisIntegerLift 1 (X y) o)))) = norm2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X)) ∧
      norm2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => u * E.w.galoisIntegerLift 1 (X y) o)))) = norm2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q X)) ∧
      pairing2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => u * E.w.galoisIntegerLift 1 (X y) o)))) (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => u * E.w.galoisIntegerLift 1 (X y) o)))) =
        pairing2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X)) (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q X)) := by
  intro κ
  refine ⟨0, ?_⟩
  intro E _ ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _ hm1 _ hmn _ hF hF' _ hxy _ _ ht _ _ _ _ _ _ hAdm hAdmCompanion _ _
    _ _ _
  refine ⟨?_, fun u => ?_⟩
  · funext o
    simp only [zero_mul, shiftByElement, coordReduce_zero, add_zero]
  let b := E.w.galoisConjugateBasis 1
  let Φ : (∀ z, ResidueVector E.w.D (q z)) ≃ (∀ z, ResidueVector E.w.D (q z)) :=
    { toFun := fun v => Function.update v x (v x + coordReduce b (q x) (u * lift2 b (v y)))
      invFun := fun v => Function.update v x (v x - coordReduce b (q x) (u * lift2 b (v y)))
      left_inv := fun v => by
        funext z
        by_cases hz : z = x
        · subst hz; simp [Function.update_of_ne (Ne.symm hxy)]
        · simp [Function.update_of_ne hz]
      right_inv := fun v => by
        funext z
        by_cases hz : z = x
        · subst hz; simp [Function.update_of_ne (Ne.symm hxy)]
        · simp [Function.update_of_ne hz] }
  set X' := Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => u * E.w.galoisIntegerLift 1 (X y) o) with hX'
  have hW : (fun o z => X' z o) = fun o => Φ (fun z => X z o) := by
    funext o z
    by_cases hz : z = x
    · subst hz; simp [X', Φ, shiftByElement, b]
    · simp [X', Φ, Function.update_of_ne hz]
  have hJ' : Uniform2 (fun o z => X' z o) := by
    rw [hW]; exact Locality.nondegenerate_comp_equiv hAdmCompanion Φ
  obtain ⟨g, hg⟩ := Uniform2.conj hAdmCompanion hJ'
  have hMapXEq : ∀ z, rename2 g (X z) = X' z := fun z => by
    funext o
    exact congrFun (congrFun hg o) z
  have hU : ∀ z, Uniform2 (X z) := (nondegenerate_family_iff.1 hAdmCompanion).1
  have hsum : ∀ a : ι → GaloisWeightFamily L, (∀ z, ShiftChainCondition E.w E.sc E.depth6 E.B m (a z)) → E.combinedOutput a q X' = g • E.combinedOutput a q X := by
    intro a ha
    unfold ZeroDensityData2.combinedOutput
    rw [renaming_smul_finset_box_sum]
    congr 1
    funext z
    rw [← hMapXEq z]
    exact (E.ℛ.eqv (ha z) (hAdm z) g (X z) (hU z)).symm
  have hBoundedFamily : ∀ f : DepthProfile L, (∀ τ j, f τ j ≤ m) → ShiftChainCondition E.w E.sc E.depth6 E.B m (E.weightLevelSet f) := fun f hf =>
    ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, SliceDecomposition.hMapLevels E hf⟩
  have h1 := hsum (fun z => E.weightLevelSet (F (t z).1)) fun z => hBoundedFamily _ (hF.2.2 _ (ht z).1)
  have h2 := hsum (fun z => E.weightLevelSet (F' (t z).2)) fun z => hBoundedFamily _ (hF'.2.2 _ (ht z).2)
  rw [h1, h2, transfer_smul_renaming, transfer_smul_renaming, norm_renaming_smul, norm_renaming_smul, gram_renaming_smul2]
  exact ⟨rfl, rfl, rfl⟩

end ZetaTheory.ZeroDensityData2.StageChainComparisons

end
