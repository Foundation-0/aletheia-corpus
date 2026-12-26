/- Reading edition
Defines weight vectors and an index twisted grading, then shows torus actions
geometrically approximate binomially transformed shell data and that the twisted shells
cancel on steps.
-/

module
public import P.Zeta.G.GradingEventualProperties
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.Zeta.C.CumulativeTorusProducts
public import P.Zeta.T.TranslatedConeAsFrameComb
public import P.Zeta.S.ScaledShearFrames
public import P.Zeta.P.PackedStageTorusIdentities
public import P.Zeta.D.DimPreservingUnitAction
public import P.Zeta.G.GradedConeIdentification
public import P.Zeta.R.RelativeTangentCancellation
public import P.CoordinateModels.L.LowBlocksTamenessAndLogIndices

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ)

def basisCoordForms (r : ℕ) : Fin (r + 1) → SampleDomain → ZMod (p ^ (m + 1)) := fun l => coordForm ι (basisVector l : LevelVector p m)

def onesWeightVector (r : ℕ) : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) 1

def indexWeightVector (r : ℕ) : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ)

def indexTwistedGrading (r : ℕ) : GradingRep W.M := (X.leftComponent (-indexWeightVector r)).map hφ

namespace TorusTwistApproximation

theorem hasGeometricApproximation_of_close {L : Type} [CompleteValuedLattice L] {x x' : ℕ → Filtration2 L} {y : Filtration2 L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, ControlledApprox (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : IsControlledLimit p x' y) :
    IsControlledLimit p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', (hc.and hc').mono fun D hD => ?_⟩
  rw [add_div]
  exact hD.1.trans hD.2

theorem columnTorusCompatibility_of_admissible {ξ : WittMatrixFiltrationFamily W (m + 1)} (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) (l : Fin (r + 1)) :
    IsCompatibleCoordinateGrading (S.primePowerCombination (indicatorWeight U) (m + 1)) ξ (basisCoordForms ι r) l ((X.coordGrading l).map hφ) := by
  obtain ⟨N, hN, hNSpec, hdn⟩ := hξ.1.2 ι Fin.valEmbedding l (Pi.single l 1) (by simp)
  have hsum : (∑ k : Fin (r + 1), (Pi.single l 1 : Fin (r + 1) → ZMod (p ^ (m + 1))) k •
      (basisVector (Fin.valEmbedding k) : LevelVector p m)) = basisVector (l : ℕ) := by
    simp [Pi.single_apply, ite_smul]
  have hUpdateEq : Function.update (fun k : Fin (r + 1) => coordForm ι (basisVector (Fin.valEmbedding k) : LevelVector p m)) l
      (coordForm ι (∑ k : Fin (r + 1), (Pi.single l 1 : Fin (r + 1) → ZMod (p ^ (m + 1))) k •
        (basisVector (Fin.valEmbedding k) : LevelVector p m))) = basisCoordForms ι r := by
    rw [hsum]
    funext k
    by_cases hk : k = l
    · subst hk
      simp [basisCoordForms]
    · simp [Function.update_of_ne hk, basisCoordForms]
  rw [hUpdateEq] at hN
  have hNe : N = (X.coordGrading l).map hφ := by
    apply GradingRep.ext
    · rw [hNSpec, hsum]
      show _ = FiniteRankModel.mapFiltration φ (hφ Unit) (X.coordGrading (l : ℕ)).up
      rw [X.coordGrading_up]
      exact (hX _ (Or.inl (Submodule.fg_span_singleton _))).symm
    · rw [hdn]
      show _ = FiniteRankModel.mapFiltration φ (hφ Unit) (X.coordGrading (l : ℕ)).down2
      rw [X.coordGrading_down]
      exact (hX _ (Or.inr (cofinite_hyp _ _))).symm
  exact hNe ▸ hN

theorem torus_action_approximates_binomial {ξ : WittMatrixFiltrationFamily W (m + 1)} (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) (s : (PrimeFieldClosure p)ˣ)
    (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0) (j : ℕ) (hj : j ≤ r + 1) :
    IsControlledLimit p (fun D => unitAction2 (TranslationTorus.cumulativeTorusProduct (fun l => (X.coordGrading l).map hφ) p D (inverseFrobeniusUnit2 D s) j) •
        ξ (basisCoordForms ι r) (pascalShiftMatrix r (1 : WittRing2 p)) a)
      (ξ (basisCoordForms ι r) (TranslationTorus.scaledShearMatrix r (WittVector.teichmuller p (s : PrimeFieldClosure p)) j) a) := by
  have ht : IsUnit (WittVector.teichmuller p (s : PrimeFieldClosure p)) := s.isUnit.map (WittVector.teichmuller p)
  induction j with
  | zero =>
    have h0 : TranslationTorus.scaledShearMatrix r (WittVector.teichmuller p (s : PrimeFieldClosure p)) 0 = pascalShiftMatrix r (1 : WittRing2 p) := by
      ext i l
      simp [TranslationTorus.scaledShearMatrix]
    refine ⟨0, Filter.Eventually.of_forall fun D => ?_⟩
    simp only [TranslationTorus.cumulativeTorusProduct, map_one, one_smul, h0, zero_div]
    exact ControlledApprox.refl2 _ le_rfl
  | succ j ih =>
    have hJLtSuccR : j < r + 1 := by omega
    obtain ⟨c, hc⟩ := ih (by omega)
    have hTeichmullerAux := (columnTorusCompatibility_of_admissible S ι hφ hξ hX ⟨j, hJLtSuccR⟩).2
      (TranslationTorus.scaledShearMatrix r (WittVector.teichmuller p (s : PrimeFieldClosure p)) j) a (s ^ j)
      (TranslationTorus.scaled_shear_is_frame ht j)
    have hPowerAtJ : scaleTeichmullerColumn (⟨j, hJLtSuccR⟩ : Fin (r + 1)) (s ^ j)
        (TranslationTorus.scaledShearMatrix r (WittVector.teichmuller p (s : PrimeFieldClosure p)) j) =
        TranslationTorus.scaledShearMatrix r (WittVector.teichmuller p (s : PrimeFieldClosure p)) (j + 1) := by
      ext i l
      simp only [scaleTeichmullerColumn, TranslationTorus.scaledShearMatrix, Matrix.of_apply]
      by_cases hl : (l : ℕ) = j
      · have hl' : l = ⟨j, hJLtSuccR⟩ := Fin.ext hl
        subst hl'
        simp [Units.val_pow_eq_pow_val, map_pow]
      · have hl' : l ≠ ⟨j, hJLtSuccR⟩ := fun h => hl (by simp [h])
        have hlt : ((l : ℕ) < j + 1) ↔ ((l : ℕ) < j) := by omega
        simp only [hl', if_false, hlt]
    rw [hPowerAtJ] at hTeichmullerAux
    refine hasGeometricApproximation_of_close ⟨c, hc.mono fun D hD => ?_⟩ hTeichmullerAux
    have hSuccExpansion : TranslationTorus.cumulativeTorusProduct (fun l => (X.coordGrading l).map hφ) p D (inverseFrobeniusUnit2 D s) (j + 1) =
        ((X.coordGrading j).map hφ).tor p D (inverseFrobeniusUnit2 D (s ^ j)) *
          TranslationTorus.cumulativeTorusProduct (fun l => (X.coordGrading l).map hφ) p D (inverseFrobeniusUnit2 D s) j := by
      simp [TranslationTorus.cumulativeTorusProduct, inverseFrobeniusUnit2, map_pow]
    rw [hSuccExpansion, map_mul, mul_smul]
    exact ControlledApprox.smul _ hD

end TorusTwistApproximation

open TorusTwistApproximation in
theorem twisted_grading_approximates_shell (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) {ξ : WittMatrixFiltrationFamily W (m + 1)}
    (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsTruncatedAntitone (m + 1) c) (s : (PrimeFieldClosure p)ˣ) :
    IsControlledLimit p (fun D => unitAction2 ((indexTwistedGrading hφ (X := X) r).tor p D (inverseFrobeniusUnit2 D s))⁻¹ •
        finiteShellPoint S (m + 1) (windowProfileFamily2 c U) (fun ω α => basisCoordForms ι r α ω) 1)
      (ξ (basisCoordForms ι r) (pascalShiftMatrix r (WittVector.teichmuller p (s : PrimeFieldClosure p))) (shiftIncrement (m + 1) c)) := by
  have ht : IsUnit (WittVector.teichmuller p (s : PrimeFieldClosure p)) := s.isUnit.map (WittVector.teichmuller p)
  obtain ⟨y, hy, hyΦ⟩ := TranslationTorus.exists_eventual_family_lift S ι hφ hU hUI ok hX hc
  have hMapFiltEq : mapFilt hφ y = finiteShellPoint S (m + 1) (windowProfileFamily2 c U) (fun ω α => basisCoordForms ι r α ω) 1 := hyΦ
  have hstart : finiteShellPoint S (m + 1) (windowProfileFamily2 c U) (fun ω α => basisCoordForms ι r α ω) 1 =
      ξ (basisCoordForms ι r) (pascalShiftMatrix r (1 : WittRing2 p)) (shiftIncrement (m + 1) c) :=
    TranslationTorus.translated_cone_eq_frame_comb S ι hU hUI hξ hc
  have hfin : ξ (basisCoordForms ι r) (TranslationTorus.scaledShearMatrix r (WittVector.teichmuller p (s : PrimeFieldClosure p)) (r + 1))
      (shiftIncrement (m + 1) c) = ξ (basisCoordForms ι r) (pascalShiftMatrix r (WittVector.teichmuller p (s : PrimeFieldClosure p))) (shiftIncrement (m + 1) c) :=
    TranslationTorus.frame_comb_scaled_shear_eq_translation S ι hξ ht (shiftIncrement (m + 1) c)
  have hchain := torus_action_approximates_binomial S ι hφ hξ hX s (shiftIncrement (m + 1) c) (r + 1) le_rfl
  rw [hfin] at hchain
  obtain ⟨c₀, hc₀⟩ := TranslationTorus.packed_stages_neg_index_inv X r hy (fun D => inverseFrobeniusUnit2 D s)
  refine hasGeometricApproximation_of_close ⟨c₀, hc₀.mono fun D hD => ?_⟩ hchain
  have h1 := (approx_mapFilt_iff hφ).2 (hD ())
  rw [mapFilt_unitAction, mapFilt_unitAction, hMapFiltEq, map_inv, GradingRep.map_tor _ hφ, TranslationTorus.cumulative_torus_product_map hφ, hstart] at h1
  rw [hstart]
  exact h1

theorem twisted_grading_up_eq (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) :
    (indexTwistedGrading hφ (X := X) r).down2 =
        finiteShellPoint S (m + 1) (fun i => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms ι r α ω) 0 ∧
      (indexTwistedGrading hφ (X := X) r).down2 = infinityShellPoint S (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms ι r α ω) := by
  have hdn : (indexTwistedGrading hφ (X := X) r).down2 = FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (indexWeightVector r)).up := by
    show FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (-indexWeightVector r)).down2 = _
    rw [X.gradingOf_neg]
    rfl
  have hb : finiteShellPoint S (m + 1) (fun i => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U))
      (fun ω α => basisCoordForms ι r α ω) 0 = FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (indexWeightVector r)).up :=
    TranslationTorus.cone_sum_eq_graded_up S ι hφ hU hUI ok hX (fun i => (i : ℕ))
  have hinf : infinityShellPoint S (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms ι r α ω) =
      finiteShellPoint S (m + 1) (fun i => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms ι r α ω) 0 := by
    unfold infinityShellPoint finiteShellPoint binomialMatrix
    have hUT : (descendingProfileFamily r (m + 1) (indicatorWeight U) ∘ Fin.rev) = fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U) := by
      funext i
      have hi : r - (r + 1 - ((i : ℕ) + 1)) = (i : ℕ) := by omega
      simp only [Function.comp, descendingProfileFamily, Fin.val_rev, hi]
    rw [hUT]
    congr 1
    funext ω
    simp [pascalShiftMatrix_zero]
  exact ⟨hdn.trans hb.symm, hdn.trans (hb.symm.trans hinf.symm)⟩

theorem twisted_grading_down_eq (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) :
    (indexTwistedGrading hφ (X := X) r).up ⊞₂ finiteShellPoint S (m + 1) (constantProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms ι r α ω) 0 =
      finiteShellPoint S (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms ι r α ω) 0 := by
  have hV : finiteShellPoint S (m + 1) (constantProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms ι r α ω) 0 =
      FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r : ℕ) : ℤ))).up :=
    TranslationTorus.cone_sum_eq_graded_up S ι hφ hU hUI ok hX (fun _ => r)
  have hUt : finiteShellPoint S (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms ι r α ω) 0 =
      FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r - (l : ℕ) : ℕ) : ℤ))).up :=
    TranslationTorus.cone_sum_eq_graded_up S ι hφ hU hUI ok hX (fun l => r - (l : ℕ))
  have hk : -indexWeightVector r + ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r : ℕ) : ℤ) =
      ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r - (l : ℕ) : ℕ) : ℤ) := by
    rw [indexWeightVector, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finsupp.single_sub, Nat.cast_sub (Nat.lt_succ_iff.mp l.2)]
  rw [hV, hUt, ← hk, grading_up_add X, FiniteRankModel.isoTransfer_add]
  rfl

theorem shells_cancel_on_steps (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsTruncatedAntitone (m + 1) c) :
    Filtration2.CancelsOnSteps (finiteShellPoint S (m + 1) (constantProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms ι r α ω) 0)
        (FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (-((r : ℤ) • onesWeightVector r))).up)
        (finiteShellPoint S (m + 1) (windowProfileFamily2 c U) (fun ω α => basisCoordForms ι r α ω) 1) ∧
      Filtration2.CancelsOnSteps (finiteShellPoint S (m + 1) (constantProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms ι r α ω) 0)
        (FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (-((r : ℤ) • onesWeightVector r))).up) (indexTwistedGrading hφ (X := X) r).up :=
  TranslationTorus.relative_tangent_cancels_translated S ι hφ hU hUI ok hX hc

end ZetaTheory.ProjectiveLineShells
