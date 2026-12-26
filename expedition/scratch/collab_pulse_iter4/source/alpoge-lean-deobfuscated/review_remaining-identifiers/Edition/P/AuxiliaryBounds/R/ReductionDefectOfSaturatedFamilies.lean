/- Reading edition
Defines a product of powered linear forms and relates its multiplication matrices to
reductions modulo primes, then bounds the reduction defect of saturated families by a
summable prime-weighted function.
-/

module
public import P.AuxiliaryBounds.E.ExpansionHeightCostEstimates
public import P.AuxiliaryBounds.R.ReductionDefectAndFiberNorms
public import P.ZeroEstimates.R.ReductionOfExtremesAndTensorSums
public import P.AuxiliaryBounds.S.StackedSubobjectReductions
public import P.AuxiliaryBounds.W.WeightedSectionDefectSummation
public import P.AuxiliaryBounds.S.StackedShiftTauCostBounds
public import P.Auxiliary.S.StackedShiftMatricesForJets
public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
public import P.Auxiliary.S.SectionFiltrationFromData
public import P.Auxiliary.G.GradedShiftSpanSaturation
public import P.Auxiliary.G.GradedProductCompatibility

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts.ReductionErrors
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

namespace ReductionDefect

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

def productLinearPolynomial {k : ℕ} (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) : (𝓞 L)[X] :=
  ∏ v, LocalModels.linearForm (mappedLift v) 0 ^ (2 * R v)

theorem linearForm_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) :
    (LocalModels.linearForm g 0).map φ = LocalModels.linearForm (g.map φ) 0 := by
  simp [LocalModels.linearForm, Matrix.map_apply]

theorem multMatrix_productPolynomial_cast {k : ℕ} (E : h.ExpansionData k) (e e' : ℕ) :
    LocalModels.multMatrix E.productPolynomial_mul e e' = toF (LocalModels.multMatrix (productLinearPolynomial E.mappedLift E.R) e e') := by
  show _ = (LocalModels.multMatrix (productLinearPolynomial E.mappedLift E.R) e e').map (algebraMap (𝓞 L) L)
  rw [LocalModels.map_multMatrix]
  congr 1
  simp only [LocalModels.Data2.productPolynomial_mul, productLinearPolynomial, Polynomial.map_prod, Polynomial.map_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [E.cast v, linearForm_map]

theorem multMatrix_map_reduction {k : ℕ} (E : h.ExpansionData k) (q : Place2 L) (E' : LocalModels.Data2 (h.A.res q.1.P).M k)
    (hE : E.IsReduction q E') (e e' : ℕ) :
    (LocalModels.multMatrix (productLinearPolynomial E.mappedLift E.R) e e').map q.1.ι = LocalModels.multMatrix E'.productPolynomial_mul e e' := by
  obtain ⟨hg, -, hR⟩ := hE
  rw [LocalModels.map_multMatrix]
  congr 1
  simp only [LocalModels.Data2.productPolynomial_mul, productLinearPolynomial, Polynomial.map_prod, Polynomial.map_pow, hR]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hg v, linearForm_map]

theorem toF_intMatrix_eq_cast {κ κ' : Type} (t : Matrix κ' κ ℤ) :
    (toF (toCoordPolynomial t : Matrix κ' κ (𝓞 L)) : Matrix κ' κ L) = intMatrixCast L t := by
  ext i j
  simp [toF, toCoordPolynomial, intMatrixCast]

theorem intMatrix_map_eq_cast {P : Nat.Primes} (ι : 𝓞 L →+* algClosureZMod P) {κ κ' : Type} (t : Matrix κ' κ ℤ) :
    (toCoordPolynomial t : Matrix κ' κ (𝓞 L)).map ι = intMatrixCast (algClosureZMod P) t := by
  ext i j
  simp [toCoordPolynomial, intMatrixCast]

theorem red_stack_sections_le_stack_reduced_sections {k : ℕ} (E : h.ExpansionData k) (q : Place2 L) (E' : LocalModels.Data2 (h.A.res q.1.P).M k)
    (hE : E.IsReduction q E') (e : ℕ) (J : Type) [Fintype J] [DecidableEq J] :
    (h.res q).red (SubmoduleModel.Sub.stack fun _ : J => E.sectionSubmodule e) ≤ SubmoduleModel.Sub.stack fun _ : J => E'.sectionSubmodule e := by
  rw [SubmoduleModel.Sub.pi_eq_finset_inf_comap, SubmoduleModel.Sub.pi_eq_finset_inf_comap]
  refine Finset.le_inf fun j _ => ?_
  have h1 : (h.res q).red (Finset.univ.inf fun j : J => (E.sectionSubmodule e).comap2 (selectionMatrix L fun i : Fin e => (i, j))) ≤
      (h.res q).red ((E.sectionSubmodule e).comap2 (selectionMatrix L fun i : Fin e => (i, j))) :=
    (h.res q).red.monotone (Finset.inf_le (Finset.mem_univ j))
  have h2 : (selectionMatrix L fun i : Fin e => (i, j)) = toF (selectionMatrix (𝓞 L) fun i : Fin e => (i, j)) := by
    rw [toF, selection_map]
  rw [h2] at h1
  refine h1.trans (((h.res q).red_inf_comap_le _ _).trans ?_)
  rw [selection_map]
  exact SubmoduleModel.Sub.comap_mono2 _ (h.red_sections_le E q E' hE e)

theorem generated_sections_of_finite_basic {k : ℕ} (E : h.ExpansionData k) (e : ℕ) : h.W.Generated (E.sectionSubmodule e) := by
  unfold LocalModels.Data2.sectionSubmodule
  exact LocalModels.Determinant2.generated_iInf fun v =>
    SubmoduleModel.Generated.map _ (LocalModels.FiltrationTheory2.generated_sigma_tensor2 fun _ => (E.fin v).2 _)

theorem reduction_rel_le_tau {k : ℕ} (E : h.ExpansionData k) (e : ℕ) (he : e ≤ 2 * E.degree2) (q : Place2 L)
    (E' : LocalModels.Data2 (h.A.res q.1.P).M k) (hE : E.IsReduction q E')
    (hfin : (h.matrixBlock q).tau2 (toCoordPolynomial (PrimeDefects2.stackedShiftMatrix e (e + 2 * E.degree2)) : Matrix _ _ (𝓞 L))
      (SubmoduleModel.Sub.stack fun _ : Fin (e + 2 * E.degree2 - e + 1) => E.sectionSubmodule e) ≠ ∞) :
    ValuedLattice.rel ((h.res q).red (E.shiftPreimageFamily e e)) (E'.shiftPreimageFamily e e) ≤
      ((h.matrixBlock q).tau2 (toCoordPolynomial (PrimeDefects2.stackedShiftMatrix e (e + 2 * E.degree2)) : Matrix _ _ (𝓞 L))
        (SubmoduleModel.Sub.stack fun _ : Fin (e + 2 * E.degree2 - e + 1) => E.sectionSubmodule e)).toReal := by
  have hTotalRadiusEq : E'.degree2 = E.degree2 := by
    show ∑ v, E'.R v = ∑ v, E.R v
    rw [hE.2.2]
  have hm : min e (2 * E.degree2 + 1) = e := by omega
  have hF : E.shiftPreimageFamily e e = (E.shiftSpan e (e + 2 * E.degree2)).comap2 (LocalModels.multMatrix E.productPolynomial_mul e (e + 2 * E.degree2)) := by
    unfold LocalModels.Data2.shiftPreimageFamily
    rw [hm]
  have hF' : E'.shiftPreimageFamily e e = (E'.shiftSpan e (e + 2 * E.degree2)).comap2 (LocalModels.multMatrix E'.productPolynomial_mul e (e + 2 * E.degree2)) := by
    unfold LocalModels.Data2.shiftPreimageFamily
    rw [hTotalRadiusEq, hm]
  have hSectionsEqMapStack : E.shiftSpan e (e + 2 * E.degree2) = (SubmoduleModel.Sub.stack fun _ : Fin (e + 2 * E.degree2 - e + 1) => E.sectionSubmodule e).map
      (toF (toCoordPolynomial (PrimeDefects2.stackedShiftMatrix e (e + 2 * E.degree2)) : Matrix _ _ (𝓞 L))) := by
    rw [PrimeDefects2.shiftSpan_eq_map_stack, toF_intMatrix_eq_cast]
  have s1 : (h.res q).red (E.shiftPreimageFamily e e) ≤
      ((h.res q).red (E.shiftSpan e (e + 2 * E.degree2))).comap2 (LocalModels.multMatrix E'.productPolynomial_mul e (e + 2 * E.degree2)) := by
    rw [hF, multMatrix_productPolynomial_cast, ← multMatrix_map_reduction h E q E' hE]
    exact (h.res q).red_inf_comap_le _ _
  have s2 : ValuedLattice.rel ((h.res q).red (E.shiftPreimageFamily e e)) (E'.shiftPreimageFamily e e) ≤
      ValuedLattice.rel ((h.res q).red (E.shiftSpan e (e + 2 * E.degree2))) (E'.shiftSpan e (e + 2 * E.degree2)) := by
    rw [hF']
    refine (ValuedLattice.rel_mono_left s1 _).trans ?_
    have := MeasuredSystem.rel_comap_le _ (LocalModels.multMatrix E'.productPolynomial_mul e (e + 2 * E.degree2))
      ((h.res q).red (E.shiftSpan e (e + 2 * E.degree2))) (E'.shiftSpan e (e + 2 * E.degree2))
    rw [← FiniteRankModel.rel_toReal, ← FiniteRankModel.rel_toReal]
    exact ENNReal.toReal_mono (FiniteRankModel.rel_ne_top _ _) this
  have hReducedStackMapEq : ((h.res q).red (SubmoduleModel.Sub.stack fun _ : Fin (e + 2 * E.degree2 - e + 1) => E.sectionSubmodule e)).map
      ((toCoordPolynomial (PrimeDefects2.stackedShiftMatrix e (e + 2 * E.degree2)) : Matrix _ _ (𝓞 L)).map q.1.ι) ≤ E'.shiftSpan e (e + 2 * E.degree2) := by
    rw [PrimeDefects2.shiftSpan_eq_map_stack, intMatrix_map_eq_cast]
    exact SubmoduleModel.Sub.map_mono2 _ (red_stack_sections_le_stack_reduced_sections h E q E' hE e _)
  have hMatrixReduction := (h.res q).mapImage (toCoordPolynomial (PrimeDefects2.stackedShiftMatrix e (e + 2 * E.degree2)) : Matrix _ _ (𝓞 L))
    (SubmoduleModel.Sub.stack fun _ : Fin (e + 2 * E.degree2 - e + 1) => E.sectionSubmodule e)
  refine s2.trans ((ValuedLattice.rel_anti_right _ hReducedStackMapEq).trans ?_)
  rw [← FiniteRankModel.rel_toReal, hSectionsEqMapStack]
  exact ENNReal.toReal_mono hfin hMatrixReduction

end ReductionDefect

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

open ReductionDefect in
theorem exists_reduction_defect_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ExpansionData k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.degree2 →
    ∃ g : Place2 L → ℝ, (∀ q, 0 ≤ g q) ∧ (∀ s : Finset (Place2 L), ∑ q ∈ s, g q * h.logPrimeWeight q ≤ scaledExpansionCost h c E 1) ∧
      ∀ (q : Place2 L) (E' : LocalModels.Data2 (h.A.res q.1.P).M k), E.IsReduction q E' →
        ValuedLattice.rel ((h.res q).red (E.shiftPreimageFamily e e)) (E'.shiftPreimageFamily e e) ≤ g q := by
  obtain ⟨c, hc, hcSpec⟩ := exists_scaled_cost_tau_bound h
  refine ⟨c, hc, fun {k} E e he1 heLeTwiceRadius => ?_⟩
  have hX : h.W.Generated (SubmoduleModel.Sub.stack fun _ : Fin (e + 2 * E.degree2 - e + 1) => E.sectionSubmodule e) :=
    generated_stack h _ fun _ => generated_sections_of_finite_basic h E e
  obtain ⟨hfin, hsum⟩ := tau_ne_top_and_weighted_sum_le h (toCoordPolynomial (PrimeDefects2.stackedShiftMatrix e (e + 2 * E.degree2)) : Matrix _ _ (𝓞 L)) _ hX
  exact ⟨fun q => _, fun q => ENNReal.toReal_nonneg, fun s => (hsum s).trans (hcSpec E e he1 heLeTwiceRadius),
    fun q E' hE => reduction_rel_le_tau h E e heLeTwiceRadius q E' hE (hfin q)⟩

end ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts.ReductionErrors
