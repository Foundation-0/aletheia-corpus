/- Reading edition
Expresses each increase in section dimension as a relative dimension and bounds their sum
over reductions at a prime by a scaled local map defect.
-/

import P.NumberFields.G.GenericFiberReductionEstimatesPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace SectionDimensionDefectBound

section Over
variable {A₀ : ArithmeticModel} {F : Type} [Field F] [NumberField F] (B : ArithmeticModel2 A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem intMatrixCast_map_reduction (π : Pair F) (t : Matrix κ ι ℤ) : (intMatrixCast (𝓞 F) t).map π.upper_companion = intMatrixCast (algClosureZMod π.1) t := by
  ext i j
  simp [intMatrixCast]

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem univariateOver_intMatrixCast2 (t : Matrix κ ι ℤ) : toFieldMatrix (intMatrixCast (𝓞 F) t) = intMatrixCast F t := by
  ext i j
  simp [intMatrixCast, toFieldMatrix]

theorem red_map_le_red_map (π : Pair F) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    (B.red π S).map (intMatrixCast _ t) ≤ B.red π (S.map (intMatrixCast F t)) := by
  simpa only [intMatrixCast_map_reduction, univariateOver_intMatrixCast2] using B.red_sub2 π (intMatrixCast (𝓞 F) t) S

theorem red_top (π : Pair F) : B.red π (⊤ : B.M.Sub ι) = ⊤ :=
  FiniteRankModel.eq_of_le_of_dim_le le_top (by rw [B.dim_red, FiniteRankModel.dim_top, FiniteRankModel.dim_top, B.mass, (A₀.res π.1).mass])

omit [Fintype ι] [Fintype κ] in
private theorem intMatrixCast_coordinateMatrix (R : Type) [CommRing R] (f : κ → ι) : intMatrixCast R (coordinateMatrix ℤ f) = coordinateMatrix R f :=
  coordinateMatrix_map (Int.castRingHom R) f

omit [Fintype ι] [Fintype κ] in
private theorem intMatrixCast_coordinateMatrix_transpose (R : Type) [CommRing R] (f : κ → ι) :
    intMatrixCast R (coordinateMatrix ℤ f).transpose = (coordinateMatrix R f).transpose := by
  rw [← intMatrixCast_coordinateMatrix R]
  rfl

private theorem sigmaTensor_eq_inf_comap {K : Type} [Field K] {M : FiniteRankModel.{0} K} (U : ι → M.Sub Unit) :
    LocalModels.productSub U = Finset.univ.inf fun j => (U j).comap2 (coordinateMatrix K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

open SubmoduleModel.Sub in
theorem red_sigmaTensor (π : Pair F) (U : ι → B.M.Sub Unit) :
    B.red π (LocalModels.productSub U) = LocalModels.productSub fun j => B.red π (U j) := by
  classical
  rw [sigmaTensor_eq_inf_comap, sigmaTensor_eq_inf_comap]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (inf_comap_le_of_sum_eq_one _ _ (sum_coordinate_projection_eq_one _ ι) fun j => ?_)
  · rw [← intMatrixCast_coordinateMatrix]
    exact map_le_iff_le_comap3.1 ((red_map_le_red_map B π (coordinateMatrix ℤ fun _ : Unit => j) _).trans
      ((B.red π).monotone (map_le_iff_le_comap3.2 (intMatrixCast_coordinateMatrix F _ ▸ Finset.inf_le hj))))
  · rw [← intMatrixCast_coordinateMatrix_transpose]
    exact (red_map_le_red_map B π (coordinateMatrix ℤ fun _ : Unit => j).transpose _).trans
      ((B.red π).monotone (intMatrixCast_coordinateMatrix_transpose F _ ▸ map_coordinate_le_inf_comap U j))

theorem reduce_lam {k : ℕ} (π : Pair F) (z : Fin k → B.M.F) (R : Fin k → ℕ) :
    B.red π (SupportReduction.lam z R) = SupportReduction.lam (fun v => B.restrictValue π (z v)) R := by
  rw [SupportReduction.lam, SupportReduction.lam, red_sigmaTensor]
  rfl
end Over

variable (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k)

theorem generated_top_block_sum_lam (e : ℕ) : A.B.Generated ((⊤ : A.M.Sub (Fin e)).blockSum (SupportReduction.lam E.z E.R)) :=
  SubmoduleModel.Generated.blockSum (SubmoduleModel.Generated.top _) (by
    rw [SupportReduction.lam, sigmaTensor_eq_inf_comap]
    exact SubmoduleModel.Generated.finset_inf _ fun i _ => ((E.fin i.1).2 _).comap _)

theorem section_dim_sub_eq_rel_reduction (π : A.pairConsistencyIndicator) (E' : LocalModels.Data2 (A.A₀.res π.1).M k) (h : E.IsReduction π E') (e : ℕ) :
    FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e) =
      ((A.A₀.res π.1).M.rel
        (A.B.red π (((⊤ : A.M.Sub (Fin e)).blockSum (SupportReduction.lam E.z E.R)).map
          (intMatrixCast A.F (SupportReduction.binomialRowFactor (SupportReduction.co E.mappedLift E.R e)))))
        ((A.B.red π ((⊤ : A.M.Sub (Fin e)).blockSum (SupportReduction.lam E.z E.R))).map
          (intMatrixCast _ (SupportReduction.binomialRowFactor (SupportReduction.co E.mappedLift E.R e))))).toReal := by
  have hΓ := SupportReduction.sections_eq_iInf_branchSpace E.toData2 E.cast E.one e
  have hRedEq : E'.sectionSubmodule e = (A.B.red π (SupportReduction.lam E.z E.R)).comap2 (intMatrixCast _ (SupportReduction.co E.mappedLift E.R e)) := by
    rw [SupportReduction.sections_eq_iInf_branchSpace E' h.1 E.one, reduce_lam, h.2.2, funext h.2.1]
  have g₁ := SupportReduction.dim_graph_eq_dim_comap (intMatrixCast A.F (SupportReduction.co E.mappedLift E.R e)) (SupportReduction.lam E.z E.R)
  have g₂ := SupportReduction.dim_graph_eq_dim_comap (intMatrixCast (algClosureZMod π.1) (SupportReduction.co E.mappedLift E.R e))
    (A.B.red π (SupportReduction.lam E.z E.R))
  unfold SupportReduction.evalGraphClosure at g₁ g₂
  rw [← SupportReduction.cast_graph_matrix] at g₁ g₂
  have below := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast A.F (SupportReduction.binomialRowFactor (SupportReduction.co E.mappedLift E.R e)))
    ((⊤ : A.M.Sub (Fin e)).blockSum (SupportReduction.lam E.z E.R))
  have above := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast (algClosureZMod π.1) (SupportReduction.binomialRowFactor (SupportReduction.co E.mappedLift E.R e)))
    (A.B.red π ((⊤ : A.M.Sub (Fin e)).blockSum (SupportReduction.lam E.z E.R)))
  have sum : A.B.red π ((⊤ : A.M.Sub (Fin e)).blockSum (SupportReduction.lam E.z E.R)) =
      (⊤ : (A.A₀.res π.1).M.Sub (Fin e)).blockSum (A.B.red π (SupportReduction.lam E.z E.R)) := by
    rw [A.B.red_add, red_top]
  rw [FiniteRankModel.rel_toReal_eq_dim_sub (red_map_le_red_map A.B π _ _), A.B.dim_red, hΓ, hRedEq, ← g₁, ← g₂]
  rw [A.B.dim_red] at above
  rw [sum] at above
  rw [sum]
  linarith

end SectionDimensionDefectBound

open SectionDimensionDefectBound in
theorem section_dimension_defect_bound : SectionDimensionDefectBound := by
  intro A k E P s E' e h
  have hTauSpec := fun τ (hτ : τ ∈ s) => section_dim_sub_eq_rel_reduction A E ⟨P, τ⟩ (E' τ) (h τ hτ) e
  refine ⟨fun τ hτ => sub_nonneg.1 ((hTauSpec τ hτ).trans_ge ENNReal.toReal_nonneg), ?_⟩
  have bound := A.B.red_shift_bounds P s (SupportReduction.binomialRowFactor (SupportReduction.co E.mappedLift E.R e))
    ((⊤ : A.M.Sub (Fin e)).blockSum (SupportReduction.lam E.z E.R))
  rw [← ArithmeticModel2.localMapDefect] at bound
  have fin : A.B.localMapDefect P (SupportReduction.binomialRowFactor (SupportReduction.co E.mappedLift E.R e))
      ((⊤ : A.M.Sub (Fin e)).blockSum (SupportReduction.lam E.z E.R)) ≠ ∞ := by
    have sum := A.dg.summable (SupportReduction.binomialRowFactor (SupportReduction.co E.mappedLift E.R e)) _ (generated_top_block_sum_lam A E e)
    have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => FiniteRankModel.rel_ne_top _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  rw [Finset.sum_congr rfl hTauSpec, LocalExpansionData.dim]
  exact real

end ArithmeticCore.NumberFields.BoxEstimates.Lengths
