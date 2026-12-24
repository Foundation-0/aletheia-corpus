/- Reading edition
Shows how product sections, generated families and generic fibers behave under
endomorphisms, dimension-preserving maps, coordinate changes by invertible matrices and
embeddings of index data.
-/

module
public import P.Auxiliary.I.IntegralStepDataRebounding
public import P.Auxiliary.E.EndomorphismImagesOfSubobjects
import P.Auxiliary.G.GradedFamilySaturationByLinearProducts

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace LocalModels
namespace BoundedSubmoduleSystem
open SubmoduleModel SubmoduleModel.Sub
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K} {k k' : ℕ}

private theorem sigmaTensor_mapEnd_le {f : M.toSubmoduleModel.endomorphismAlgebra} {J : Type} [Fintype J] {A B : J → M.Sub Unit}
    (h : ∀ j, (A j).mapEnd f ≤ B j) : (productSub A).mapEnd f ≤ productSub B :=
  endoMap_le_iff.2 fun x hx =>
    (mem_sigmaTensor_iff _ _).2 fun j => endoMap_le_iff.1 (h j) (fun _ => x j) ((mem_sigmaTensor_iff _ _).1 hx j)

private theorem app_sigma_tensor {φ : M.toSubmoduleModel.Hom N.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (productSub A) = productSub fun j => φ.app Unit (A j) := by
  unfold productSub; rw [hφ.app_iInf]; exact iInf_congr fun j => φ.comapComm _ _

theorem product_embed_eq {D : Data2 M k} {D' : Data2 M k'} {e : Fin k ↪ Fin k'} {q : Fin k → ℤ}
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).translate2 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (hR : ∀ v, (D'.R (e v) : ℤ) = D.R v + q v)
    (hSizePos2 : ∀ w ∉ Set.range e, D'.R w = 0) (n : ℕ) : D'.sectionSubmodule n = D.sectionSubmodule n := by
  have hFilteredWindowEq : ∀ v, filteredWindow (D'.g (e v)) (component2 D' (e v)) n = filteredWindow (D.g v) (component2 D v) n := fun v => by
    obtain ⟨c, hc⟩ := hg v
    have hl : component2 D' (e v) = component2 D v := funext fun j => by
      have : (D'.R (e v) : ℝ) = D.R v + q v := by exact_mod_cast hR v
      simp only [component2, hz, Filtration2.step_translate, this]; congr 1; ring
    rw [symPowFamily_eq_of_row_smul (D.det v) (D'.det _) hc (monotone_shifted_step D' _), hl]
  ext x
  simp only [mem_sections_iff_forall]
  refine ⟨fun h v => hFilteredWindowEq v ▸ h (e v), fun h w => ?_⟩
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact (hFilteredWindowEq v).symm ▸ h v
  · rw [symPowFamily_top (D'.det w) fun j => by simp [component2, h0 w hw, hSizePos2 w hw, Filtration2.zero_step]]
    trivial

theorem product_changeCoordinates {D D' : Data2 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (n : ℕ) : D'.sectionSubmodule n = (D.sectionSubmodule n).map (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) n) := by
  simp only [Data2.sectionSubmodule, hg, hz, hR, symPowMatrix_mul, ← Sub.map_map2, LinearProducts.map_symPow_eq_comap_inv2 γ,
      FiniteRankModel.comap_iInf2]

theorem saturatedFamily_hom_map {φ : M.toSubmoduleModel.Hom N.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {D : Data2 M k} {D' : Data2 N k} (hg : D'.g = D.g)
    (hz : ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR : D'.R = D.R) (e e' : ℕ) :
    D'.shiftPreimageFamily e e' = φ.app _ (D.shiftPreimageFamily e e') := by
  have hG : ∀ n, D'.sectionSubmodule n = φ.app _ (D.sectionSubmodule n) := fun n => by
    simp only [Data2.sectionSubmodule, hφ.app_iInf, φ.mapComm, app_sigma_tensor hφ, hz, hg, hR]
  have hTotalRadiusEq : D'.degree2 = D.degree2 := by simp only [Data2.degree2, hR]
  have hl : D'.productPolynomial_mul = D.productPolynomial_mul := by simp only [Data2.productPolynomial_mul, hg, hR]
  simp only [Data2.shiftPreimageFamily]
  rw [hTotalRadiusEq, hl]
  simp only [Data2.shiftSpan, hG, φ.comapComm, hφ.app_iSup, φ.mapComm]

theorem product_endo_le {f : M.toSubmoduleModel.endomorphismAlgebra} {D D' : Data2 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).mapEnd f ≤ (D'.z v).step a) (n : ℕ) : (D.sectionSubmodule n).mapEnd f ≤ D'.sectionSubmodule n := by
  simp only [Data2.sectionSubmodule, hg, hR]
  exact le_iInf fun v => (Sub.map_end_mono f (iInf_le _ v)).trans <| by
    rw [mapEnd_map]; exact map_mono2 _ (sigmaTensor_mapEnd_le fun j => hz v _)

def comapEnd2 (f : M.toSubmoduleModel.endomorphismAlgebra) (𝔟 : SaturatedFamily M) : SaturatedFamily M :=
  ⟨fun e => (𝔟.b e).comapEnd f, fun α β e h => Sub.ext fun x => by
    show (fun i => f.1 (act2 _ (shiftMatrix α β e) x i)) ∈ (𝔟.b (e + 1)).1 ↔ (fun i => f.1 (x i)) ∈ (𝔟.b e).1
    rw [← arithmetic_action_map_end, ← 𝔟.sat α β e h]; rfl⟩

theorem genericFiber_endo_le {f : M.toSubmoduleModel.endomorphismAlgebra} {𝔟 otherFamily4 : SaturatedFamily M} (h : ∀ e, (𝔟.b e).mapEnd f ≤ otherFamily4.b e) (p : K × K) :
    (𝔟.eval2 p).mapEnd f ≤ otherFamily4.eval2 p := by
  simp only [SaturatedFamily.eval2, FiniteRankModel.endoMap_iSup]
  exact iSup_mono fun e => (mapEnd_map f _ _).trans_le (map_mono2 _ (h e))

theorem changeCoordinates_le_iff (γ : GL (Fin 2) K) {𝔟 otherFamily4 : SaturatedFamily M} : 𝔟.changeCoordinates γ ≤ otherFamily4 ↔ 𝔟 ≤ otherFamily4.changeCoordinates γ⁻¹ := by
  rw [SaturatedFamily.le_iff_pointwise, SaturatedFamily.le_iff_pointwise]
  refine forall_congr' fun e => ?_
  change (𝔟.b e).map _ ≤ _ ↔ _ ≤ (otherFamily4.b e).map _
  rw [map_le_iff_le_comap2, LinearProducts.map_symPow_eq_comap_inv2 γ⁻¹, inv_inv]

variable [Infinite K]

theorem supportFiltration_shift {D : Data2 M k} {D' : Data2 M k'} {q : ℤ} (hG : ∀ n, D'.sectionSubmodule n = D.sectionSubmodule n)
    (hR : (D'.degree2 : ℤ) = D.degree2 + q) (a : ℝ) : D'.supportFiltration.step (a + q) = D.supportFiltration.step a := by
  show D'.generatedFamily (D'.stepIndex (a + q)) = D.generatedFamily (D.stepIndex a)
  have : D'.stepIndex (a + q) = D.stepIndex a := by
    simp only [Data2.stepIndex, Int.ceil_add_intCast, hR]; congr 1; ring
  rw [this]; exact generated_eq_of_sub_eq (hG _)

theorem generatedFamily_changeCoordinates {D D' : Data2 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (e : ℕ) : D'.generatedFamily e = (D.generatedFamily e).changeCoordinates γ := by
  refine le_antisymm (generated_le_iff_sub_le.2 ?_) ((changeCoordinates_le_iff γ).2 (generated_le_iff_sub_le.2 ?_))
  · rw [product_changeCoordinates γ hg hz hR]; exact map_mono2 _ (D.sections_le_saturatedFamily le_rfl)
  · rw [product_changeCoordinates (D := D') (D' := D) γ⁻¹ (fun v => by rw [hg, mul_assoc, Units.mul_inv,
      mul_one]) hz.symm hR.symm]
    exact map_mono2 _ (D'.sections_le_saturatedFamily le_rfl)

theorem saturatedFamily_endo_le {f : M.toSubmoduleModel.endomorphismAlgebra} {D D' : Data2 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).mapEnd f ≤ (D'.z v).step a) (e e' : ℕ) :
    (D.shiftPreimageFamily e e').mapEnd f ≤ D'.shiftPreimageFamily e e' := by
  have h : D.generatedFamily e ≤ comapEnd2 f (D'.generatedFamily e) :=
    generated_le_iff_sub_le.2 ((gc_mapEnd_comapEnd f _ _).1 ((product_endo_le hg hR hz e).trans (D'.sections_le_saturatedFamily le_rfl)))
  exact (gc_mapEnd_comapEnd f _ _).2 (SaturatedFamily.le_iff_pointwise.1 h e')

theorem supportFiltration_endo_le {f : M.toSubmoduleModel.endomorphismAlgebra} {D D' : Data2 M k} (hg : D'.g = D.g)
    (hz : ∀ v a, ((D.z v).step a).mapEnd f ≤ (D'.z v).step a) (a : ℝ) (e : ℕ) :
    ((D.supportFiltration.step a).b e).mapEnd f ≤ (D'.supportFiltration.step a).b e := by
  obtain ⟨R, h, h'⟩ := exists_common_bounds D D'
  rw [← step_with_bounds D R h, ← step_with_bounds D' R h']
  exact saturatedFamily_endo_le (D := withBounds D R h) (D' := withBounds D' R h') hg rfl hz _ e

end BoundedSubmoduleSystem
end LocalModels
end AuxiliaryTheory
