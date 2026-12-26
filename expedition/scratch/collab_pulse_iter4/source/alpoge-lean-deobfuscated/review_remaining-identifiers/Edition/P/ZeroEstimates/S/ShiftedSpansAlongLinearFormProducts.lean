/- Reading edition
Defines subspaces cut out by products of the linear forms attached to directions of the
data, proving degree bounds, recursion under adjoining a direction, and exactness of
pullback along shift matrices.
-/

module
public import P.Auxiliary.S.SectionFiltrationFromData
public import P.Auxiliary.P.PolynomialMultiplicationMatrixIdentities
public import P.Auxiliary.G.GradedShiftSpanSaturation
public import P.Auxiliary.P.PolynomialCoefficientMatrices
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
public import P.Auxiliary.T.TwistedRelativeRankIdentities

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.LocalModels AuxiliaryTheory.LocalModels.Truncation AuxiliaryTheory.LocalModels.Determinant2 AuxiliaryTheory.LocalModels.PolynomialAction2

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} (D : LocalModels.Data2 M k)

def formProduct2 (m : Multiset (Fin k)) : K[X] := (m.map fun v => linearForm (D.g v) 0).prod

def radiusMultiset : Multiset (Fin k) := Finset.univ.val.bind fun v => Multiset.replicate (2 * D.R v) v

def formSpan2 (e : ℕ) (m : Multiset (Fin k)) (N : ℕ) : M.Sub (Fin N) :=
  (D.shiftSpan e (N + Multiset.card m)).comap2 (multMatrix (formProduct2 D m) N (N + Multiset.card m))

theorem natDegree_formProduct_le (m : Multiset (Fin k)) : (formProduct2 D m).natDegree ≤ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp [formProduct2]
  | cons v m ih =>
    simp only [formProduct2, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    exact (natDegree_mul_le).trans (by have := natDegree_linear_form_le_one (D.g v) 0; omega)

theorem formSpan_zero (e : ℕ) : formSpan2 D e 0 e = D.sectionSubmodule e := by
  simp only [formSpan2, formProduct2, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.add_zero,
    mulMatrix_one, D.shiftSpan_self]
  exact SubmoduleModel.Sub.comap_one _

theorem formSpan_radiusMultiset {e : ℕ} (he : e ≤ 2 * D.degree2 + 1) : formSpan2 D e (radiusMultiset D) e = D.shiftPreimageFamily e e := by
  have hcard : Multiset.card (radiusMultiset D) = 2 * D.degree2 := by
    rw [radiusMultiset, Multiset.card_bind, LocalModels.Data2.degree2, Finset.mul_sum]
    show (Finset.univ.val.map fun v => Multiset.card (Multiset.replicate (2 * D.R v) v)).sum = ∑ v, 2 * D.R v
    simp only [Multiset.card_replicate]
    rfl
  have hProductEq : formProduct2 D (radiusMultiset D) = D.productPolynomial_mul := by
    simp [formProduct2, radiusMultiset, Multiset.map_bind, Multiset.prod_bind, LocalModels.Data2.productPolynomial_mul,
      Finset.prod_eq_multiset_prod]
  simp only [formSpan2, hProductEq, LocalModels.Data2.shiftPreimageFamily, min_eq_left he]
  rw [hcard]

theorem map_shiftMatrix_le {e e' : ℕ} (he : e ≤ e') (α β : K) :
    (D.shiftSpan e e').map (shiftMatrix α β e') ≤ D.shiftSpan e (e' + 1) := by
  rw [SubmoduleModel.Sub.map_le_iff_le_comap3, LocalModels.Data2.shiftSpan, LocalModels.Data2.shiftSpan]
  refine iSup_le fun i => ?_
  have hi := i.isLt
  rw [← SubmoduleModel.Sub.map_le_iff_le_comap3, SubmoduleModel.Sub.map_map2, shiftMatrix_eq_multMatrix,
    mulMatrix_mul_mulMatrix _ (by rw [natDegree_X_pow]; omega)]
  have hsplit : (C α * X + C β) * X ^ (i : ℕ) = C α * X ^ ((i : ℕ) + 1) + C β * X ^ (i : ℕ) := by ring
  rw [hsplit, mult_matrix_add, mult_matrix_C_mul, mult_matrix_C_mul]
  refine (EvaluationDefects.map_add_le_sup _ _ _).trans (sup_le ?_ ?_)
  · exact (SubmoduleModel.Sub.map_smul_matrix_le _ _ _).trans
      (le_iSup_of_le (⟨(i : ℕ) + 1, by omega⟩ : Fin (e' + 1 - e + 1)) le_rfl)
  · exact (SubmoduleModel.Sub.map_smul_matrix_le _ _ _).trans
      (le_iSup_of_le (⟨(i : ℕ), by omega⟩ : Fin (e' + 1 - e + 1)) le_rfl)

theorem multMatrix_shiftMatrix_comm (F : K[X]) {N j : ℕ} (hF : F.natDegree ≤ j) (α β : K) :
    multMatrix F (N + 1) (N + j + 1) * shiftMatrix α β N = shiftMatrix α β (N + j) * multMatrix F N (N + j) := by
  have h1 := natDegree_linear_le (a := α) (b := β)
  rw [shiftMatrix_eq_multMatrix, shiftMatrix_eq_multMatrix, mulMatrix_mul_mulMatrix _ (by omega), mulMatrix_mul_mulMatrix _ (by omega), mul_comm F]

theorem formSpan_cons (e : ℕ) (v : Fin k) (m : Multiset (Fin k)) (N : ℕ) :
    formSpan2 D e (v ::ₘ m) N = (formSpan2 D e m (N + 1)).comap2 (shiftMatrix (D.g v 0 0) (D.g v 0 1) N) := by
  have h1 := natDegree_linear_le (a := D.g v 0 0) (b := D.g v 0 1)
  have hProdCons : linearForm (D.g v) 0 * (m.map fun w => linearForm (D.g w) 0).prod =
      (m.map fun w => linearForm (D.g w) 0).prod * (C (D.g v 0 0) * X + C (D.g v 0 1)) := by
    rw [mul_comm]; rfl
  simp only [formSpan2, formProduct2, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
  rw [SubmoduleModel.Sub.comap_comap2, shiftMatrix_eq_multMatrix, mulMatrix_mul_mulMatrix _ (by omega), hProdCons, Multiset.card_cons,
    show N + (Multiset.card m + 1) = N + 1 + Multiset.card m by omega]

theorem map_shiftMatrix_formSpan_le {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m) (α β : K) :
    (formSpan2 D e m N).map (shiftMatrix α β N) ≤ formSpan2 D e m (N + 1) := by
  rw [SubmoduleModel.Sub.map_le_iff_le_comap3, formSpan2, formSpan2, SubmoduleModel.Sub.comap_comap2,
    show N + 1 + Multiset.card m = N + Multiset.card m + 1 by omega,
    multMatrix_shiftMatrix_comm _ (natDegree_formProduct_le D m), ← SubmoduleModel.Sub.comap_comap2]
  exact SubmoduleModel.Sub.comap_mono2 _ (SubmoduleModel.Sub.map_le_iff_le_comap3.1 (map_shiftMatrix_le D he α β))

theorem formSpan_le_cons {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m) (v : Fin k) :
    formSpan2 D e m N ≤ formSpan2 D e (v ::ₘ m) N := by
  rw [formSpan_cons, ← SubmoduleModel.Sub.map_le_iff_le_comap3]
  exact map_shiftMatrix_formSpan_le D he _ _

variable [Infinite K]

theorem comap_shiftMatrix_span {α β : K} (h : D.IsAdapted (β, -α)) {e e' : ℕ} (he : e ≤ e') :
    (D.shiftSpan e (e' + 1)).comap2 (shiftMatrix α β e') = D.shiftSpan e e' := by
  have hab : (α, β) ≠ 0 := by
    rintro h0
    have hα : α = 0 := congrArg Prod.fst h0
    have hβ : β = 0 := congrArg Prod.snd h0
    exact h.1 (by simp [hα, hβ])
  have hq : C α * X + C β ≠ 0 := by
    intro h0
    apply hab
    have h1 := congrArg (fun f => f.coeff 1) h0
    have hCoeffZero := congrArg (fun f => f.coeff 0) h0
    simp at h1 hCoeffZero
    simp [h1, hCoeffZero]
  refine le_antisymm ?_ (SubmoduleModel.Sub.map_le_iff_le_comap3.1 (map_shiftMatrix_le D he α β))
  have hC : (D.shiftSpan e (e' + 1)).comap2 (shiftMatrix α β e') ≤ D.sectionSubmodule e' := by
    rw [← D.sections_comap_linear h e']
    exact SubmoduleModel.Sub.comap_mono2 _ (D.shiftSpan_le_sections (by omega))
  have hMapLe : ((D.shiftSpan e (e' + 1)).comap2 (shiftMatrix α β e')).map (shiftMatrix α β e') ≤
      (D.shiftSpan e e').map (shiftMatrix α β e') := by
    rw [← D.shiftSpan_inf_map_linear hab he]
    exact le_inf (SubmoduleModel.Sub.map_comap_le2 _ _) (SubmoduleModel.Sub.map_mono2 _ hC)
  have hinj : SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) (shiftMatrix α β e') ⊥ = ⊥ := by
    rw [shiftMatrix_eq_multMatrix]
    exact comap_multMatrix_bot hq e' 1 natDegree_linear_le
  calc (D.shiftSpan e (e' + 1)).comap2 (shiftMatrix α β e')
      ≤ ((D.shiftSpan e e').map (shiftMatrix α β e')).comap2 (shiftMatrix α β e') := SubmoduleModel.Sub.map_le_iff_le_comap3.1 hMapLe
    _ = D.shiftSpan e e' := by rw [SubmoduleModel.Sub.comap_map_eq2, hinj, sup_bot_eq]

theorem comap_shiftMatrix_formSpan {α β : K} (h : D.IsAdapted (β, -α)) {e N : ℕ} {m : Multiset (Fin k)}
    (he : e ≤ N + Multiset.card m) :
    (formSpan2 D e m (N + 1)).comap2 (shiftMatrix α β N) = formSpan2 D e m N := by
  rw [formSpan2, formSpan2, SubmoduleModel.Sub.comap_comap2,
    show N + 1 + Multiset.card m = N + Multiset.card m + 1 by omega,
    multMatrix_shiftMatrix_comm _ (natDegree_formProduct_le D m), ← SubmoduleModel.Sub.comap_comap2, comap_shiftMatrix_span D h he]

end ZeroEstimates
