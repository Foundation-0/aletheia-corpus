module

public import AbcConjecture.Foundations.HarderNarasimhan.FormLaws
public import AbcConjecture.Foundations.HarderNarasimhan.DirectSum
import AbcConjecture.Foundations.HarderNarasimhan.SaturatedFamilies.Saturation
import AbcConjecture.Foundations.Preliminaries.HarderNarasimhan.TriangularDirectSum

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone
namespace HarderNarasimhan
namespace RangeChange
open PP PP.Sub
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {g g' : Matrix (Fin 2) (Fin 2) K} {X X' : ℕ → M.Sub Unit}

def sec (g : Matrix (Fin 2) (Fin 2) K) (X : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (directSumSub fun j : Fin e => X j).map (formMat g e)

theorem map_formMat_eq_comap (hg : g.det ≠ 0) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (formMat g e) = A.comap (formMat g⁻¹ e) :=
  map_eq_comap (by rw [← formMat_mul, Matrix.nonsing_inv_mul g hg.isUnit, formMat_one])
    (by rw [← formMat_mul, Matrix.mul_nonsing_inv g hg.isUnit, formMat_one]) A

theorem sec_top (hg : g.det ≠ 0) (hX : ∀ j, X j = ⊤) (e : ℕ) : sec g X e = ⊤ := by
  simp only [sec, hX, directSumSub_top, map_formMat_eq_comap hg, comap_top]

private theorem formMat_eq_zero {u : Matrix (Fin 2) (Fin 2) K} (hu : u 0 1 = 0) {e : ℕ} {i j : Fin e} (h : i < j) :
    formMat u e i j = 0 := by
  rw [formMat, rowLinearForm, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_right (not_le.2 (show (i : ℕ) < j from h)), mul_zero]

private theorem sec_row_le (hg : g.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    sec g' X e ≤ sec g X e := by
  have eq : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  rw [sec, eq, formMat_mul, ← Sub.map_map]
  exact Sub.map_mono _ (map_directSum_le_of_triangular (fun _ _ hij => hX hij) fun _ _ => formMat_eq_zero hu)

theorem sec_row (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    sec g' X e = sec g X e := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 (congrFun (h.trans (zero_smul _ _))))
  exact le_antisymm (sec_row_le hg h hX e) (sec_row_le hg' (c := c⁻¹) (by rw [h, inv_smul_smul₀ hc]) hX e)

private theorem act_fst {e : ℕ} (y : Fin e → M.W) : act M.W (mulLin (1 : K) 0 e) y = Fin.cons 0 y := by
  funext i
  simp only [act_apply, mulLin, ite_self, add_zero]
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.val_inj]

private theorem act_snd {e : ℕ} (y : Fin e → M.W) : act M.W (mulLin (0 : K) 1 e) y = Fin.snoc y 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [act_apply, mulLin, fun j : Fin e => j.2.ne']
  · simp [act_apply, mulLin, Fin.val_inj]

private theorem directSum_succ_eq_map (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    (directSumSub fun j : Fin (e + 1) => X' j) = (directSumSub fun j : Fin e => X j).map (mulLin 1 0 e) := by
  refine Sub.ext fun x => (mem_directSumSub _ x).trans (Fin.forall_fin_succ.trans ?_)
  simp only [Sub.mem_map, mem_directSumSub, act_fst, Fin.val_zero, Fin.val_succ, h₀, h]
  constructor
  · rintro ⟨hx₀, hx⟩
    have : x 0 = 0 := congrFun hx₀ ()
    exact ⟨Fin.tail x, hx, this ▸ Fin.cons_self_tail x⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

private theorem comap_directSum (X : ℕ → M.Sub Unit) (e : ℕ) :
    (directSumSub fun j : Fin (e + 1) => X j).comap (mulLin 0 1 e) = directSumSub fun j : Fin e => X j := by
  refine Sub.ext fun y => ?_
  simp only [Sub.mem_comap, mem_directSumSub, act_snd, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc]
  exact and_iff_left (Submodule.zero_mem _)

theorem sec_succ (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    sec g X' (e + 1) = (sec g X e).map (mulLin (g 0 0) (g 0 1) e) := by
  rw [sec, sec, directSum_succ_eq_map h₀ h, Sub.map_map, Sub.map_map, SaturatedFamilies.formMat_mul_mulLin]
  simp

private theorem comap_sec_snd (hg : g.det ≠ 0) (e : ℕ) :
    (sec g X (e + 1)).comap (mulLin (g 1 0) (g 1 1) e) = sec g X e := by
  have inv := fun j => congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at inv
  rw [sec, sec, map_formMat_eq_comap hg, map_formMat_eq_comap hg, comap_comap, SaturatedFamilies.formMat_mul_mulLin, inv, inv,
    ← comap_comap, ← comap_directSum X e]
  simp

theorem comap_sec (hg : g.det ≠ 0) {α β : K} (h : g 0 0 * β ≠ g 0 1 * α) (hX : Monotone X) (e : ℕ) :
    (sec g X (e + 1)).comap (mulLin α β e) = sec g X e := by
  have det : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rwa [Matrix.det_fin_two_of, sub_ne_zero]
  have row : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K) 0 = (1 : K) • g 0 := by
    funext i
    fin_cases i <;> simp
  rw [← sec_row hg det row hX, ← sec_row hg det row hX]
  exact comap_sec_snd det e

end RangeChange
end HarderNarasimhan
end AbcFoundations
