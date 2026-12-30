import PCurvature.Hull.Discs.Digits

namespace PCurvatureTheory.Hull
open NumberField Finset Real
open Fintype (card)

variable {F : Type} [Field F] {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] {M : ℕ}

namespace Discs

def tensor {R : Type} [CommRing R] : (σ → Matrix κ κ R) →* Matrix (σ → κ) (σ → κ) R where
  toFun A := .of fun q p => ∏ s, A s (q s) (p s)
  map_one' := by ext q p; simp [Matrix.one_apply, prod_boole, funext_iff]
  map_mul' A B := by ext q p; simp [Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib]

theorem tensor_apply (A : σ → Matrix κ κ F) (q p) : tensor A q p = ∏ s, A s (q s) (p s) := rfl

theorem tensor_smul (x : F) (A : σ → Matrix κ κ F) : tensor (fun s => x • A s) = x ^ card σ • tensor A := by
  ext q p; simp [tensor_apply, prod_mul_distrib]

variable (s : σ) (A B : Matrix (Fin M) (Fin M) F)

theorem onLeg_eq : onLeg s A = tensor fun l => if l = s then A else 1 := rfl

theorem onLeg_mul : onLeg s (A * B) = onLeg s A * onLeg s B := by
  simp only [onLeg_eq, ← map_mul]
  congr 1; funext l; by_cases h : l = s <;> simp [h]

theorem onLeg_sub : onLeg s (A - B) = onLeg s A - onLeg s B := by
  have (A : Matrix (Fin M) (Fin M) F) q p : onLeg s A q p = A (q s) (p s) * ∏ l ∈ {s}ᶜ, (1 : Matrix _ _ F) (q l) (p l) := by
    rw [onLeg, Matrix.of_apply, Fintype.prod_eq_mul_prod_compl s]
    exact congr_arg₂ _ (by simp) (prod_congr rfl (by simp +contextual))
  ext q p; simp only [this, Matrix.sub_apply, sub_mul]

theorem prod_onLeg (A : σ → Matrix (Fin M) (Fin M) F) : (univ.toList.map fun s => onLeg s (A s)).prod = tensor A := by
  suffices ∀ L : List σ, L.Nodup → (L.map fun s => onLeg s (A s)).prod = tensor fun s => if s ∈ L then A s else 1 by
    simpa using this _ (nodup_toList univ)
  intro L hL
  induction L with
  | nil => exact tensor.map_one.symm
  | cons s L ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.prod_cons, ih hL.2, onLeg_eq, ← map_mul]
    congr 1; funext l; by_cases h : l = s <;> simp [h, hL.1]

end Discs

variable [NumberField F]

theorem Digits.tensor {D : σ → F} {r : σ → ℝ} {A : σ → Matrix κ κ F} (h : ∀ s, Digits (D s) (r s) (A s)) :
    Digits (∏ s, D s) (∏ s, r s) (Discs.tensor A) := by
  refine ⟨prod_nonneg fun s _ => (h s).nonneg, fun q p => ?_, fun q => ?_⟩
  · rw [Discs.tensor_apply, ← prod_mul_distrib]
    exact .prod _ fun s _ => (h s).integral _ _
  · refine (sum_le_sum fun p _ => house_prod_le' ..).trans ?_
    rw [← Fintype.prod_sum fun s k => house (A s (q s) k)]
    gcongr with s
    exacts [fun s _ => sum_nonneg fun _ _ => house_nonneg _, (h s).sum_le _]
where house_prod_le' (x : σ → F) : house (∏ s, x s) ≤ ∏ s, house (x s) := by simpa only [house, map_prod] using Finset.norm_prod_le _ _

theorem Digits.onLeg {D : F} {r : ℝ} {A : Matrix (Fin M) (Fin M) F} (h : Digits D r A) (s : σ) : Digits D r (onLeg s A) := by
  simpa [Discs.onLeg_eq] using Digits.tensor (D := fun l => if l = s then D else 1) (r := fun l => if l = s then r else 1)
    (A := fun l => if l = s then A else 1) fun l => by split_ifs; exacts [h, .one]

theorem Alike.tensor {D : F} {r : ℝ} {A B : σ → Matrix κ κ F} (h : ∀ s, Alike D r (A s) (B s)) :
    Alike (D ^ card σ) (r ^ card σ) (Discs.tensor A) (Discs.tensor B) := by
  choose d e h h' using h
  have := Alike.of_inv (by rw [← map_mul, ← Discs.tensor.map_one]; exact congr_arg _ (funext fun s => (d s).inv_mul)) (.tensor h) (.tensor h')
  simpa [← map_mul, Pi.mul_def, ← e] using this.mul_right (Discs.tensor B)

end PCurvatureTheory.Hull
