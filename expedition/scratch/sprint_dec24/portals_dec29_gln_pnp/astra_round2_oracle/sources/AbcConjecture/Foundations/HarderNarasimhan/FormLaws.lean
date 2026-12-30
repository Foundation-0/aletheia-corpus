module

public import AbcConjecture.Foundations.HarderNarasimhan.Forms
import AbcConjecture.Foundations.HarderNarasimhan.HermiteInterpolation.KernelAndImage
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.ExactSequences

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
theorem formMat_map (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (formMat g e).map φ = formMat (g.map φ) e := HermiteInterpolation.formMat_map φ g e
theorem evRow_map (φ : A →+* B) (p : A × A) (e : ℕ) : (evRow p e).map φ = evRow (φ p.1, φ p.2) e := by
  ext u i
  simp [evRow]
theorem mulBy_map (φ : A →+* B) (q : A[X]) (e e' : ℕ) : (mulBy q e e').map φ = mulBy (q.map φ) e e' := by
  ext r i
  rw [Matrix.map_apply, mulBy, mulBy, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow, map_X]
theorem mulLin_map (φ : A →+* B) (α β : A) (e : ℕ) : (mulLin α β e).map φ = mulLin (φ α) (φ β) e := by
  ext i j
  simp [mulLin, apply_ite φ]
theorem mulLin_eq (α β : A) (e : ℕ) : mulLin α β e = mulBy (C α * X + C β) e (e + 1) := by
  ext i j
  rw [mulBy, add_mul, mul_assoc, ← pow_succ', coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, mulLin]
theorem formMat_one (e : ℕ) : formMat (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := HermiteInterpolation.formMat_one e
theorem formMat_mul (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    formMat (g * γ) e = formMat γ e * formMat g e := HermiteInterpolation.formMat_mul g γ e
theorem evRow_mul_formMat (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : evRow p e * formMat γ e =
    evRow (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := HermiteInterpolation.evRow_mul_formMat γ p e
end Ring
theorem formMat_det {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) : (formMat g e).det ≠ 0 :=
  HermiteInterpolation.formMat_det hg e
theorem det_nodeMat (s : OnePoint K) : (nodeMat s).det = 1 := by
  cases s <;> simp [nodeMat]
theorem pt_ne_zero (s : OnePoint K) : pt s ≠ 0 := by
  cases s <;> simp [pt]
theorem zeroPt_nodeMat (s : OnePoint K) : zeroPt (nodeMat s) = pt s ∨ zeroPt (nodeMat s) = -pt s := by
  cases s <;> simp [nodeMat, zeroPt, pt]
theorem lin_nodeMat_eq_zero (v s : OnePoint K) :
    nodeMat v 0 0 * (pt s).1 + nodeMat v 0 1 * (pt s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [nodeMat, pt, add_neg_eq_zero, eq_comm]
theorem exists_pt {p : K × K} (hp : p ≠ 0) : ∃ (s : OnePoint K) (c : K), c ≠ 0 ∧ p = c • pt s := by
  obtain ⟨a, b⟩ := p
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨OnePoint.infty, a, fun h => hp (by simp [h]), by simp [pt]⟩
  · exact ⟨(a / b : K), b, hb, by simp [pt, mul_div_cancel₀ a hb]⟩
theorem pt_smul [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (pt s).1 + γ 0 1 * (pt s).2, γ 1 0 * (pt s).1 + γ 1 1 * (pt s).2) = c • pt (γ • s) := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using γ.det_ne_zero
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    split_ifs with h
    · exact ⟨γ 0 0, fun h' => hdet (by simp [h, h']), by simp [pt, h]⟩
    · exact ⟨γ 1 0, h, by simp [pt, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    split_ifs with h
    · refine ⟨γ 0 0 * a + γ 0 1, fun h' => hdet ?_, by simp [pt, h]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h'
    · exact ⟨γ 1 0 * a + γ 1 1, h, by simp [pt, mul_div_cancel₀ _ h]⟩
private theorem mulBy_mulVec_eq_zero {q : K[X]} (hq : q ≠ 0) {e m : ℕ} (hm : q.natDegree ≤ m) (x : Fin e → K)
    (hx : (mulBy q e (e + m)).mulVec x = 0) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := HermiteInterpolation.exists_coeffColumn_eq x
  rw [HermiteInterpolation.mulBy_mulVec q hf] at hx
  rw [(mul_eq_zero.1 (HermiteInterpolation.eq_of_coeffColumn_eq (f' := 0) (HermiteInterpolation.degree_mul_lt hm hf) (by simp) hx)).resolve_left hq]
  rfl
theorem comap_mulBy_bot {q : K[X]} (hq : q ≠ 0) (e m : ℕ) (hm : q.natDegree ≤ m) :
    PP.Sub.comap (M := M.toPP) (mulBy q e (e + m)) ⊥ = ⊥ :=
  PP.Sub.comap_bot_of_injective (mulBy_mulVec_eq_zero hq hm)
theorem comap_evRow_bot {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    PP.Sub.comap (M := M.toPP) (evRow p (e + 1)) ⊥ = PP.Sub.map (mulLin p.2 (-p.1) e) ⊤ := by
  have h₀ : evRow p (e + 1) * mulLin p.2 (-p.1) e = 0 := by
    ext u j
    have h := HermiteInterpolation.val_mul p (natDegree_linear_le (a := p.2) (b := -p.1)) ((natDegree_X_pow_le j).trans
      (Nat.le_sub_one_of_lt j.2))
    rw [show 1 + (e - 1) = e by have := j.2; omega, HermiteInterpolation.val_eq_sum p 1, HermiteInterpolation.val_eq_sum p e] at h
    rw [mulLin_eq]
    refine h.trans (mul_eq_zero_of_left ?_ _)
    simp [coeff_X, coeff_C]
    ring
  refine PP.Sub.comap_bot_eq_map_top h₀ (HermiteInterpolation.exact_of_card h₀ ?_ ?_ (by simp))
  · rw [mulLin_eq]
    refine mulBy_mulVec_eq_zero (fun h => hp ?_) natDegree_linear_le
    have h₀ := congrArg (coeff · 0) h
    have h₁ := congrArg (coeff · 1) h
    exact Prod.ext (by simpa using h₀) (by simpa [coeff_C] using h₁)
  · have : ∃ i, evRow p (e + 1) () i ≠ 0 := by
      rcases eq_or_ne p.2 0 with h | h
      · exact ⟨Fin.last e, by simpa [evRow] using fun h' => absurd (Prod.ext h' h) hp⟩
      · exact ⟨0, by simp [evRow, h]⟩
    obtain ⟨i, hi⟩ := this
    refine fun y => ⟨Pi.single i (y () / evRow p (e + 1) () i), funext fun u => ?_⟩
    simpa [div_eq_mul_inv] using mul_div_cancel₀ (y u) hi
theorem hermite {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (apart : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ) (e : ℕ) :
    let J : Matrix (Σ v, Fin (q v)) (Fin (e + ∑ v, q v)) K := fun i j => jetMat (g i.1) (q i.1) _ i.2 j
    PP.Sub.map (M := M.toPP) J ⊤ = ⊤ ∧
      PP.Sub.comap (M := M.toPP) J ⊥ = PP.Sub.map (mulBy (∏ v, rowLinearForm (g v) 0 ^ q v) e _) ⊤ := by
  intro J
  have hJ : ∀ x, J.mulVec x = 0 ↔ ∀ v, (jetMat (g v) (q v) _).mulVec x = 0 := fun x =>
    ⟨fun h v => funext fun i => congrFun h ⟨v, i⟩, fun h => funext fun i => congrFun (h i.1) i.2⟩
  have hker : ∀ x, J.mulVec x = 0 → ∃ y, (mulBy (∏ v, rowLinearForm (g v) 0 ^ q v) e _).mulVec y = x := fun x hx => by
    obtain ⟨f, hf, rfl⟩ := HermiteInterpolation.exists_coeffColumn_eq x
    obtain ⟨u, hu, rfl⟩ := HermiteInterpolation.exists_eq_prod_mul hg q apart hf ((hJ _).1 hx)
    exact ⟨_, HermiteInterpolation.mulBy_mulVec _ hu _⟩
  refine ⟨PP.Sub.map_top_of_surjective (HermiteInterpolation.surjective_of_ker_le hker (by simp)),
    PP.Sub.comap_bot_eq_map_top ?_ hker⟩
  ext i j
  exact congrFun ((hJ _).2 (HermiteInterpolation.jetMat_prod_mul hg q (HermiteInterpolation.degree_X_pow_lt j))) i

namespace Lev
variable (Λ : Lev K)
theorem up_root (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.root f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f a)
theorem root_up (f : ℕ) (s : OnePoint K) : Λ.root f (Λ.up f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f a)
@[simp] theorem root_zero (s : OnePoint K) : Λ.root 0 s = s := by
  cases s <;> rfl
@[simp] theorem one_root (f : ℕ) (s : OnePoint K) : (one K).root f s = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_fixed rfl f)
theorem root_succ (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.root (f + 1) s) = Λ.root f s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ ((congrArg Λ.φ (Function.iterate_succ_apply' _ f a)).trans (Λ.φ.apply_symm_apply _))
theorem root_up_comm (f e : ℕ) (s : OnePoint K) : Λ.root f (Λ.up e s) = Λ.up e (Λ.root f s) := by
  cases s with
  | infty => rfl
  | coe a =>
    have h : Function.Commute Λ.φ.symm Λ.φ := fun x => (Λ.φ.symm_apply_apply x).trans (Λ.φ.apply_symm_apply x).symm
    exact congrArg _ (h.iterate_iterate f e a)
theorem pt_up (s : OnePoint K) : pt (Λ.up 1 s) = (Λ.φ (pt s).1, Λ.φ (pt s).2) := by
  cases s <;> simp [pt, up]
end Lev
end HarderNarasimhan
end AbcFoundations
