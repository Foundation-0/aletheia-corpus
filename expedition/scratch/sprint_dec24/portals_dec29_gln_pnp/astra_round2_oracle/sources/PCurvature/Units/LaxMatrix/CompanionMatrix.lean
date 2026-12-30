import PCurvature.Units.OperatorAction.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

noncomputable section
namespace PCurvatureTheory.Diag.Shape
open Matrix Finset Action
open scoped PowerSeries
variable {K σ n : Type*} [CommRing K] {k s : ℕ}

section
open Polynomial

theorem charpoly_twist (k : ℕ) (π : K) : (twist k π).charpoly = X ^ k := by
  rw [← charpoly_transpose, charpoly_of_isUpperTriangular]
  · simp [twist]
  · exact fun i j (h : j < i) => ite_eq_right (by omega)

theorem charpoly_companion (π : K) (y : Fin k → K) (b : Fin k) :
    (twist k π + of fun (a : Fin k) b => if (a : ℕ) = 0 then π * y b else 0).charpoly.coeff b.rev = -(π ^ (b + 1 : ℕ) * y b) := by
  obtain _ | k := k
  · exact b.elim0
  set L := twist (k + 1) π + of fun (a : Fin (k + 1)) b => if (a : ℕ) = 0 then π * y b else 0
  let P : K[X] := X ^ (k + 1) - ∑ b : Fin (k + 1), monomial b.rev (π ^ (b + 1 : ℕ) * y b)
  have h : L.charmatrix *ᵥ (fun a => monomial a.rev (π ^ (a : ℕ))) = Pi.single 0 P := funext fun a => by
    rw [charmatrix, sub_mulVec, Pi.sub_apply, scalar_apply, mulVec_diagonal, mulVec, dotProduct]
    induction a using Fin.cases with
    | zero => simp [L, twist, P, X_pow_eq_monomial, -map_mul, _root_.pow_succ' π, mul_right_comm]
    | succ a =>
      rw [sum_eq_single a.castSucc (fun b _ h => by simpa [L, twist] using fun e => (h (Fin.ext e.symm)).elim) (by simp)]
      simp [L, twist, _root_.pow_succ', show k - (a + 1) + 1 = k - a by omega]
  have e : L.charmatrix.submatrix Fin.succ Fin.succ = (twist k π).charmatrix := by
    ext a b : 1
    simp [charmatrix_apply, L, twist, diagonal_apply]
  have := congrFun (congrArg (L.charmatrix.adjugate *ᵥ ·) h) 0
  rw [mulVec_mulVec, adjugate_mul] at this
  have : L.charpoly = P := (monic_X_pow k).isRegular.2 (by
    simpa [smul_mulVec, adjugate_fin_succ_eq_det_submatrix, e, ← charpoly.eq_1, charpoly_twist, X_pow_eq_monomial, mul_comm] using this)
  simp only [this, P, coeff_sub, coeff_X_pow, finsetSum_coeff, coeff_monomial, Fin.val_inj, Fin.rev_inj, b.rev.2.ne]
  simp

end

open MvPolynomial
variable {W : σ → ℤ} {d e c : ℤ} {f g : MvPolynomial σ K}

variable (K) in
def filt (W : σ → ℤ) (d : ℤ) : Submodule K (MvPolynomial σ K) := .span K {f | ∃ m, Finsupp.weight W m ≤ d ∧ f = monomial m 1}

theorem X_mem (i : σ) : X i ∈ filt K W (W i) := Submodule.subset_span ⟨.single i 1, by simp [Finsupp.weight_single], rfl⟩

theorem mul_mem_filt (hf : f ∈ filt K W d) (hg : g ∈ filt K W e) (h : d + e ≤ c) : f * g ∈ filt K W c := by
  have := Submodule.mul_mem_mul hf hg
  rw [filt, filt, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨a + b, by rw [map_add]; omega, by simp⟩

theorem prod_near (S : Finset n) {d : n → ℤ} {f g : n → MvPolynomial σ K} (h : ∀ i, g i ∈ filt K W (d i) ∧ f i - g i ∈ filt K W (d i - 1)) :
    ∏ i ∈ S, g i ∈ filt K W (∑ i ∈ S, d i) ∧ ∏ i ∈ S, f i - ∏ i ∈ S, g i ∈ filt K W (∑ i ∈ S, d i - 1) := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨Submodule.subset_span ⟨0, by simp, rfl⟩, by simp⟩
  | cons i S _ H =>
    simp only [prod_cons, sum_cons]
    refine ⟨mul_mem_filt (h i).1 H.1 le_rfl, ?_⟩
    rw [show ∀ a b x y : MvPolynomial σ K, a * b - x * y = (a - x) * (b - y) + (a - x) * y + x * (b - y) by intros; ring]
    exact add_mem (add_mem (mul_mem_filt (h i).2 H.2 (by omega)) (mul_mem_filt (h i).2 H.1 (by omega))) (mul_mem_filt (h i).1 H.2 (by omega))

theorem charpoly_near {M N : Matrix (Fin k) (Fin k) (MvPolynomial σ K)}
    (h : ∀ a b : Fin k, N a b ∈ filt K W (b - a + 1) ∧ M a b - N a b ∈ filt K W (b - a + 1 - 1)) (b : Fin k) :
    M.charpoly.coeff b.rev - N.charpoly.coeff b.rev ∈ filt K W b := by
  have hb : b + 1 ≤ Fintype.card (Fin k) := by simp
  rw [show (b.rev : ℕ) = Fintype.card (Fin k) - (b + 1) by simp, charpoly_coeff_eq_sum_minors _ _ hb, charpoly_coeff_eq_sum_minors _ _ hb,
    ← mul_sub, ← sum_sub_distrib, ← C_1, ← C_neg, ← C_pow, C_mul']
  refine Submodule.smul_mem _ _ (sum_mem fun S hS => ?_)
  simp only [det_apply, ← sum_sub_distrib, ← smul_sub]
  refine sum_mem fun τ _ => Submodule.smul_of_tower_mem _ _ ?_
  have := (prod_near univ fun i : S => h (τ i) i).2
  rw [sum_add_distrib, sum_sub_distrib, Equiv.sum_comp τ fun i : S => (i.1 : ℤ)] at this
  simpa [(mem_powersetCard.1 hS).2] using this

theorem raises_op [Fintype σ] {w : σ → ℕ} {ν : σ} {u : K} {f : Symb K σ}
    (h : f - u • X (.inl ν) ∈ filt K (Sum.elim (fun i => (w i : ℤ)) fun i => -w i) (w ν - 1)) : Raises w ν u (op f) := by
  classical
  have e (m : σ ⊕ σ →₀ ℕ) : Action.op (monomial m (1 : K)) = _ := (basisMonomials _ K).constr_basis K _ m
  have : diffOp K (.single ν 1) 0 = op (X (.inl ν)) := by
    rw [X, e]
    congr 1 <;> ext <;> simp [Finsupp.single_apply]
  rw [Raises, this, ← map_smul, ← map_sub]
  refine (Submodule.map_span_le _ _ _).2 ?_ (Submodule.mem_map_of_mem h)
  rintro _ ⟨m, hm, rfl⟩
  refine Submodule.subset_span ⟨_, _, ?_, e m⟩
  simp [Finsupp.weight_eq_sum] at hm ⊢
  zify
  linarith

theorem raises_hamiltonian (π : K) {B : Matrix (Fin s) (Fin s) K} (hB : B * (res B).map PowerSeries.constantCoeff = 1) (b : Fin k) (j : Fin s) :
    Raises wt (b, j) (π ^ wt (b, j)) (op (ham π (B j) B b)) := by
  apply raises_op
  set W := Sum.elim (fun i : Fin k × Fin s => (wt i : ℤ)) fun i : Fin k × Fin s => -wt i
  have := charpoly_near (W := W) (M := (lax k π (B j) (res B)).map PowerSeries.constantCoeff)
    (N := twist k (C π) + of fun (a : Fin k) b => if (a : ℕ) = 0 then C π * X (.inl (b, j)) else 0) (fun a b => ⟨add_mem ?_ ?_, ?_⟩) b
  · rw [charpoly_companion, charpoly_map, Polynomial.coeff_map] at this
    simpa [ham, wt, smul_eq_C_mul, sub_eq_neg_add, add_comm] using neg_mem this
  · simp only [twist, of_apply]
    split_ifs
    · exact C_eq_smul_one (σ := (Fin k × Fin s) ⊕ (Fin k × Fin s)) (a := π) ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp; omega, rfl⟩)
    · exact zero_mem _
  · simp only [of_apply, C_mul']
    split_ifs with h
    · exact Submodule.smul_mem _ _ (by simpa [h, W, wt] using X_mem (K := K) (W := W) (.inl (b, j)))
    · exact zero_mem _
  · have e (i) : ∑ x, (C (B j x) : Symb K (Fin k × Fin s)) * C (res B x i).constantCoeff = if j = i then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (C : K → Symb K (Fin k × Fin s)) (congrFun₂ hB j i)
    have c (f : K⟦X⟧) : (f.map (C : K →+* Symb K (Fin k × Fin s))).constantCoeff = C f.constantCoeff := rfl
    convert_to ∑ i, ∑ x, (res B x i).constantCoeff • (X (.inr (a, x)) * X (.inl (b, i))) ∈ filt K W _ using 1
    · by_cases h : (a : ℕ) = 0 <;>
        simp [lax, twist, loweringSymbolMatrix, create, Matrix.mul_apply, h, c, add_mul, sum_add_distrib, mul_assoc (C π), ← mul_sum, e, apply_ite C] <;>
        simp only [sum_mul, smul_eq_C_mul, mul_assoc, mul_left_comm]
    · exact sum_mem fun i _ => sum_mem fun x _ => Submodule.smul_mem _ _ (mul_mem_filt (X_mem _) (X_mem _) (by simp [W, wt]; omega))

end PCurvatureTheory.Diag.Shape
