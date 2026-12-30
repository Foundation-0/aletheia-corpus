import PCurvature.Units.OperatorAction.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
namespace PCurvatureTheory.Diag.Shape
open Matrix Finset Polynomial
variable {S m n : Type} [CommRing S]

theorem coeff_prod_top (T : Finset n) {f : n → S[X]} {d : n → ℕ} (h : ∀ i, (f i).natDegree ≤ d i) :
    (∏ i ∈ T, f i).coeff (∑ i ∈ T, d i) = ∏ i ∈ T, (f i).coeff (d i) := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons i T _ H =>
    rw [prod_cons, sum_cons, prod_cons, coeff_mul_add_eq_of_natDegree_le (h i) ((natDegree_prod_le _ _).trans (sum_le_sum fun i _ => h i)), H]

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem det_top {F : Matrix n n S[X]} (d : n → ℕ) (h : ∀ i j, (F i j).natDegree ≤ d j) :
    F.det.natDegree ≤ ∑ j, d j ∧ F.det.coeff (∑ j, d j) = (of fun i j => (F i j).coeff (d j)).det := by
  simp only [det_apply, finsetSum_coeff, coeff_smul, coeff_prod_top _ fun _ => h _ _, of_apply, and_true]
  exact natDegree_sum_le_of_forall_le _ _ fun τ _ => (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans (sum_le_sum fun _ _ => h _ _))

theorem exists_det (M : Matrix m m S) (A : Matrix n n S) (U : Matrix n m S) (V : Matrix m n S) :
    ∃ G : ℕ → S, ∀ {T : Type} [CommRing T] (φ : S →+* T) (w : T) ρ, (scalar m w - M.map φ) * ρ = 1 →
      M.charpoly.eval₂ φ w * ((A.map φ - U.map φ * ρ * V.map φ).det - φ A.det) = ∑ i ∈ range (Fintype.card m), φ (G i) * w ^ i := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact ⟨0, fun φ _ _ _ => φ.codomain_trivial.elim _ _⟩
  let F := fromBlocks M.charmatrix (V.map C) (U.map C) (A.map C)
  obtain ⟨h₁, h₂⟩ := det_top (F := F) (Sum.elim 1 0) (by
    rintro (i | i) (j | j)
    · exact (charmatrix_apply_natDegree_le i j).trans (by split_ifs <;> simp)
    all_goals simp [F])
  rw [show (of fun i j => (F i j).coeff (Sum.elim 1 0 j)) = fromBlocks 1 V 0 A by
    ext (i | i) (j | j) <;> simp [F, coeff_C, charmatrix_apply, diagonal_apply, Matrix.one_apply, apply_ite (Polynomial.coeff · 1)]] at h₂
  simp at h₁ h₂
  refine ⟨fun i => (F.det - M.charpoly * C A.det).coeff i, fun φ w ρ h => ?_⟩
  have e : M.charmatrix.map (eval₂RingHom φ w) = scalar m w - M.map φ := by
    ext i j
    simp [charmatrix_apply, diagonal_apply, apply_ite (eval₂ φ w)]
  let := invertibleOfRightInverse _ _ h
  have H := eval₂_eq_sum_range' φ (Nat.lt_succ_of_le ((natDegree_sub_le _ (M.charpoly * C A.det)).trans
    (max_le h₁ ((natDegree_mul_C_le _ _).trans M.charpoly_natDegree_eq_dim.le)))) w
  have top := M.charpoly_monic.coeff_natDegree
  rw [charpoly_natDegree_eq_dim] at top
  rw [sum_range_succ, coeff_sub, coeff_mul_C, h₂, top, one_mul, sub_self, map_zero, zero_mul, add_zero] at H
  rw [← H, eval₂_sub, eval₂_mul, eval₂_C, mul_sub, ← coe_eval₂RingHom, charpoly, (eval₂RingHom φ w).map_det, (eval₂RingHom φ w).map_det]
  simp only [RingHom.mapMatrix_apply, F, fromBlocks_map, e, det_fromBlocks₁₁, invOf_eq_right_inv h]
  simp [Function.comp_def]

theorem exists_charpoly (M : Matrix m m S) (A : Matrix n n S) (U : Matrix n m S) (V : Matrix m n S) (b : ℕ) :
    ∃ G : ℕ → S, ∀ {T : Type} [CommRing T] (φ : S →+* T) (w : T) ρ, (scalar m w - M.map φ) * ρ = 1 →
      M.charpoly.eval₂ φ w * ((A.map φ + U.map φ * ρ * V.map φ).charpoly.coeff b - φ (A.charpoly.coeff b)) =
        ∑ i ∈ range (Fintype.card m), φ (G i) * w ^ i := by
  obtain ⟨G, H⟩ := exists_det (M.map C) A.charmatrix (U.map C) (V.map C)
  refine ⟨fun i => (G i).coeff b, fun φ w ρ h => ?_⟩
  have c {α β : Type} (N : Matrix α β S) : (N.map C).map (mapRingHom φ) = (N.map φ).map C := by ext : 1; simp
  have := congrArg (Polynomial.coeff · b) (H (mapRingHom φ) (C w) (ρ.map C) (by
    rw [c]; simpa [Matrix.map_mul, Matrix.map_sub] using congrArg (·.map C) h))
  have e : A.charmatrix.map (mapRingHom φ) - (U.map φ).map C * ρ.map C * (V.map φ).map C = (A.map φ + U.map φ * ρ * V.map φ).charmatrix := by
    rw [coe_mapRingHom, ← charmatrix_map, charmatrix, charmatrix, map_add, sub_sub, ← Matrix.map_mul, ← Matrix.map_mul]; rfl
  rw [c, c, e, charpoly_map, eval₂_map, mapRingHom_comp_C, ← hom_eval₂] at this
  simpa [← charpoly.eq_1, ← C_pow, -map_pow] using this

theorem exists_matrix {p s : ℕ} [Fact p.Prime] (D : Nodes p s) :
    ∃ (γ : Fin s → ℤ_[p]) (M : Matrix (Fin s) (Fin s) ℤ_[p]), M.charpoly = D.lead ∧ ∀ j, (scalar (Fin s) (D.c j) - M) j = γ := by
  choose γ hγ using fun j => (IsUnit.prod_iff.2 fun i (h : i ∈ univ.erase j) => D.apart (ne_of_mem_erase h).symm).dvd (a := D.lead.eval (D.c j))
  let M := diagonal D.c - of fun _ => γ
  refine ⟨γ, M, ?_, fun j => by ext; simp [M, diagonal_apply]⟩
  have d : M.charpoly.degree = D.lead.degree := by simp [degree_eq_natDegree D.monic.ne_zero, D.natDegree]
  refine eq_of_degree_le_of_eval_index_eq (v := D.c) univ (fun i _ j _ h => by_contra fun e => by simpa [h] using D.apart e) (by simp) d
    (by rw [M.charpoly_monic, D.monic]) fun j _ => ?_
  rw [eval_charpoly, det_eq_of_forall_row_eq_smul_add_const (B := updateRow (diagonal fun i => D.c j - D.c i) j γ) (fun i => if i = j then 0 else 1) j (by simp)]
  · rw [← cramer_transpose_apply, diagonal_transpose, cramer_eq_adjugate_mulVec, adjugate_diagonal, mulVec_diagonal, hγ]
  · intro a b
    simp only [M, Matrix.sub_apply, scalar_apply, diagonal_apply, updateRow_apply, of_apply]
    split_ifs <;> simp_all <;> ring

end PCurvatureTheory.Diag.Shape
