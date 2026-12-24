/- Reading edition
Prove matrix identities for reindexed block diagonals and check the Siegel
condition blockwise. Riemann theta values with rational characteristics multiply
across blocks, and the associated real periods and Galois data combine.
-/

import P.Siegel.G.GaloisTransportOfThetaFunctions
import P.Siegel.R.RiemannThetaSeriesConvergence
set_option autoImplicit false

namespace TorsionPoints2.P.BlockDiagonalSum
open Matrix Siegel2 Siegel2.GaloisActionOnDomainPoints Sum
section
variable {ι κ μ ι' κ' μ' ι'' KappaBis μ'' R R' : Type} [CommRing R] [CommRing R'] (e : ι ⊕ κ ≃ μ) (e' : ι' ⊕ κ' ≃ μ') (e'' : ι'' ⊕ KappaBis ≃ μ'')
  (A A' : Matrix ι ι' R) (B B' : Matrix κ κ' R)
def reindexedBlockDiag : Matrix μ μ' R := (fromBlocks A 0 0 B).submatrix e.symm e'.symm
theorem map_reindexedBlockDiag {f : R → R'} (h : f 0 = 0) : (reindexedBlockDiag e e' A B).map f = reindexedBlockDiag e e' (A.map f) (B.map f) := by
  rw [reindexedBlockDiag, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ h, Matrix.map_zero _ h, reindexedBlockDiag]
theorem transpose_eq : (reindexedBlockDiag e e' A B)ᵀ = reindexedBlockDiag e' e Aᵀ Bᵀ := by rw [reindexedBlockDiag, transpose_submatrix, fromBlocks_transpose]; rfl
theorem add_eq2 : reindexedBlockDiag e e' A B + reindexedBlockDiag e e' A' B' = reindexedBlockDiag e e' (A + A') (B + B') :=
  congrArg (submatrix · e.symm e'.symm) ((fromBlocks_add A 0 0 B A' 0 0 B').trans (by rw [add_zero, add_zero]))
theorem smul_eq2 (c : R) : c • reindexedBlockDiag e e' A B = reindexedBlockDiag e e' (c • A) (c • B) :=
  congrArg (submatrix · e.symm e'.symm) ((fromBlocks_smul c A 0 0 B).trans (by rw [smul_zero, smul_zero]))
theorem neg_eq2 : -reindexedBlockDiag e e' A B = reindexedBlockDiag e e' (-A) (-B) := by simpa using smul_eq2 e e' A B (-1)
theorem zero_eq2 : reindexedBlockDiag e e' (0 : Matrix ι ι' R) 0 = 0 := by simp [reindexedBlockDiag]
theorem dvd_sub_entry {N : R} (a : ∀ i j, N ∣ (A - A') i j) (b : ∀ i j, N ∣ (B - B') i j) (i : μ) (j : μ') : N ∣ (reindexedBlockDiag e e' A B - reindexedBlockDiag e e' A' B') i j := by
  rw [Matrix.sub_apply, reindexedBlockDiag, reindexedBlockDiag, submatrix_apply, submatrix_apply]
  rcases e.symm i with i | i <;> rcases e'.symm j with j | j
  exacts [a i j, by simp, by simp, b i j]
variable [Fintype ι'] [Fintype κ'] [Fintype μ']
theorem reindexedBlockDiag_mul (C : Matrix ι' ι'' R) (D : Matrix κ' KappaBis R) : reindexedBlockDiag e e' A B * reindexedBlockDiag e' e'' C D = reindexedBlockDiag e e'' (A * C) (B * D) := by
  simp [reindexedBlockDiag, fromBlocks_multiply]
theorem dotProduct_sum_split (x y : μ' → R) : x ⬝ᵥ y = x ∘ e' ∘ inl ⬝ᵥ y ∘ e' ∘ inl + x ∘ e' ∘ inr ⬝ᵥ y ∘ e' ∘ inr := (e'.sum_comp _).symm.trans (Fintype.sum_sum_type _)
theorem mul_vec_eq_of_cm_fixed_torsion (y : μ' → R) : (reindexedBlockDiag e e' A B *ᵥ y) ∘ e ∘ inl = A *ᵥ y ∘ e' ∘ inl ∧ (reindexedBlockDiag e e' A B *ᵥ y) ∘ e ∘ inr = B *ᵥ y ∘ e' ∘ inr := by
  constructor <;> funext i <;> simp [reindexedBlockDiag, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_def]
variable [DecidableEq ι'] [DecidableEq κ'] [DecidableEq μ']
theorem reindexedBlockDiag_one : reindexedBlockDiag e' e' (1 : Matrix ι' ι' R) 1 = 1 := by simp [reindexedBlockDiag]
end
variable {g g' G : ℕ} (ε : Fin g ⊕ Fin g' ≃ Fin G) {τ : CoordinateFamily g} {τ' : CoordinateFamily g'}
def hIdem4 : SymplecticIndex g ⊕ SymplecticIndex g' ≃ SymplecticIndex G := (Equiv.sumSumSumComm _ _ _ _).trans (ε.sumCongr ε)
theorem fromBlocks_eq {R : Type} [CommRing R] (a b c d : Matrix (Fin g) (Fin g) R) (a' b' c' d' : Matrix (Fin g') (Fin g') R) :
    reindexedBlockDiag (hIdem4 ε) (hIdem4 ε) (fromBlocks a b c d) (fromBlocks a' b' c' d') = fromBlocks (reindexedBlockDiag ε ε a a') (reindexedBlockDiag ε ε b b') (reindexedBlockDiag ε ε c c') (reindexedBlockDiag ε ε d d') := by
  ext (i | i) (j | j) <;> obtain ⟨i | i, rfl⟩ := ε.surjective i <;> obtain ⟨j | j, rfl⟩ := ε.surjective j <;> simp [reindexedBlockDiag, hIdem4]
theorem symplectic_form_eq (R : Type) [CommRing R] : J (Fin G) R = reindexedBlockDiag (hIdem4 ε) (hIdem4 ε) (J (Fin g) R) (J (Fin g') R) := by
  rw [J, J, J, fromBlocks_eq, ← neg_eq2, reindexedBlockDiag_one, zero_eq2]
variable (h : τ ∈ siegelProof g) (h' : τ' ∈ siegelProof g')
include h h'
theorem signMatrix : reindexedBlockDiag ε ε τ τ' ∈ siegelProof G := by
  refine ⟨(transpose_eq _ _ _ _).trans (by rw [h.1, h'.1]), ?_⟩
  rw [map_reindexedBlockDiag _ _ _ _ Complex.zero_im]
  refine .of_dotProduct_mulVec_pos ((transpose_eq _ _ _ _).trans (congrArg₂ _ h.2.1 h'.2.1)) fun x n => ?_
  rw [dotProduct_sum_split ε, (mul_vec_eq_of_cm_fixed_torsion _ _ _ _ _).1, (mul_vec_eq_of_cm_fixed_torsion _ _ _ _ _).2]
  by_cases z : x ∘ ε ∘ inl = 0
  · exact add_pos_of_nonneg_of_pos (h.2.posSemidef.dotProduct_mulVec_nonneg _) (h'.2.dotProduct_mulVec_pos fun z' =>
      n (funext (ε.surjective.forall.2 (Sum.rec (congrFun z) (congrFun z')))))
  · exact add_pos_of_pos_of_nonneg (h.2.dotProduct_mulVec_pos z) (h'.2.posSemidef.dotProduct_mulVec_nonneg _)
theorem apply_reindexedBlockDiag : hcLe2 (reindexedBlockDiag ε ε τ τ') = reindexedBlockDiag (hIdem4 ε) (hIdem4 ε) (hcLe2 τ) (hcLe2 τ') := by
  have : (reindexedBlockDiag ε ε (τ.map Complex.im) (τ'.map Complex.im))⁻¹ = reindexedBlockDiag ε ε _ _ := inv_eq_right_inv (by
    rw [reindexedBlockDiag_mul, mul_nonsing_inv _ h.2.det_pos.ne'.isUnit, mul_nonsing_inv _ h'.2.det_pos.ne'.isUnit, reindexedBlockDiag_one])
  simp only [hcLe2, fromBlocks_eq, map_reindexedBlockDiag _ _ _ _ Complex.zero_im, map_reindexedBlockDiag _ _ _ _ Complex.zero_re, this, reindexedBlockDiag_mul, add_eq2, neg_eq2]
theorem exceptionRate_reindexedBlockDiag (y : SymplecticIndex G → ℚ) : exceptionRateNNReal (reindexedBlockDiag ε ε τ τ') y = exceptionRateNNReal τ (y ∘ hIdem4 ε ∘ inl) * exceptionRateNNReal τ' (y ∘ hIdem4 ε ∘ inr) := by
  rw [epsilon_eq_first_offset_mul_ratio, epsilon_eq_first_offset_mul_ratio, epsilon_eq_first_offset_mul_ratio, complexEquality, complexEquality, complexEquality, tsum_mul_tsum_of_summable_norm (summable_norm_term2 h _) (summable_norm_term2 h' _),
    ← ((ε.arrowCongr (.refl ℤ)).symm.trans (.sumArrowEquivProdArrow _ _ _)).tsum_eq]
  refine tsum_congr fun n => Eq.trans (congrArg ex ?_) (ex_add _ _)
  rw [dotProduct_sum_split ε, dotProduct_sum_split ε (_ - _), dotProduct_sum_split ε (_ ∘ inr), (mul_vec_eq_of_cm_fixed_torsion _ _ _ _ _).1, (mul_vec_eq_of_cm_fixed_torsion _ _ _ _ _).2, add_div, add_div, add_add_add_comm (_ / 2), add_add_add_comm]
  rfl
omit h h'
theorem galoisCompatibleData_reindexedBlockDiag {σ : ℂ ≃+* ℂ} {u : ℕ → MatrixFamily g ℤ} {u' : ℕ → MatrixFamily g' ℤ} (m : GaloisCompatibleData σ τ τ u) (m' : GaloisCompatibleData σ τ' τ' u') :
    GaloisCompatibleData σ (reindexedBlockDiag ε ε τ τ') (reindexedBlockDiag ε ε τ τ') fun N => reindexedBlockDiag (hIdem4 ε) (hIdem4 ε) (u N) (u' N) := by
  obtain ⟨⟨c, c0, v⟩, c', hcPrimeNe, v'⟩ := And.intro m.val m'.val
  refine ⟨signMatrix ε m.src m'.src, signMatrix ε m.src m'.src, fun N N' a b => dvd_sub_entry _ _ _ _ _ _ (m.action_entry_compatible N N' a b) (m'.action_entry_compatible N N' a b), fun N a => (m.mul N a).imp fun k p => ⟨p.1, ?_⟩,
    c * c', mul_ne_zero c0 hcPrimeNe, fun N N' a b y => ?_⟩
  · obtain ⟨k', q, r⟩ := m'.mul N a
    rw [symplectic_form_eq ε, transpose_eq, reindexedBlockDiag_mul, reindexedBlockDiag_mul, smul_eq2]
    refine dvd_sub_entry _ _ _ _ _ _ p.2 fun i j => ?_
    simpa only [sub_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_add_sub_cancel] using dvd_add (r i j) (((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (intCast_eq_of_exp_div_eq a (p.1.symm.trans q))).mul_right (J (Fin g') ℤ i j))
  · rw [exceptionRate_reindexedBlockDiag ε m.src m'.src, exceptionRate_reindexedBlockDiag ε m.src m'.src, map_mul, mul_mul_mul_comm]
    exact congrArg₂ _ ((v N N' a b (y ∘ hIdem4 ε ∘ inl)).trans (by rw [← (mul_vec_eq_of_cm_fixed_torsion (hIdem4 ε) _ _ (u' N') y).1]; rfl)) ((v' N N' a b (y ∘ hIdem4 ε ∘ inr)).trans (by rw [← (mul_vec_eq_of_cm_fixed_torsion (hIdem4 ε) _ (u N') _ y).2]; rfl))
end TorsionPoints2.P.BlockDiagonalSum
