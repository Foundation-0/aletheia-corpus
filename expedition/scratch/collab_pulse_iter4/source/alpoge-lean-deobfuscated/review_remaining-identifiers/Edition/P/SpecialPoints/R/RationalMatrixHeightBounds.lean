/- Reading edition
Bounds heights of products, determinants, inverses and adjoint matrices over ℚ, then
constructs height-controlled generalized inverses and diagonal torsion data.
-/

import P.SpecialPoints.C.CoreStatementInterfaces
import P.SpecialPoints.R.RationalHeightArithmetic
import P.SpecialPoints.R.RationalInnerInversesAndApproximation
import P.PureShimura.N.NearbyUniqueFixedPointOfAdjoint

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B.HeightLinearAlgebra
open Matrix PureShimura2 PureShimura2.L
open GrowthBounds (ScaleAtLeast65536 E Le)

variable {B j R : ℕ} {q : ℚ}
theorem height_at_most_inv (h : HeightAtMost2 B q) : HeightAtMost2 B q⁻¹ := by
  rcases eq_or_ne q 0 with rfl | z
  · rwa [_root_.inv_zero]
  exact ⟨by simpa [Rat.num_inv, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.2 z)] using h.2,
    by rw [Rat.den_inv_of_ne_zero z]; exact h.1⟩
theorem height_prod_le_pow {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, HeightAtMost2 B (f i)) : HeightAtMost2 (B ^ s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s ha ih => rw [Finset.prod_cons, Finset.card_cons, pow_succ']; exact heightAtMost_mul (h a) ih
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ} (g : ScaleAtLeast65536 R) (l : Fintype.card κ ≤ R) (h : matrixTracedHeight j R M)
include g l h
theorem det_height_bound : tracedHeight (j + 5) R M.det := by
  rw [det_apply]
  refine tracedHeight.sum2 g (Fintype.card_perm (α := κ) ▸ (Le.pairSub l).factorial3) fun σ => ?_
  have : tracedHeight (j + 2) R (∏ i, M (σ i) i) := ⟨_, height_prod_le_pow _ fun i => (h _ i).outputMatrix g, Le.pow (fun _ => le_rfl) (.pairSub l)⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact this.neg2
theorem inv_height_bound : matrixTracedHeight (j + 6) R M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine matrixTracedHeight.smul ((det_height_bound g l h).imp fun _ a => ⟨height_at_most_inv a.1, a.2⟩) fun x y => adjugate_apply M x y ▸ det_height_bound g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [tracedHeight.one2, tracedHeight.ite6 False tracedHeight.one2, h u v]
end
theorem exists_generalized_inverse_of_bounded_height : BoundedGeneralizedInverse := fun a b _ _ R A g la lb h => by
  classical
  obtain ⟨κ, _, _, f, l, e⟩ := exists_bounded_inner_inverse A
  have m : ∀ j, matrixTracedHeight j R (A.submatrix id f) := fun j x y => .pairSub (h _ _) le_rfl
  have t : ∀ j, matrixTracedHeight j R (A.submatrix id f)ᵀ := fun j x y => m j y x
  exact ⟨_, e, fun x y => tracedHeight.heightAtMost_E_succ (k := 0) g (matrixTracedHeight.mul g (l.trans lb) (matrixTracedHeight.mul g (l.trans lb) (fun x y => matrixTracedHeight.one2 x (f y))
    (inv_height_bound g (l.trans lb) (matrixTracedHeight.mul g la (t 0) (m 0)))) (t _) x y)⟩
theorem ad_height_bound {n R' : ℕ} {L : LieLattice2 n} (s : Small2 L R') (g : ScaleAtLeast65536 R) (l : R' ≤ R) {v : Vec2 n ℚ} (h : ∀ i, tracedHeight j R (v i)) :
    matrixTracedHeight (j + 4) R (ad L ℚ v) := matrixTracedHeight.sum2 g ((Fintype.card_fin n).trans_le (s.1.trans l)) fun i => matrixTracedHeight.smul (h i) fun x y =>
  .pairSub (heightAtMost_of_int ((s.2 i x y).trans (Nat.cast_le.2 l)) (lt_of_lt_of_le (by norm_num) g)) le_rfl
theorem consequence_of_common_and_shared (lin : BoundedGeneralizedInverse) {a : Type} [Fintype a] {n k : ℕ} (g : ScaleAtLeast65536 R) (la : Fintype.card a ≤ E k R) (l : n ≤ R) {A : Matrix a (Fin n) ℚ}
    (h : ∀ x y, HeightAtMost2 (E k R) (A x y)) : ∃ π : SquareMatrix n ℚ, matrixTracedHeight 6 (E (k + 1) R) π ∧ (∀ i, A *ᵥ πᵀ i = 0) ∧ ∀ (K : Type) [Field K] [CharZero K]
      (v : Vec2 n K), A.map (Rat.castHom K) *ᵥ v = 0 → v = ∑ i, v i • fun x => (πᵀ i x : K) := by
  obtain ⟨G, e, p⟩ := lin a _ _ A (g.E k) la ((Fintype.card_fin n).trans_le (GrowthBounds.le_E_of_le k l)) h
  refine ⟨1 - G * A, matrixTracedHeight.one2.sub2 (matrixTracedHeight.mul (j := 0) (g.E _) (GrowthBounds.up la k.le_succ) (fun x y => .pairSub (p x y) le_rfl) fun x y =>
    .pairSub (h x y) (GrowthBounds.E_mono_index k.le_succ R)), fun i => funext fun x => show (A * (1 - G * A : SquareMatrix n ℚ) : Matrix a (Fin n) ℚ) x i = 0 by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, e, sub_self]; rfl, fun K _ _ v z => ?_⟩
  have : (1 - G * A).map (Rat.castHom K) *ᵥ v = v := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, sub_mulVec, one_mulVec,
      ← mulVec_mulVec, z, mulVec_zero, sub_zero]
  exact this.symm.trans (funext fun x => by simp [mulVec, dotProduct, mul_comm])
theorem main_statement_of_component_inputs : DiagonalTorsionFromGeneralizedInverse := fun lin D R ⟨g, s, y, m, b⟩ => by
  choose a a1 a2 using fun i => exists_bounded_rational_approximation g (b i)
  obtain ⟨v, hVEq⟩ : ∃ v : Vec2 D.n ℚ, ∀ i, (a i / (R ^ 8 : ℕ) : ℚ) = v i := ⟨_, fun _ => rfl⟩
  have p : ∀ i, tracedHeight 4 R (v i) := fun i => ⟨_, heightAtMost_iff.2 ⟨a i, _, a1 i, pow_pos (lt_of_lt_of_le (by norm_num) g) 8,
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by norm_num) g)).trans (Nat.le_succ _), (hVEq i).symm⟩,
    (((Le.pairSub (j := 0) le_rfl).pow .discriminant_estimates_le_bound).mul (.pairSub le_rfl)).add .discriminant_estimates_le_bound⟩
  simp only [hVEq] at a2
  obtain ⟨x, x1, -, hX0Prop, hX1Prop⟩ := GrowthHypothesis.exists_nearby_unique_adjoint_zero D y m (countable_algebraicClosure_rat v) (by
    have := scaled_trace_quadratic_form_le_one g s.1 (c := fun i => (D.L.c i).map Int.cast) (fun i j k => by rw [map_apply]; exact_mod_cast s.2 i j k) b (w := countable_algebraicClosure_rat v - y) a2
    rwa [show (of fun i j => _) = killingMatrix2 D.L ℝ from Matrix.ext fun i j => by simp [killingMatrix2, trace, mul_apply]] at this)
  have c := (Fintype.card_fin D.n).trans_le s.1
  obtain ⟨π, p1, p2, hPiSpec⟩ := consequence_of_common_and_shared lin (k := 1) g (GrowthBounds.le_E_of_le 1 c) s.1 fun x y => tracedHeight.heightAtMost_E_succ (k := 0) g (ad_height_bound s g le_rfl p x y)
  obtain ⟨u, u1, hUBound, hUSpec⟩ := consequence_of_common_and_shared lin (k := 3) (A := of fun (i : Option (Fin D.n) × Fin D.n) => ad D.L ℚ (i.1.elim v πᵀ) i.2) g
    (GrowthBounds.up (j := 1) (GrowthBounds.le_E_one_of_Le g (by
      rw [Fintype.card_prod, Fintype.card_option]; exact (((Le.pairSub (j := 0) c).add .discriminant_estimates_le_bound).mul (.pairSub c)).mono))) s.1 fun i k =>
    tracedHeight.heightAtMost_E_succ g (ad_height_bound (j := 6) s (g.E 2) (GrowthBounds.le_E 2 R) (fun l => by
      rcases i with ⟨_ | i, _⟩
      exacts [.pairSub (tracedHeight.heightAtMost_E_succ (k := 0) g (p l)) (GrowthBounds.E_mono_index one_le_two R), p1 l i]) i.2 k)
  have z : ∀ (i : Option _) l, ad D.L ℚ (i.elim v πᵀ) *ᵥ uᵀ l = 0 := fun i l => funext fun k => congrFun (hUBound l) (i, k)
  refine ⟨x, uᵀ, ⟨x1, fun k l => ?_, ?_⟩, fun k i => tracedHeight.heightAtMost_E_succ g (u1 i k)⟩
  · rw [hPiSpec ℚ (uᵀ k) (z none k), ad_sum, sum_mulVec]
    exact Finset.sum_eq_zero fun i _ => by rw [ad_smul, smul_mulVec]; exact smul_eq_zero_of_right _ (z (some i) l)
  · rw [hUSpec ℝ x (funext fun i => congrFun (show realMatrix (ad D.L ℚ (i.1.elim v πᵀ)) *ᵥ x = 0 by
      rw [← ad_rat_cast_real]
      rcases i with ⟨_ | i, _⟩
      · exact (hX0Prop x x1).2 rfl
      · exact (ad_mul_vec_antisymm _ _).trans (neg_eq_zero.2 (hX1Prop _ ((ad_cast_mulVec_cast _ _).trans ((congrArg countable_algebraicClosure_rat (p2 i)).trans
          (funext fun _ => Rat.cast_zero)))))) i.2)]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end PureShimuraBounds2.B.HeightLinearAlgebra
