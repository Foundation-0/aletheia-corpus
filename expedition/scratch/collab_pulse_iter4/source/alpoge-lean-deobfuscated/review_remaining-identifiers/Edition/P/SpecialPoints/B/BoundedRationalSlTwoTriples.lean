/- Reading edition
Constructs compatible rational sl2 triples with controlled heights and an integral
simultaneous eigenbasis using a quintic identity and explicit weight operators.
-/

import P.PureShimura.K.KillingFormJacobsonMorozovTriples
import P.SpecialPoints.R.RationalMatrixHeightBounds
import P.SpecialPoints.A.AckermannGrowthAndDefinableCoordinates
import P.SpecialPoints.I.IteratedGrowthBoundInstances
import P.SpecialPoints.R.RootsOfBoundedIntegerPolynomials

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.RationalSlTwoWeights
open PureShimura2 PureShimura2.L Matrix
variable {K : Type} [Field K] [CharZero K]
section
variable {n : ℕ} {A E F H H' : SquareMatrix n K} {u v : Vec2 n K} {l : ℤ}

def hFirstProduct2 (H : SquareMatrix n K) (v : Vec2 n K) : Prop := H *ᵥ H *ᵥ H *ᵥ H *ᵥ H *ᵥ v = (5 : K) • H *ᵥ H *ᵥ H *ᵥ v - (4 : K) • H *ᵥ v
def mulVecAddIntSmul (H : SquareMatrix n K) (c : ℤ) (v w : Vec2 n K) : Vec2 n K := H *ᵥ w + (c : K) • v
def blockProjectionMatrix (H : SquareMatrix n K) (l : ℤ) (v : Vec2 n K) : Vec2 n K :=
  (24 : K)⁻¹ • mulVecAddIntSmul H (l ^ 4 - 5 * l ^ 2 + 4) v (mulVecAddIntSmul H (l ^ 3 - 5 * l) v (mulVecAddIntSmul H (l ^ 2 - 5) v (mulVecAddIntSmul H l v v)))
theorem weight_component_eigenvector (p : hFirstProduct2 H v) (b : |l| ≤ 2) : H *ᵥ blockProjectionMatrix H l v = (l : K) • blockProjectionMatrix H l v := by
  simp only [blockProjectionMatrix, mulVecAddIntSmul, mulVec_add, mulVec_smul]
  rw [p]
  obtain ⟨b, c⟩ := abs_le.1 b
  interval_cases l <;> (push_cast; module)
theorem mem_of_weight_components_mem (H : SquareMatrix n K) {W : Submodule K (Vec2 n K)} (h : ∀ l : ℤ, |l| ≤ 2 → blockProjectionMatrix H l v ∈ W) : v ∈ W := by
  have : v = blockProjectionMatrix H (-2) v + (-4 : K) • blockProjectionMatrix H (-1) v + (6 : K) • blockProjectionMatrix H 0 v + (-4 : K) • blockProjectionMatrix H 1 v + blockProjectionMatrix H 2 v := by
    simp only [blockProjectionMatrix, mulVecAddIntSmul, mulVec_add, mulVec_smul]; push_cast; module
  rw [this]
  exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (h _ (by decide)) (W.smul_mem _ (h _ (by decide))))
    (W.smul_mem _ (h _ (by decide)))) (W.smul_mem _ (h _ (by decide)))) (h _ (by decide))
theorem weight_component_preserves_eigenvalue {μ : K} (c : ∀ v, A *ᵥ H *ᵥ v = H *ᵥ A *ᵥ v) (w : A *ᵥ v = μ • v) : A *ᵥ blockProjectionMatrix H l v = μ • blockProjectionMatrix H l v := by
  simp only [blockProjectionMatrix, mulVecAddIntSmul, mulVec_add, mulVec_smul, c, w]; module
theorem map_neg_two_component_eq {μ : K} (c : ∀ v, A *ᵥ H *ᵥ v = H *ᵥ A *ᵥ v - μ • A *ᵥ v) (w : A *ᵥ v = u) (q : H *ᵥ u = (μ - 2) • u) :
    A *ᵥ blockProjectionMatrix H (-2) v = u := by
  simp only [blockProjectionMatrix, mulVecAddIntSmul, mulVec_add, mulVec_sub, mulVec_smul, c, w, q]; push_cast; module
theorem outputMatrix (p : hFirstProduct2 H v) (w : H *ᵥ v = (l : K) • v) (b : 2 < |l|) : v = 0 := by
  have z : (((l + 2) * (l + 1) * l * (l - 1) * (l - 2) : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (by
    simp only [ne_eq, mul_eq_zero, not_or]; rcases lt_abs.1 b with b | b <;> omega)
  simp only [hFirstProduct2, w, mulVec_smul] at p
  refine (smul_eq_zero.1 ?_).resolve_left z
  push_cast
  linear_combination (norm := module) p

variable (e3 : ∀ v, E *ᵥ E *ᵥ E *ᵥ v = 0) (hCommEF : ∀ v, E *ᵥ F *ᵥ v = F *ᵥ E *ᵥ v + H *ᵥ v)
  (he : ∀ v, H *ᵥ E *ᵥ v = E *ᵥ H *ᵥ v + (2 : K) • E *ᵥ v)
include e3 hCommEF he
theorem legendreA2 (v) : E *ᵥ E *ᵥ H *ᵥ v = (-2 : K) • E *ᵥ E *ᵥ v := by
  have := e3 (F *ᵥ v)
  simp only [hCommEF, he, mulVec_add, mulVec_smul] at this
  rw [e3, mulVec_zero] at this
  linear_combination (norm := module) (3 : K)⁻¹ • this
theorem weight_quadratic_on_image_of_E (z : E *ᵥ E *ᵥ v = 0) : H *ᵥ H *ᵥ E *ᵥ v = (3 : K) • H *ᵥ E *ᵥ v - (2 : K) • E *ᵥ v := by
  have : H *ᵥ E *ᵥ E *ᵥ F *ᵥ v = (2 : K) • E *ᵥ E *ᵥ F *ᵥ v := by
    generalize F *ᵥ v = w
    simp only [he, mulVec_add, mulVec_smul, legendreA2 e3 hCommEF he]; module
  simp only [hCommEF, he, mulVec_add, mulVec_smul, z, mulVec_zero] at this ⊢
  linear_combination (norm := module) (2 : K)⁻¹ • this
theorem weight_cubic_on_ker_E (z : E *ᵥ v = 0) : H *ᵥ H *ᵥ H *ᵥ v = (3 : K) • H *ᵥ H *ᵥ v - (2 : K) • H *ᵥ v := by
  have e : E *ᵥ F *ᵥ v = H *ᵥ v := by rw [hCommEF, z, mulVec_zero, zero_add]
  refine e ▸ weight_quadratic_on_image_of_E e3 hCommEF he ?_
  simpa only [e, z, mulVec_zero, smul_zero, add_zero] using (he v).symm
theorem quintic_of_E_kills_shift (z : E *ᵥ (H *ᵥ v + (2 : K) • v) = 0) : hFirstProduct2 H v := by
  have k := weight_cubic_on_ker_E e3 hCommEF he z
  have k' := congrArg (H *ᵥ ·) k
  simp only [hFirstProduct2, mulVec_add, mulVec_sub, mulVec_smul] at k k' ⊢
  linear_combination (norm := module) k + k'
theorem leading_block_matrix_bound (v) : E *ᵥ (H *ᵥ H *ᵥ H *ᵥ v + (3 : K) • H *ᵥ H *ᵥ v + (2 : K) • H *ᵥ v) = 0 := by
  have := weight_quadratic_on_image_of_E e3 hCommEF he (v := H *ᵥ v + (2 : K) • v) (by simp only [mulVec_add, mulVec_smul, legendreA2 e3 hCommEF he]; module)
  simp only [he, mulVec_add, mulVec_smul] at this ⊢
  linear_combination (norm := module) this
theorem hScaledG (v) : hFirstProduct2 H (H *ᵥ v) := by
  have k := weight_cubic_on_ker_E e3 hCommEF he (leading_block_matrix_bound e3 hCommEF he v)
  simp only [hFirstProduct2, mulVec_add, mulVec_smul] at k ⊢
  linear_combination (norm := module) k
variable (hf : ∀ v, H *ᵥ F *ᵥ v = F *ᵥ H *ᵥ v - (2 : K) • F *ᵥ v)
include hf
theorem mul_vec_eq_zero_of_mul_vec_sq_eq_zero (z : H *ᵥ H *ᵥ v = 0) : H *ᵥ v = 0 := by
  have h1 : E *ᵥ H *ᵥ v = 0 := by
    have := leading_block_matrix_bound e3 hCommEF he v
    simp only [z, mulVec_add, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (2 : K)⁻¹ • this
  have h2 : E *ᵥ E *ᵥ v = 0 := by
    have := legendreA2 e3 hCommEF he v
    rw [h1, mulVec_zero] at this
    linear_combination (norm := module) (2 : K)⁻¹ • this
  have h3 : F *ᵥ H *ᵥ v = 0 := by
    have := hScaledG e3 hCommEF he (F *ᵥ v)
    simp only [hFirstProduct2, hf, z, mulVec_sub, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (-48 : K)⁻¹ • this
  have h4 : F *ᵥ F *ᵥ v = 0 := by
    have := hScaledG e3 hCommEF he (F *ᵥ F *ᵥ v)
    simp only [hFirstProduct2, hf, h3, mulVec_sub, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (2880 : K)⁻¹ • this
  have h5 : E *ᵥ E *ᵥ F *ᵥ F *ᵥ v = 0 := by rw [h4, mulVec_zero, mulVec_zero]
  simp only [hCommEF, he, hf, h1, h2, h3, mulVec_add, mulVec_sub, mulVec_smul, mulVec_zero] at h5
  linear_combination (norm := module) (-2 : K)⁻¹ • h5
theorem hAux12 (v) : hFirstProduct2 H v := by
  have k := hScaledG e3 hCommEF he v
  have := mul_vec_eq_zero_of_mul_vec_sq_eq_zero e3 hCommEF he hf (v := H *ᵥ H *ᵥ H *ᵥ H *ᵥ v - (5 : K) • H *ᵥ H *ᵥ v + (4 : K) • v) (by
    simp only [hFirstProduct2, mulVec_add, mulVec_sub, mulVec_smul] at k ⊢; linear_combination (norm := module) k)
  simp only [hFirstProduct2, mulVec_add, mulVec_sub, mulVec_smul] at this ⊢
  linear_combination (norm := module) this
end

variable {D : Datum2}
section
variable {e h f x v : Vec2 D.n K} {μ ν : K}
def hBetaLe5 (e h f : Vec2 D.n K) : Prop := ad D.L K e ^ 3 = 0 ∧ ad D.L K e *ᵥ f = h ∧
  ad D.L K h *ᵥ e = (2 : K) • e ∧ ad D.L K h *ᵥ f = -((2 : K) • f)
omit [CharZero K] in
theorem finiteness_branch_of_auxiliary_results (t : ad D.L K e ^ 3 = 0) (v) : ad D.L K e *ᵥ ad D.L K e *ᵥ ad D.L K e *ᵥ v = 0 := by
  rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', t, zero_mulVec]
omit [CharZero K] in
theorem finalCost (t : ad D.L K e *ᵥ f = h) (v) : ad D.L K e *ᵥ ad D.L K f *ᵥ v = ad D.L K f *ᵥ ad D.L K e *ᵥ v + ad D.L K h *ᵥ v := by
  rw [base_scale_input, t, add_comm]
omit [CharZero K] in
theorem netParams (t : ad D.L K h *ᵥ e = μ • e) (v) : ad D.L K h *ᵥ ad D.L K e *ᵥ v = ad D.L K e *ᵥ ad D.L K h *ᵥ v + μ • ad D.L K e *ᵥ v := by
  rw [finalCost t, ad_smul, smul_mulVec]
omit [CharZero K] in
theorem ad_weight_add (t : ad D.L K h *ᵥ e = μ • e) (s : ad D.L K h *ᵥ v = ν • v) :
    ad D.L K h *ᵥ ad D.L K e *ᵥ v = (ν + μ) • ad D.L K e *ᵥ v := by rw [netParams t, s, mulVec_smul, add_smul]
omit [CharZero K] in
theorem genericFiberMap (t : ad D.L K h *ᵥ e = 0) (v) : ad D.L K h *ᵥ ad D.L K e *ᵥ v = ad D.L K e *ᵥ ad D.L K h *ᵥ v := by
  rw [finalCost t, ad_zero, zero_mulVec, add_zero]
theorem ad_quintic_of_triple (t : hBetaLe5 e h f) (v) : hFirstProduct2 (ad D.L K h) v := hAux12 (finiteness_branch_of_auxiliary_results t.1) (finalCost t.2.1) (netParams t.2.2.1) (fun v => by
  rw [finalCost t.2.2.2, ad_neg, ad_smul, neg_mulVec, smul_mulVec, sub_eq_add_neg]) v
theorem triple_of_double_ad_eq_neg_two (t : ad D.L K e ^ 3 = 0) (s : (ad D.L K e * ad D.L K e) *ᵥ f = (-2 : K) • e) :
    hBetaLe5 e (ad D.L K e *ᵥ f) (blockProjectionMatrix (ad D.L K (ad D.L K e *ᵥ f)) (-2) f) := by
  have w : ad D.L K (ad D.L K e *ᵥ f) *ᵥ e = (2 : K) • e := by rw [ad_mul_vec_antisymm, mulVec_mulVec, s, neg_smul, neg_neg]
  refine ⟨t, map_neg_two_component_eq (fun v => eq_sub_of_add_eq (netParams w v).symm) rfl (by rw [ad_mulVec_self, sub_self, zero_smul]), w, ?_⟩
  rw [weight_component_eigenvector (quintic_of_E_kills_shift (finiteness_branch_of_auxiliary_results t) (finalCost rfl) (netParams w) (by rw [mulVec_add, mulVec_smul, ← netParams w, ad_mulVec_self])) (by decide)]
  push_cast; module
theorem weight_two_of_killing_orthogonal (t : hBetaLe5 e h f) (o : ∀ l : ℤ, -1 ≤ l → ∀ w, ad D.L K h *ᵥ w = (l : K) • w → w ⬝ᵥ killingMatrix2 D.L K *ᵥ x = 0) :
    ad D.L K h *ᵥ x = (2 : K) • x := by
  refine sub_eq_zero.1 (FiniteGrowthAlgebra.evalSup.auxNode (killing_det_ne_zero D.mem) fun v => ?_)
  refine mem_of_weight_components_mem (ad D.L K h) (W := LinearMap.ker ((dotProductBilin K K).flip _)) fun l b => ?_
  have g := weight_component_eigenvector (ad_quintic_of_triple t v) b
  show blockProjectionMatrix _ l v ⬝ᵥ _ = 0
  generalize blockProjectionMatrix _ l v = w at g
  have k := killing_ad_mulVec_left (L := D.L) h w x
  rw [g, smul_dotProduct] at k
  rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, ← neg_eq_iff_eq_neg.2 k]
  rcases (abs_le.1 b).1.eq_or_lt with rfl | c
  · push_cast; module
  · rw [o l c w g]; module
theorem hermitianDomain2 {h₁ h₂ : Vec2 D.n K} {l₁ l₂ : ℤ} (t : ad D.L K e *ᵥ f = h) (p₁ : ∀ v, hFirstProduct2 (ad D.L K h₁) v) (p₂ : ∀ v, hFirstProduct2 (ad D.L K h₂) v)
    (w₁ : ad D.L K h₁ *ᵥ e = (2 : K) • e) (w₂ : ad D.L K h₂ *ᵥ f = (-2 : K) • f) (v₁ : ad D.L K h₁ *ᵥ v = (l₁ : K) • v)
    (v₂ : ad D.L K h₂ *ᵥ v = (l₂ : K) • v) (b₁ : 0 < l₁) (b₂ : l₂ < 0) : ad D.L K h *ᵥ v = 0 := by
  have := finalCost t v
  rw [outputMatrix (l := l₁ + 2) (p₁ (ad D.L K e *ᵥ v)) (by push_cast; exact ad_weight_add w₁ v₁) (lt_abs.2 (.inl (by omega))),
    outputMatrix (l := l₂ + -2) (p₂ (ad D.L K f *ᵥ v)) (by push_cast; exact ad_weight_add w₂ v₂) (lt_abs.2 (.inr (by omega))), mulVec_zero, mulVec_zero, zero_add] at this
  exact this.symm
end

open PureShimuraBounds2.B PureShimuraBounds2.B.HeightLinearAlgebra Finset
open GrowthBounds (E)
variable {R Q j k a : ℕ} {e x v w : Vec2 D.n ℚ} {q : ℚ}
theorem height_of_polynomial_bound (h : flagWeightsSatisfy R q) : HeightAtMost2 R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, K.EqualityExpansion.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := K.EqualityExpansion.inv2 p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ K.EqualityExpansion.den p1 c' e']
open Polynomial in
theorem haLe4 (h : HeightAtMost2 R q) : flagWeightsSatisfy R q := by
  have a0 : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 q.den_nz
  refine ⟨C (q.den : ℤ) * X + C (-q.num), fun z => a0 ((leadingCoeff_linear a0).symm.trans (leadingCoeff_eq_zero.2 z)),
    natDegree_linear_le.trans (q.den_pos.trans_le h.2), fun i => ?_, by simp⟩
  have := h.1
  have := h.2
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_C, Int.abs_eq_natAbs]
  split_ifs <;> omega
theorem tower_le_ack_of_index_le_nine_mul_sq (g : ScaleAtLeast65536 R) (l : k ≤ 9 * (R * R)) : E k R ≤ A 1 R := by
  have t : ∀ x j, GrowthBounds.slotDegree j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [GrowthBounds.tower_succ2, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  have u : ∀ k, E k R ≤ ack 5 (R + 2 * k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 5 R).le
    | succ k i =>
      rw [GrowthBounds.E_succ, show R + 2 * (k + 1) = R + 2 * k + 1 + 1 from rfl, ack_succ_succ 4, ack_succ_succ 4]
      exact (t _ _).trans (ack_mono_right 4 ((show _ ≤ ack 2 (ack 5 (R + 2 * k)) by rw [ack_two]; omega).trans
        (ack_mono_left _ (show 2 ≤ 4 by omega))))
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by unfold ScaleAtLeast65536 at g; omega⟩
  refine (u k).trans (le_of_le_of_eq (ack_mono_right 5 (le_trans ?_ ((N.add_three_pow_self_le_two_pow_two_pow r).trans (N.hundred_le_lam r)))) (ack_succ_succ 5 r).symm)
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 3 ≤ r + 3 by omega))
  have : 20 * (r + 3) ^ 2 ≤ (r + 3) * (r + 3) ^ 2 := Nat.mul_le_mul_right _ (by unfold ScaleAtLeast65536 at g; omega)
  nlinarith
theorem right_independent_of_basis_change {n : ℕ} {T : Set (Vec2 n ℤ)} (h : ⊤ ≤ Submodule.span ℚ (matrixCentralizer '' T)) : ∃ P : SquareMatrix n ℤ, P.det ≠ 0 ∧ ∀ i, Pᵀ i ∈ T := by
  obtain ⟨κ, f, -, s, l⟩ := exists_linearIndependent' ℚ fun w : T => matrixCentralizer w.1
  rw [Set.image_eq_range, ← s] at h
  let σ := (Pi.basisFun ℚ (Fin n)).indexEquiv (Module.Basis.mk l h)
  refine ⟨(of fun i => (f (σ i)).1)ᵀ, fun z => ?_, fun i => (f (σ i)).2⟩
  have : IsUnit (of fun i => matrixCentralizer (f (σ i)).1) := linearIndependent_rows_iff_isUnit.1 (l.comp σ σ.injective)
  rw [det_transpose] at z
  exact ((isUnit_iff_isUnit_det _).1 this).ne_zero ((Int.cast_det (R := ℚ) _).symm.trans ((congrArg _ z).trans Int.cast_zero))

def IsIrreducibleClosed (R j : ℕ) (v : Vec2 D.n ℚ) : Prop := ∀ i, HeightAtMost2 (E j R) (v i)
theorem IsIrreducibleClosed.mono (h : IsIrreducibleClosed R j v) (l : j ≤ k) : IsIrreducibleClosed R k v := fun i => heightAtMost_mono (h i) (GrowthBounds.E_mono_index l R)
theorem IsIrreducibleClosed.coord_height_bound (h : IsIrreducibleClosed R j v) (k i) : tracedHeight k (E j R) (v i) := .pairSub (h i) le_rfl
theorem gradingPoly {c : ℤ} (b : |c| ≤ 99) : tracedHeight j Q c := ⟨99, heightAtMost_of_int b (by decide), .discriminant_estimates_le_bound⟩
theorem hWitness (g : ScaleAtLeast65536 Q) (l : D.n ≤ Q) {M : SquareMatrix D.n ℚ} (m : matrixTracedHeight j Q M) (b : ∀ i, tracedHeight j Q (v i)) (i) : tracedHeight (j + 4) Q ((M *ᵥ v) i) :=
  tracedHeight.sum2 g (.pairSub ((Fintype.card_fin _).trans_le l)) fun i' => (m i i').mul (b i')
theorem logHeight2 (g : ScaleAtLeast65536 Q) (l : D.n ≤ Q) {M : SquareMatrix D.n ℚ} (m : matrixTracedHeight 4 Q M) (b : ∀ i, tracedHeight 0 Q (v i)) {c : ℤ} (d : |c| ≤ 99)
    (p : ∀ i, tracedHeight j Q (w i)) (i) : tracedHeight (j + 10) Q (mulVecAddIntSmul M c v w i) :=
  (hWitness (j := j + 4) g l m.mono (fun i => (p i).mono) i).add ((gradingPoly d).mul (b i)).mono
variable (g : ScaleAtLeast65536 R) (s : Small2 D.L R)
include g
theorem exists_bounded_integral_multiple (h : IsIrreducibleClosed R j v) : ∃ (d : ℚ) (w : Vec2 D.n ℤ), d ≠ 0 ∧ matrixCentralizer w = d • v ∧ ∀ i, |w i| ≤ E (j + 1) R := by
  have p := (E j R).factorial_pos
  refine ⟨(E j R).factorial, fun i => (((E j R).factorial : ℚ) * v i).num, Nat.cast_ne_zero.2 p.ne', funext fun i => ?_, fun i => ?_⟩
  · obtain ⟨c, e⟩ := Nat.dvd_factorial (v i).den_pos (h i).2
    refine Rat.coe_int_num_of_den_eq_one ?_
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  · rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.2 ((tracedHeight.mul ⟨_, ⟨by simp, p⟩, (GrowthBounds.Le.pairSub (j := 0) le_rfl).factorial3⟩ (h.coord_height_bound 2 i)).heightAtMost_E_succ g).1
include s
theorem ad_matrix_bound_of_vector_height (h : IsIrreducibleClosed R j x) : matrixTracedHeight 4 (E j R) (ad D.L ℚ x) := ad_height_bound s (GrowthBounds.ScaleAtLeast65536.E g j) (GrowthBounds.le_E j R) (h.coord_height_bound 0)
theorem ad_mul_vec_height_bound (h : IsIrreducibleClosed R j x) (b : IsIrreducibleClosed R j v) : IsIrreducibleClosed R (j + 1) (ad D.L ℚ x *ᵥ v) := fun i =>
  (hWitness (GrowthBounds.ScaleAtLeast65536.E g j) (GrowthBounds.le_E_of_le j s.1) (ad_matrix_bound_of_vector_height g s h) (b.coord_height_bound 4) i).heightAtMost_E_succ g
theorem weight_component_height_bound (h : IsIrreducibleClosed R j x) (b : IsIrreducibleClosed R j v) {l : ℤ} (c : |l| ≤ 2) : IsIrreducibleClosed R (j + 1) (blockProjectionMatrix (ad D.L ℚ x) l v) := fun i => by
  have t := fun j' w => @logHeight2 D _ j' v w (GrowthBounds.ScaleAtLeast65536.E g j) (GrowthBounds.le_E_of_le j s.1) _ (ad_matrix_bound_of_vector_height g s h) (b.coord_height_bound 0)
  obtain ⟨c, d⟩ := abs_le.1 c
  refine (tracedHeight.mul ((gradingPoly (c := 24) (by decide)).imp fun _ a => ⟨height_at_most_inv a.1, a.2⟩)
    (t _ _ ?_ (t _ _ ?_ (t _ _ ?_ (t _ _ ?_ (b.coord_height_bound 0)))) i)).heightAtMost_E_succ g <;> interval_cases l <;> decide
theorem exists_bounded_double_ad_preimage (h : IsIrreducibleClosed R j e) (c : ad D.L ℚ e ^ 3 = 0) : ∃ z, IsIrreducibleClosed R (j + 3) z ∧ (ad D.L ℚ e * ad D.L ℚ e) *ᵥ z = (-2 : ℚ) • e := by
  obtain ⟨z, hz'⟩ := FiniteGrowthAlgebra.evalSup.exists_ad_sq_preimage_of_nilpotent (killing_det_ne_zero D.mem) ⟨3, c⟩
  have n := fun j => (Fintype.card_fin _).trans_le (GrowthBounds.le_E_of_le j s.1)
  obtain ⟨G, p, b⟩ := exists_generalized_inverse_of_bounded_height _ _ _ _ (GrowthBounds.ScaleAtLeast65536.E g (j + 1)) (n _) (n _) fun x y =>
    (matrixTracedHeight.mul (GrowthBounds.ScaleAtLeast65536.E g j) (n j) (ad_matrix_bound_of_vector_height g s h) (ad_matrix_bound_of_vector_height g s h) x y).heightAtMost_E_succ g
  refine ⟨G *ᵥ ((-2 : ℚ) • e), fun i => (hWitness (j := 1) (GrowthBounds.ScaleAtLeast65536.E g (j + 2)) (GrowthBounds.le_E_of_le _ s.1) (fun x y => .pairSub (b x y) le_rfl)
    (fun i => (gradingPoly (c := -2) (by decide)).mul ((h.mono (by omega)).coord_height_bound 0 i)) i).heightAtMost_E_succ g, ?_⟩
  generalize ad D.L ℚ e * ad D.L ℚ e = M at *
  rw [← hz', mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, p]
theorem intervalGrading {h : Fin a → Vec2 D.n ℚ} (b : IsIrreducibleClosed R j e) (c : ad D.L ℚ e ^ 3 = 0) (t : Finset (Fin a))
    (H : ∀ l ∈ t, IsIrreducibleClosed R j (h l) ∧ (∀ v, hFirstProduct2 (ad D.L ℚ (h l)) v) ∧ ad D.L ℚ (h l) *ᵥ e = (2 : ℚ) • e ∧ ∀ k ∈ t, ad D.L ℚ (h k) *ᵥ h l = 0) :
    ∃ z, IsIrreducibleClosed R (j + 3 + #t) z ∧ (ad D.L ℚ e * ad D.L ℚ e) *ᵥ z = (-2 : ℚ) • e ∧ ∀ l ∈ t, ad D.L ℚ (h l) *ᵥ z = (-2 : ℚ) • z := by
  induction t using Finset.cons_induction with
  | empty => exact (exists_bounded_double_ad_preimage g s b c).imp fun z a => ⟨a.1, a.2, by simp⟩
  | cons k t m ih =>
    obtain ⟨z, hOneLeZ2, dvd_of_hat_eq_zero, hZSpec22⟩ := ih fun l p => let ⟨a, b, c, d⟩ := H l (mem_cons_of_mem p); ⟨a, b, c, fun k q => d k (mem_cons_of_mem q)⟩
    obtain ⟨adjointPairs, hkAddTwo, hLower, weightedMulLe⟩ := H k (mem_cons_self _ _)
    refine ⟨blockProjectionMatrix (ad D.L ℚ (h k)) (-2) z, card_cons m ▸ weight_component_height_bound g s (adjointPairs.mono (by omega)) hOneLeZ2 (by decide), map_neg_two_component_eq (μ := 4) (fun v => ?_) dvd_of_hat_eq_zero ?_,
      (forall_mem_cons _ _).2 ⟨weight_component_eigenvector (hkAddTwo z) (by decide), fun l p => weight_component_preserves_eigenvalue (genericFiberMap (weightedMulLe l (mem_cons_of_mem p))) (hZSpec22 l p)⟩⟩
    · simp only [← mulVec_mulVec, netParams hLower, mulVec_add, mulVec_smul]; module
    · rw [mulVec_smul, hLower]; module
theorem exists_compatible_bounded_triples {e : Fin a → Vec2 D.n ℚ} (b : ∀ k, IsIrreducibleClosed R 1 (e k)) (c : ∀ k, ad D.L ℚ (e k) ^ 3 = 0)
    (key : ∀ k h f, hBetaLe5 (e k) h f → ∀ j ≤ k, ad D.L ℚ h *ᵥ e j = (2 : ℚ) • e j) (t : Finset (Fin a)) :
    ∃ p : Fin a → Vec2 D.n ℚ × Vec2 D.n ℚ, ∀ k ∈ t, IsIrreducibleClosed R (#t * (a + 5) + 1) (p k).1 ∧ IsIrreducibleClosed R (#t * (a + 5) + 1) (p k).2 ∧
      hBetaLe5 (e k) (p k).1 (p k).2 ∧ ∀ l ∈ t, (k ≤ l → ad D.L ℚ (p l).1 *ᵥ (p k).2 = (-2 : ℚ) • (p k).2) ∧ ad D.L ℚ (p l).1 *ᵥ (p k).1 = 0 := by
  induction t using Finset.induction_on_min with
  | empty => exact ⟨0, by simp⟩
  | insert k t m ih =>
    obtain ⟨p, H⟩ := ih
    have w := fun l o => key l _ _ (H l o).2.2.1 k (m l o).le
    obtain ⟨z, hOneLeZ2, dvd_of_hat_eq_zero, hZSpec22⟩ := intervalGrading g s ((b k).mono le_add_self) (c k) t fun l o =>
      ⟨(H l o).1, ad_quintic_of_triple (H l o).2.2.1, w l o, fun i r => ((H l o).2.2.2 i r).2⟩
    have T := triple_of_double_ad_eq_neg_two (c k) dvd_of_hat_eq_zero
    have h0 : ∀ l ∈ t, ad D.L ℚ (p l).1 *ᵥ ad D.L ℚ (e k) *ᵥ z = 0 := fun l o => by rw [ad_weight_add (w l o) (hZSpec22 l o)]; module
    have h1 := ad_mul_vec_height_bound g s ((b k).mono (by omega)) hOneLeZ2
    have h2 := weight_component_height_bound g s h1 (hOneLeZ2.mono (by omega)) (l := -2) (by decide)
    have hCardLe : #t ≤ a := (card_le_univ t).trans_eq (Fintype.card_fin a)
    have u : ∀ x, ∀ l ∈ t, Function.update p k x l = p l := fun x l o => Function.update_of_ne (m l o).ne' _ _
    rw [card_insert_of_notMem fun o => (m k o).false, add_one_mul]
    generalize ad D.L ℚ (e k) *ᵥ z = y at *
    use Function.update p k (y, blockProjectionMatrix (ad D.L ℚ y) (-2) z)
    refine (forall_mem_insert _ _ _).2 ⟨?_, fun l o => ?_⟩
    · rw [Function.update_self]
      refine ⟨h1.mono (by omega), h2.mono (by omega), T, (forall_mem_insert _ _ _).2 ⟨?_, fun l o => ?_⟩⟩
      · rw [Function.update_self]; exact ⟨fun _ => T.2.2.2.trans (neg_smul _ _).symm, ad_mulVec_self _⟩
      · rw [u _ l o]; exact ⟨fun _ => weight_component_preserves_eigenvalue (genericFiberMap (h0 l o)) (hZSpec22 l o), h0 l o⟩
    obtain ⟨l1, routingLower, hLOneBound, hLOneEq⟩ := H l o
    rw [u _ l o]
    refine ⟨l1.mono (by omega), routingLower.mono (by omega), hLOneBound, (forall_mem_insert _ _ _).2 ⟨?_, fun i r => ?_⟩⟩
    · rw [Function.update_self]; exact ⟨fun x => absurd (m l o) x.not_gt, by rw [ad_mul_vec_antisymm, h0 l o, neg_zero]⟩
    · rw [u _ i r]; exact hLOneEq i r
theorem norm_charpoly_root_le {h : Fin a → Vec2 D.n ℚ} (b : ∀ k, IsIrreducibleClosed R j (h k)) (p : ∀ k v, hFirstProduct2 (ad D.L ℚ (h k)) v) (c : ∀ k l, ad D.L ℚ (h k) *ᵥ h l = 0)
    (t : Finset (Fin a)) : ⊤ ≤ Submodule.span ℚ {v | IsIrreducibleClosed R (j + 1 + #t) v ∧ ∀ k ∈ t, ∃ l : ℤ, ad D.L ℚ (h k) *ᵥ v = (l : ℚ) • v} := by
  induction t using Finset.cons_induction with
  | empty =>
    refine (Pi.basisFun ℚ _).span_eq.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨fun x => ?_, by simp⟩))
    rw [Pi.basisFun_apply, Pi.single_apply]
    exact (tracedHeight.ite6 _ (tracedHeight.one2 (j := 0))).heightAtMost_E_succ g
  | cons k t m ih =>
    exact ih.trans (Submodule.span_le.2 fun v ⟨v1, v2⟩ => mem_of_weight_components_mem (ad D.L ℚ (h k)) fun l d => Submodule.subset_span
      ⟨card_cons m ▸ weight_component_height_bound g s ((b k).mono (by omega)) v1 d, (forall_mem_cons _ _).2 ⟨⟨l, weight_component_eigenvector (p k v) d⟩,
        fun i r => (v2 i r).imp fun _ => weight_component_preserves_eigenvalue (genericFiberMap (c i k))⟩⟩)
theorem exists_commuting_triples_and_weight_basis (la : a ≤ R) {e : Fin a → Vec2 D.n ℚ} (b : ∀ k, IsIrreducibleClosed R 1 (e k)) (c : ∀ k, ad D.L ℚ (e k) ^ 3 = 0)
    (key : ∀ k h f, hBetaLe5 (e k) h f → ∀ j ≤ k, ad D.L ℚ h *ᵥ e j = (2 : ℚ) • e j) :
    ∃ (h f : Fin a → Vec2 D.n ℚ) (P : SquareMatrix D.n ℤ) (l : Fin a → Fin D.n → ℤ), (∀ k i, flagWeightsSatisfy (A 1 R) (h k i)) ∧ (∀ k i, flagWeightsSatisfy (A 1 R) (f k i)) ∧
      P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ A 1 R) ∧ ∀ k, hBetaLe5 (e k) (h k) (f k) ∧ (∀ j, ad D.L ℚ (h k) *ᵥ h j = 0) ∧
        ∀ i, ad D.L ℚ (h k) *ᵥ matrixCentralizer (Pᵀ i) = (l k i : ℚ) • matrixCentralizer (Pᵀ i) ∧ ∀ j, 0 < l k i → 0 ≤ l j i := by
  obtain ⟨p, H⟩ := exists_compatible_bounded_triples g s b c key univ
  simp only [mem_univ, forall_true_left, card_fin] at H
  choose H1 H2 MinpolyLiftBound HeightBoundStatement4 UniformPolynomialEstimates using H
  have e1 := norm_charpoly_root_le g s H1 (fun k => ad_quintic_of_triple (MinpolyLiftBound k)) (fun k l => UniformPolynomialEstimates l k) univ
  simp only [mem_univ, forall_true_left, card_fin] at e1
  have y : E (a * (a + 5) + 1 + 1 + a + 1) R ≤ A 1 R := tower_le_ack_of_index_le_nine_mul_sq g (by unfold ScaleAtLeast65536 at g; nlinarith)
  obtain ⟨P, d, o⟩ := right_independent_of_basis_change (T := {w | (∀ i, |w i| ≤ A 1 R) ∧ ∀ k, ∃ l : ℤ, ad D.L ℚ (p k).1 *ᵥ matrixCentralizer w = (l : ℚ) • matrixCentralizer w})
    (e1.trans (Submodule.span_le.2 fun v ⟨v1, v2⟩ => by
      obtain ⟨d, w, d0, d1, d2⟩ := exists_bounded_integral_multiple g v1
      exact (Submodule.smul_mem_iff _ d0).1 (Submodule.subset_span ⟨w, ⟨fun i => (d2 i).trans (Int.ofNat_le.2 y), fun k =>
        (v2 k).imp fun l z => by rw [d1, mulVec_smul, z, smul_comm]⟩, d1⟩)))
  choose weight_one l hLSpec7 using o
  refine ⟨_, _, P, fun k i => l i k, fun k i => haLe4 (heightAtMost_mono ((H1 k).mono (by omega) i) y), fun k i =>
    haLe4 (heightAtMost_mono ((H2 k).mono (by omega) i) y), d, fun i j => weight_one j i, fun k => ⟨MinpolyLiftBound k, fun j => UniformPolynomialEstimates j k, fun i => ⟨hLSpec7 i k, fun j (z : 0 < l i k) => ?_⟩⟩⟩
  by_contra! z'
  have := hermitianDomain2 (MinpolyLiftBound (min j k)).2.1 (ad_quintic_of_triple (MinpolyLiftBound k)) (ad_quintic_of_triple (MinpolyLiftBound j)) (key k _ _ (MinpolyLiftBound k) _ (min_le_right _ _)) (HeightBoundStatement4 _ j (min_le_left _ _))
    (hLSpec7 i k) (hLSpec7 i j) z z'
  rw [hLSpec7, smul_eq_zero, Int.cast_eq_zero] at this
  rcases this with t | t
  · rcases min_choice j k with r | r <;> rw [r] at t <;> omega
  · exact d (det_eq_zero_of_column_eq_zero i fun x => Int.cast_eq_zero.1 (congrFun t x))

end PureShimuraBounds2.HeightSizeComparisons.RationalSlTwoWeights
