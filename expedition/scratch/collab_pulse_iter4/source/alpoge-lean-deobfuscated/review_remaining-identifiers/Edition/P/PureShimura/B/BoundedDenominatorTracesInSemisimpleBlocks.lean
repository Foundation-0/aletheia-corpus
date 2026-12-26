/- Reading edition
Shows traces have bounded denominators when eigenvalues do, and proves dual basis, Galois,
Hermitian and centralizer lemmas for complexified Lie blocks, including vanishing of
abelian ideals.
-/

import P.PureShimura.S.SemisimpleElementEigenvalueBounds
import P.PureShimura.C.CartanInvolutionAndHermitianForms
import P.PureShimura.S.SymplecticEmbeddingOfRationalMatrices

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Complex PureShimura2.L PureShimura2.BinaryPolynomial2 Polynomial
open Lie (monoElt)
open scoped ComplexOrder
def IsScaledBoundedNat (c c' : ℕ) (t : ℂ) : Prop := ∃ a : ℕ, a ≤ c' ∧ c * t = a
theorem boundedDenom_factorial_scale {c c' d e : ℕ} {t : ℂ} (h : IsScaledBoundedNat c c' (t * d)) (d0 : 0 < d) (d1 : d ≤ e) : IsScaledBoundedNat (c * e.factorial) (c' * e.factorial) t := by
  obtain ⟨a, a1, a2⟩ := h
  obtain ⟨j, k⟩ := Nat.dvd_factorial d0 d1
  exact ⟨a * j, Nat.mul_le_mul a1 (k ▸ Nat.le_mul_of_pos_left j d0), by rw [k]; push_cast; linear_combination j * a2⟩
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {c c' : ℕ}
theorem trace_boundedDenom_of_eigenvalues {s : Matrix ι ι ℂ} (h : ∀ (t : ℂ) v, v ≠ 0 → s *ᵥ v = t • v → IsScaledBoundedNat c c' t) (c0 : 0 < c) :
    IsScaledBoundedNat c (Fintype.card ι * c') s.trace := by
  have k : ∀ (t : ℂ) v, v ≠ 0 → ((c : ℂ) • s) *ᵥ v = t • v → ∃ a : ℕ, a ≤ c' ∧ (a : ℂ) = t := fun t v v0 e => by
    have hCNeZero : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    obtain ⟨l, rfl⟩ : ∃ l, t = c * l := ⟨_, (mul_inv_cancel_left₀ hCNeZero t).symm⟩
    rw [smul_mulVec, mul_smul] at e
    exact (h l v v0 (smul_right_injective _ hCNeZero e)).imp fun a b => ⟨b.1, b.2.symm⟩
  obtain ⟨a, e⟩ := trace_mem_of_eigenvalues_mem (Nat.castRingHom ℂ).rangeS.toAddSubmonoid fun t v a b => (k t v a b).imp fun _ c => c.2
  have := norm_trace_le_card_mul_bound (r := c') fun t v a b => by obtain ⟨a', b', rfl⟩ := k t v a b; simpa using b'
  replace e : (a : ℂ) = _ := e
  rw [← e, Complex.norm_natCast] at this
  exact ⟨a, by exact_mod_cast this, by rw [e, trace_smul, smul_eq_mul]⟩
theorem exists_inverse_on_image {x : Matrix ι ι ℚ} (h : ∀ (t : ℂ) v, v ≠ 0 → castRatMatrix ℂ x *ᵥ v = t • v → IsScaledBoundedNat c c' t) (c0 : 0 < c)
    (n : ∀ w : Matrix ι ι ℚ, x * (x * w) = 0 → x * w = 0) (Γ : Subring ℚ) (m : x ∈ Γ.matrix)
    (u : ∀ a : ℕ, a ≤ c' → (a : ℚ)⁻¹ ∈ Γ) : ∃ y ∈ Γ.matrix, y ∈ Algebra.adjoin ℚ {x} ∧ x * (1 - y * x) = 0 := by
  let S : Submonoid ℚ[X] :=
    { carrier := {p | ∃ y ∈ Γ.matrix, y ∈ Algebra.adjoin ℚ {x} ∧ aeval x p = 1 - y * x}
      one_mem' := ⟨0, zero_mem _, zero_mem _, by simp⟩
      mul_mem' := fun ⟨y, a, b, e⟩ ⟨y', a', b', e'⟩ => ⟨y + y' - y * x * y', sub_mem (add_mem a a') (mul_mem (mul_mem a m) a'),
        sub_mem (add_mem b b') (mul_mem (mul_mem b (Algebra.self_mem_adjoin_singleton _ _)) b'), by
          rw [map_mul, e, e']; noncomm_ring⟩ }
  obtain ⟨p, p1, p2⟩ : ∃ p ∈ S, ∀ t, IsScaledBoundedNat c c' t → aeval t (X * p) = 0 := by
    refine ⟨∏ a ∈ Finset.range (c' + 1), (1 - C ((c : ℚ) * (a : ℚ)⁻¹) * X), S.prod_mem fun a k =>
      ⟨algebraMap ℚ _ ((c : ℚ) * (a : ℚ)⁻¹), fun i j => ?_, algebraMap_mem _ _, by rw [map_sub, map_mul, aeval_C, aeval_X, map_one]⟩,
      fun t ⟨a, a1, a2⟩ => ?_⟩
    · rw [algebraMap_matrix_apply]; split_ifs
      exacts [Γ.mul_mem (natCast_mem Γ c) (u a (Nat.le_of_lt_succ (Finset.mem_range.1 k))), zero_mem _]
    rw [map_mul, aeval_X, map_prod]
    by_cases z : t = 0
    · rw [z, zero_mul]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_of_le a1)) ?_)
    have : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    simp only [map_sub, map_mul, aeval_C, aeval_X, map_one, map_inv₀, map_natCast, ← a2]; field_simp; ring
  obtain ⟨y, a, b, e⟩ := S.pow_mem p1 (Fintype.card ι)
  refine ⟨y, a, b, ?_⟩
  have := aeval_pow_card_eq_zero (X := castRatMatrix ℂ x) (p := (X * p).map (algebraMap ℚ ℂ)) fun t v v0 k => by rw [eval_map_algebraMap, p2 t (h t v v0 k)]
  rw [← Polynomial.map_pow, aeval_map_algebraMap] at this
  replace this := (map_eq_zero_iff _ (Matrix.map_injective (algebraMap ℚ ℂ).injective)).1
    ((aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix x _).symm.trans this)
  rw [mul_pow, map_mul, e, aeval_X_pow] at this
  generalize 1 - y * x = w, Fintype.card ι = k at this
  induction k generalizing w with
  | zero => rw [pow_zero, one_mul] at this; rw [this, mul_zero]
  | succ k ih => exact n w (ih _ (by rw [← mul_assoc, ← pow_succ, this]))
end
variable {D : Datum2} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n}
structure IsKillingDualPair (U : RationalSubspace D.n) {κ : Type} [Fintype κ] (x x' : κ → Vec2 D.n ℂ) : Prop where
  m : ∀ j, x j ∈ degreeBlock U ∧ x' j ∈ degreeBlock U
  e : ∀ a ∈ degreeBlock U, ∑ j, (a ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ x' j) • x j = a ∧ ∑ j, (a ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ x j) • x' j = a
theorem IsKillingDualPair.swapLabel {κ κ' N : Type} [Fintype κ] [Fintype κ'] [AddCommGroup N] [Module ℂ N] {x x' : κ → Vec2 D.n ℂ} {u u' : κ' → Vec2 D.n ℂ}
    (f : IsKillingDualPair U x x') (g : IsKillingDualPair U u u') (φ : Vec2 D.n ℂ →ₗ[ℂ] Vec2 D.n ℂ →ₗ[ℂ] N) {A B : Vec2 D.n ℂ → Vec2 D.n ℂ}
    (h : ∀ a ∈ degreeBlock U, A a ∈ degreeBlock U ∧ B a ∈ degreeBlock U) (k : ∀ a b, A a ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ b = B b ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ a) :
    ∑ j, φ (A (x j)) (x' j) = ∑ j, φ (u j) (B (u' j)) := by
  have h1 : ∀ j, φ (A (x j)) (x' j) = ∑ l, (A (x j) ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ u' l) • φ (u l) (x' j) := fun j => by
    conv_lhs => rw [← (g.e _ (h _ (f.m j).1).1).1]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have h2 : ∀ l, φ (u l) (B (u' l)) = ∑ j, (A (x j) ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ u' l) • φ (u l) (x' j) := fun l => by
    conv_lhs => rw [← (f.e _ (h _ (g.m l).2).2).2]
    simp only [map_sum, map_smul, k]
  simp only [h1, h2]; exact Finset.sum_comm
theorem le_of_galois_stable_lie_subspace (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.IsMinimalLie U y) {W : Submodule ℂ (Vec2 D.n ℂ)}
    (w : Lie.Sub D.L W) (s : ∀ τ : ℂ ≃+* ℂ, ∀ x ∈ W, τ ∘ x ∈ W) (p : ∀ x ∈ project2 U ⊓ D.pp y, permutationTags x ∈ W) : degreeBlock U ≤ W := by
  obtain ⟨U', u⟩ : ∃ U' : RationalSubspace D.n, ∀ x, x ∈ U' ↔ permutationTags (countable_algebraicClosure_rat x) ∈ W :=
    ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [complexify_ratCast2]; rfl⟩
  have d : W ≤ degreeBlock U' := dual_apply_sum_mul_eval fx s fun q a => by rw [← complexify_ratCast2] at a ⊢; exact complexify_mem_iff_mem_real.2 (cast_mem_realSpan ((u q).2 a))
  refine span_le_of_real_mem fun x a => (u x).1 (t.2 U' (fun x a z b => (u _).2 ?_) (fun x a => complexify_mem_iff_mem_real.1 (d (p x a))) a)
  rw [← ad_cast_mulVec_cast, complexify_ad]; exact w _ ((u x).1 a) _ ((u z).1 b)
def complexifyLinear (n : ℕ) : Vec2 n ℝ →ₗ[ℝ] Vec2 n ℂ := ofRealAm.toLinearMap.compLeft _
theorem mem_of_bracket_mem (d : D.shiftDerivation U = U) {M : Type} [AddCommGroup M] [Module ℂ M] (f : Vec2 D.n ℂ →ₗ[ℂ] M) {W : Submodule ℂ M}
    (h : ∀ x ∈ degreeBlock U, ∀ z ∈ degreeBlock U, f (monoElt D.L ℂ x z) ∈ W) : ∀ x ∈ degreeBlock U, f x ∈ W := fun _ a =>
  span_le_of_real_mem (W := W.comap f) (fun x b => mem_of_brackets_mem d (complexifyLinear _) (W := W.comap f)
    (fun x b z c => (congrArg (f · ∈ W) (complexify_ad x z)).mpr (h _ (complexify_mem_iff_mem_real.2 b) _ (complexify_mem_iff_mem_real.2 c))) _ (cast_mem_realSpan b)) a
theorem hermitian_relation_extends (t : D.TorsionMatrixCompatibility U y) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (R : Vec2 D.n ℂ →ₗ[ℂ] Matrix ι κ ℂ)
    (R' : Vec2 D.n ℂ →ₗ[ℂ] Matrix κ ι ℂ) {H : Matrix ι ι ℂ}
    (h : ∀ x ∈ project2 U, (R (permutationTags x))ᴴ * H = R' (permutationTags (twistMatrix D.L y *ᵥ x))) : ∀ x ∈ degreeBlock U, ∃ z ∈ degreeBlock U, (R x)ᴴ * H = R' z := fun x b => by
  induction b using Submodule.span_induction with
  | mem _ b => obtain ⟨x, b, rfl⟩ := b; exact ⟨_, complexify_mem_iff_mem_real.2 (involution_mem_of_adapted t _ (cast_mem_realSpan b)), h _ (cast_mem_realSpan b)⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ p q =>
    obtain ⟨Y, p, p'⟩ := p
    obtain ⟨Z, q, q'⟩ := q
    exact ⟨Y + Z, add_mem p q, by rw [map_add, conjTranspose_add, Matrix.add_mul, p', q', map_add]⟩
  | smul c _ _ p =>
    obtain ⟨Y, p, p'⟩ := p
    exact ⟨star c • Y, Submodule.smul_mem _ _ p, by rw [map_smul, conjTranspose_smul, Matrix.smul_mul, p', map_smul]⟩
theorem transpose_ad_mul_twistedKilling (h : y ∈ D.X) (x : Vec2 D.n ℝ) : (ad D.L ℝ x)ᵀ * D.twistedKillingForm y = -(D.twistedKillingForm y * ad D.L ℝ (twistMatrix D.L y *ᵥ x)) := by
  have hSkewAdj := (mem_periodPoints2 h).1
  change _ * -(_ * twistMatrix D.L y) = -(-(_ * twistMatrix D.L y) * _)
  rw [mul_neg, ← mul_assoc, ad_transpose_killing, neg_mul, neg_mul, mul_assoc, mul_assoc, isAut_involution hSkewAdj, mulVec_mulVec, involution_mul_self hSkewAdj, one_mulVec]
section
variable (t : D.TorsionMatrixCompatibility U y) (d : D.shiftDerivation U = U) {κ : Type} [Fintype κ] {x x' : κ → Vec2 D.n ℂ} (f : IsKillingDualPair U x x')
include f
theorem IsKillingDualPair.auxNode {a b : Vec2 D.n ℂ} (m : a ∈ degreeBlock U) (m' : b ∈ degreeBlock U) (h : ∀ z ∈ degreeBlock U, a ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ z = b ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ z) :
    a = b := by
  rw [← (f.e a m).1, ← (f.e b m').1]; simp only [(f.e b m').1, h _ (f.m _).2]
include t d
theorem eq_zero_of_abelian_ideal {I : Set (Vec2 D.n ℂ)} (one_le_I_two : I ⊆ degreeBlock U) (alpha_add_three_le_two_pow_I_two : ∀ z ∈ degreeBlock U, ∀ a ∈ I, ad D.L ℂ z *ᵥ a ∈ I)
    (one_le_second_constant : ∀ a ∈ I, ∀ b ∈ I, ad D.L ℂ a *ᵥ b = 0) {a : Vec2 D.n ℂ} (m : a ∈ I) : a = 0 := by
  have p := posDef_complexify (mem_periodPoints2 t.1).2
  obtain ⟨b, hBSpec, hBAux⟩ := hermitian_relation_extends t (adLinear D.L ℂ) (-LinearMap.mulLeft ℂ (complexifyMatrixHom (D.twistedKillingForm y)) ∘ₗ adLinear D.L ℂ) (H := complexifyMatrixHom (D.twistedKillingForm y)) (fun x _ => by
    change (ad D.L ℂ _)ᴴ * _ = -(_ * ad D.L ℂ _)
    rw [ad_complexify, ad_complexify]
    exact (congrArg (· * _) (conjTranspose_complexify (ad D.L ℝ x))).trans (by rw [← map_mul, transpose_ad_mul_twistedKilling t.1, map_neg, map_mul]; rfl)) a (one_le_I_two m)
  change (ad D.L ℂ a)ᴴ * _ = -(_ * ad D.L ℂ b) at hBAux
  change (complexifyMatrixHom (D.twistedKillingForm y)).PosDef at p
  generalize complexifyMatrixHom (D.twistedKillingForm y) = H at p hBAux
  have k : ∀ {A B : SquareMatrix D.n ℂ} {u}, Aᴴ * H = -(H * B) → B *ᵥ A *ᵥ u = 0 → A *ᵥ u = 0 := fun e z => by_contra fun n =>
    (p.dotProduct_mulVec_pos n).ne' (by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, e, neg_mulVec, ← mulVec_mulVec, z]; simp)
  have hAdjointRel : (ad D.L ℂ b)ᴴ * H = -(H * ad D.L ℂ a) := by
    simpa [p.1.eq, neg_eq_iff_eq_neg] using (congrArg conjTranspose hBAux).symm
  refine f.auxNode (one_le_I_two m) (zero_mem _) fun z c => ?_
  rw [zero_dotProduct]
  refine mem_of_bracket_mem d ((dotProductBilin ℂ ℂ a) ∘ₗ (killingMatrix2 D.L ℂ).mulVecLin) (W := ⊥) (fun z c w _ => ?_) z c
  have : ad D.L ℂ a *ᵥ z = 0 := k hBAux (k hAdjointRel (by
    rw [ad_mul_vec_antisymm a z, mulVec_neg, mulVec_neg, one_le_second_constant a m _ (alpha_add_three_le_two_pow_I_two b hBSpec _ (alpha_add_three_le_two_pow_I_two z c a m)), neg_zero]))
  change a ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ ad D.L ℂ z *ᵥ w = 0
  rw [← neg_eq_zero, ← killing_ad_mulVec_left, ad_mul_vec_antisymm, this]; simp
end
variable (U) in
def commutantSubalgebra2 : Subalgebra ℂ (SquareMatrix D.n ℂ) where
  carrier := {s | ∀ x ∈ degreeBlock U, s *ᵥ x ∈ degreeBlock U ∧ ∀ z ∈ degreeBlock U, s *ᵥ ad D.L ℂ z *ᵥ x = ad D.L ℂ z *ᵥ s *ᵥ x}
  mul_mem' a b x m := by
    simp only [← mulVec_mulVec]; exact ⟨(a _ (b x m).1).1, fun z c => by rw [(b x m).2 z c, (a _ (b x m).1).2 z c]⟩
  add_mem' a b x m := by
    simp only [add_mulVec, mulVec_add]; exact ⟨add_mem (a x m).1 (b x m).1, fun z c => by rw [(b x m).2 z c, (a x m).2 z c]⟩
  algebraMap_mem' c x m := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, mulVec_smul]
    exact ⟨Submodule.smul_mem _ _ m, fun _ _ => trivial⟩
theorem ad_centralizer_mulVec {s : SquareMatrix D.n ℂ} (h : s ∈ commutantSubalgebra2 U) {x z : Vec2 D.n ℂ} (a : x ∈ degreeBlock U) (b : z ∈ degreeBlock U) :
    ad D.L ℂ (s *ᵥ x) *ᵥ z = s *ᵥ ad D.L ℂ x *ᵥ z := by rw [ad_mul_vec_antisymm, ← (h x a).2 z b, ad_mul_vec_antisymm x, mulVec_neg]
def quinticFactorialBound (n : ℕ) := n ^ 5 * n.factorial ^ 2

variable (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.IsMinimalLie U y) (d : D.shiftDerivation U = U) {a : Vec2 D.n ℝ}
  (a1 : a ∈ project2 U) (a2 : ∀ x ∈ project2 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
  {x x' : κ → Vec2 D.n ℂ} (f : IsKillingDualPair U x x') {R : Vec2 D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ}
  (r : ∀ x ∈ degreeBlock U, ∀ z ∈ degreeBlock U, R (monoElt D.L ℂ x z) = R x * R z - R z * R x)
include d t r in
theorem exists_trace_sq_bounded_nat {ν : Vec2 D.n ℂ} (m : ν ∈ degreeBlock U) (h : ∀ x ∈ degreeBlock U, monoElt D.L ℂ ν (monoElt D.L ℂ ν (monoElt D.L ℂ ν x)) = monoElt D.L ℂ ν x) :
    ∃ k : ℕ, k ≤ quinticFactorialBound (Fintype.card ι) ∧ (Fintype.card ι).factorial ^ 2 * (R ν * R ν).trace = k ∧
      (k = 0 → ∀ (l : ℂ) v, v ≠ 0 → R ν *ᵥ v = l • v → l = 0) := by
  have s := complexBlock_isLieSub t.1.2.1 ν m
  refine trace_sq_scaled_nat_bound (𝒴 := R '' degreeBlock U) (mem_of_bracket_mem d R (fun x b z c => Submodule.subset_span ?_) ν m) ?_
  · exact ⟨_, ⟨x, b, rfl⟩, _, ⟨z, c, rfl⟩, (r x b z c).symm⟩
  · rintro _ ⟨x, b, rfl⟩ _ _ rfl rfl
    rw [← r ν m x b, ← r ν m _ (s x b), ← r ν m _ (s _ (s x b)), h x b]
include fx t a1 a2 in
theorem nu2 {e : SquareMatrix D.n ℂ} (e1 : e ∈ commutantSubalgebra2 U) (e2 : e * e = e) {v : Vec2 D.n ℂ} (v1 : v ∈ degreeBlock U) (v0 : e *ᵥ v ≠ 0) :
    ∃ ν ∈ degreeBlock U, e *ᵥ ν = ν ∧ (∀ x ∈ degreeBlock U, monoElt D.L ℂ ν (monoElt D.L ℂ ν (monoElt D.L ℂ ν x)) = monoElt D.L ℂ ν x) ∧
      ∃ x ∈ degreeBlock U, monoElt D.L ℂ ν x ≠ 0 := by
  have s := complexBlock_isLieSub t.1.2.1
  have hISmulMem := Submodule.smul_mem _ I (complexify_mem_iff_mem_real.2 a1)
  have a3 : ∀ z ∈ degreeBlock U, monoElt D.L ℂ (I • permutationTags a) z = I • D.complexAdjoint y *ᵥ z := fun z b => by
    rw [monoElt, ad_smul, smul_mulVec]
    exact congrArg _ (span_le_of_real_mem (W := LinearMap.eqLocus (ad D.L ℂ (permutationTags a)).mulVecLin (D.complexAdjoint y).mulVecLin)
      (fun x b => (complexify_ad _ _).symm.trans ((congrArg permutationTags (a2 _ (cast_mem_realSpan b))).trans (complexify_ad _ _))) b)
  have hCubeEq : ∀ x ∈ degreeBlock U, monoElt D.L ℂ (I • permutationTags a) (monoElt D.L ℂ (I • permutationTags a) (monoElt D.L ℂ (I • permutationTags a) x)) = monoElt D.L ℂ (I • permutationTags a) x := fun x b => by
    rw [a3 _ (s _ hISmulMem _ (s _ hISmulMem x b)), a3 _ (s _ hISmulMem x b), a3 x b, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_mulVec,
      mulVec_mulVec, ← pow_three', Datum2.complexAdjoint, ad_complex_cube (mem_periodPoints2 t.1.1), neg_mulVec]
    match_scalars; linear_combination -I * I_mul_I
  generalize I • permutationTags a = μ at hISmulMem a3 hCubeEq
  by_contra! z
  replace z : ∀ τ : ℂ ≃+* ℂ, ∀ x ∈ degreeBlock U, e *ᵥ (τ ∘ monoElt D.L ℂ μ x) = 0 := fun τ x b => by
    have m := galois_mem_complexBlock τ hISmulMem
    rw [galois_bracket, monoElt, ← ad_centralizer_mulVec e1 m (galois_mem_complexBlock τ b)]
    refine z _ (e1 _ m).1 (by rw [mulVec_mulVec, e2]) (fun x b => ?_) _ (galois_mem_complexBlock τ b)
    have := congrArg (τ ∘ ·) (hCubeEq _ (galois_mem_complexBlock τ.symm b))
    simp only [galois_bracket, show τ ∘ τ.symm ∘ x = x from funext fun _ => τ.apply_symm_apply _] at this
    have k : ∀ x ∈ degreeBlock U, monoElt D.L ℂ (e *ᵥ (τ ∘ μ)) (e *ᵥ x) = e *ᵥ monoElt D.L ℂ (τ ∘ μ) x := fun x b => by
      rw [monoElt, monoElt, ad_centralizer_mulVec e1 m (e1 x b).1, ← (e1 x b).2 _ m, mulVec_mulVec, e2]
    rw [show monoElt D.L ℂ _ x = e *ᵥ monoElt D.L ℂ (τ ∘ μ) x from ad_centralizer_mulVec e1 m b, k _ (s _ m x b), k _ (s _ m _ (s _ m x b)), this]
  let K : Submodule ℂ (Vec2 D.n ℂ) :=
    { carrier := {x | x ∈ degreeBlock U ∧ ∀ τ : ℂ ≃+* ℂ, e *ᵥ (τ ∘ x) = 0}
      zero_mem' := ⟨zero_mem _, fun τ => by rw [show τ ∘ (0 : Vec2 D.n ℂ) = 0 from funext fun _ => map_zero τ, mulVec_zero]⟩
      add_mem' := fun {x z} a b => ⟨add_mem a.1 b.1, fun τ => by
        rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _, mulVec_add, a.2, b.2, add_zero]⟩
      smul_mem' := fun c x a => ⟨Submodule.smul_mem _ _ a.1, fun τ => by
        rw [show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _, mulVec_smul, a.2, smul_zero]⟩ }
  refine v0 ((le_of_galois_stable_lie_subspace fx t (W := K) (fun x b w c => ⟨s x b.1 w c.1, fun τ => ?_⟩)
    (fun τ x b => ⟨galois_mem_complexBlock τ b.1, fun τ' => b.2 (τ.trans τ')⟩) (fun x b => ⟨complexify_mem_iff_mem_real.2 b.1, fun τ => ?_⟩) v1).2 (.refl ℂ))
  · rw [galois_bracket, monoElt, (e1 _ (galois_mem_complexBlock τ c.1)).2 _ (galois_mem_complexBlock τ b.1), c.2, mulVec_zero]
  · have o := Submodule.smul_mem _ I (complexify_mem_iff_mem_real.2 (ad_mulVec_mem_of_generators t.1.2.2 x b.1))
    rw [← z τ _ o, a3 _ o, mulVec_smul, Datum2.complexAdjoint, ad_complexify, ← complexify_mulVec2, ad_sq_on_pp_eq_neg t.1.1 b.2, smul_smul, I_mul_I,
      show permutationTags (-x) = -permutationTags x from funext fun _ => ofReal_neg _, neg_smul_neg, one_smul]
include fx t d a1 a2 f r
theorem algebraic_of_fiber_relation : IsScaledBoundedNat ((Fintype.card ι).factorial ^ 2 * (quinticFactorialBound D.n).factorial)
    (D.n * (quinticFactorialBound (Fintype.card ι) * D.n.factorial ^ 2 * (quinticFactorialBound D.n).factorial)) (∑ j, R (x j) * R (x' j)).trace := by
  have hT1 := complexBlock_isLieSub t.1.2.1
  obtain ⟨s, s1, s2⟩ : ∃ s : SquareMatrix D.n ℂ, (∀ v, s *ᵥ v = ∑ j, (R (x j) * R v).trace • x' j) ∧
      s.trace = (∑ j, R (x j) * R (x' j)).trace := ⟨LinearMap.toMatrix' (∑ j, (traceLinearMap ι ℂ ℂ ∘ₗ
        LinearMap.mulLeft ℂ (R (x j)) ∘ₗ R).smulRight (x' j)), fun v => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; simp, by
      rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix']; simp [LinearMap.trace_smulRight]⟩
  have hSMem : ∀ v, s *ᵥ v ∈ degreeBlock U := fun v => s1 v ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (f.m j).2
  have sk : ∀ v, ∀ z ∈ degreeBlock U, (s *ᵥ v) ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ z = (R z * R v).trace := fun v z c => by
    conv_rhs => rw [← (f.e z c).1]
    simp only [s1, sum_dotProduct, smul_dotProduct, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul,
      smul_eq_mul, killing_symm z, mul_comm (trace _)]
  have sc : s ∈ commutantSubalgebra2 U := fun v b => ⟨hSMem v, fun z c => f.auxNode (hSMem _) (hT1 z c _ (hSMem v)) fun w e => by
    rw [sk _ w e, killing_ad_mulVec_left, sk v (ad D.L ℂ z *ᵥ w) (hT1 z c w e), show R (_ *ᵥ v) = _ from r z c v b, show R (_ *ᵥ w) = _ from r z c w e,
      ← trace_comm_mul, ← trace_neg, ← neg_mul, neg_sub]⟩
  rw [← s2]
  simpa only [Fintype.card_fin] using trace_boundedDenom_of_eigenvalues (s := s) (c := (Fintype.card ι).factorial ^ 2 * (quinticFactorialBound D.n).factorial)
    (c' := quinticFactorialBound (Fintype.card ι) * D.n.factorial ^ 2 * (quinticFactorialBound D.n).factorial) (fun l v v0 h => by
    by_cases relativeMass : l = 0
    · exact ⟨0, Nat.zero_le _, by simp [relativeMass]⟩
    have v1 : v ∈ degreeBlock U := (Submodule.smul_mem_iff _ relativeMass).1 (h ▸ hSMem v)
    have n1 := sub_mem sc ((commutantSubalgebra2 U).smul_mem (one_mem _) l)
    have hEigenIff : ∀ v, (s - l • 1) *ᵥ v = 0 ↔ s *ᵥ v = l • v := fun v => by rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    generalize s - l • 1 = n at n1 hEigenIff
    obtain ⟨e, e1, e2, hDualBound, w, -, hAlgProjection⟩ := exists_fitting_idempotent n
    replace e1 : e ∈ commutantSubalgebra2 U := Algebra.adjoin_le (Set.singleton_subset_iff.2 n1) e1
    obtain ⟨ν, m, hNuSpec, hMSpec, u, u1, hURest⟩ := nu2 fx t a1 a2 e1 e2 v1 (by
      rwa [eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 hAlgProjection), sub_mulVec, one_mulVec, ← mulVec_mulVec, (hEigenIff v).2 h, mulVec_zero, sub_zero])
    have hNKill : ∀ k, (∀ v ∈ degreeBlock U, (n ^ (k + 1) * e) *ᵥ v = 0) → n *ᵥ ν = 0 := fun k => by
      induction k with
      | zero => exact fun z => by rw [← hNuSpec, mulVec_mulVec, ← z ν m, zero_add, pow_one]
      | succ k ih =>
        have o := mul_mem (pow_mem n1 (k + 1)) e1
        refine fun z => ih fun v b => eq_zero_of_abelian_ideal t.1 d f (I := (n ^ (k + 1) * e).mulVec '' degreeBlock U) ?_ ?_ ?_ ⟨v, b, rfl⟩
        · rintro _ ⟨v, b, rfl⟩; exact (o v b).1
        · rintro w c _ ⟨v, b, rfl⟩; exact ⟨_, hT1 w c v b, (o v b).2 w c⟩
        · rintro _ ⟨v, b, rfl⟩ _ ⟨w, c, rfl⟩
          have o' := (mul_mem (pow_mem n1 k) e1 v b).1
          nth_rw 1 [pow_succ']
          rw [mul_assoc, ← mulVec_mulVec v n, ad_centralizer_mulVec n1 o' (o w c).1, (n1 _ (o w c).1).2 _ o', mulVec_mulVec w n, ← mul_assoc,
            ← pow_succ', z w c, mulVec_zero]
    obtain ⟨i, one_le_I_two, alpha_add_three_le_two_pow_I_two, -⟩ := exists_trace_sq_bounded_nat t d r m hMSpec
    obtain ⟨j, hJBound, hJAux, hJSpec⟩ := exists_trace_sq_bounded_nat t d (R := adLinear D.L ℂ) (fun x _ z _ => ad_bracket_eq_commutator x z) m hMSpec
    rw [Fintype.card_fin] at hJBound hJAux
    refine boundedDenom_factorial_scale ⟨i * D.n.factorial ^ 2, Nat.mul_le_mul_right _ one_le_I_two, ?_⟩ (Nat.pos_of_ne_zero fun hZero => hURest ?_) hJBound
    · rw [← sk ν ν m, (hEigenIff ν).1 (hNKill _ fun v _ => by rw [pow_succ', mul_assoc, hDualBound, mul_zero, zero_mulVec]), smul_dotProduct, killing_eq_trace_ad_mul,
        smul_eq_mul] at alpha_add_three_le_two_pow_I_two
      rw [← ad_eq_ad_linear] at hJAux
      push_cast; linear_combination (D.n.factorial : ℂ) ^ 2 * alpha_add_three_le_two_pow_I_two - (Fintype.card ι).factorial ^ 2 * l * hJAux
    · have q := hMSpec u u1
      generalize monoElt D.L ℂ ν u = Y at q
      have hMonoEq : monoElt D.L ℂ ν Y + Y = 0 := by_contra fun o => one_ne_zero (hJSpec hZero 1 _ o (by
        rw [mulVec_add, one_smul, add_comm]; exact congrArg _ q))
      exact by_contra fun o => neg_ne_zero.2 one_ne_zero (hJSpec hZero (-1) Y o (by
        rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left hMonoEq))) (by positivity)

end PureShimura2.HasPermutationExpansion
