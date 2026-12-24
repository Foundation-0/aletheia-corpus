/- Reading edition
Studies matrix Lie algebra structures with nondegenerate trace form, proves derivations
are inner and nilpotent elements exponentiate to automorphisms, and builds graded
triangular decompositions g = u·m·v′ with boundedness transfer.
-/

import P.PureShimura.H.HeightMinorProductsAndBoundedFamilies
import P.PureShimura.K.KillingFormJacobsonMorozovTriples
set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.TriBits
open Matrix Set PureShimura2.FiniteGrowthAlgebra.evalSup
open IsNilpotent (exp)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A : LinearAdMaps n K} {g g' : SquareMatrix n K} {x y : Vec2 n K} {d : Fin n → ℤ} {S S' S'' : Set ℤ}
variable (A) in
structure IsNondegenerateLieBracket : Prop where
  alt : ∀ x y, A x *ᵥ y = -(A y *ᵥ x)
  monoElt : ∀ x y, A (A x *ᵥ y) = A x * A y - A y * A x
  nd : ∀ y, (∀ x, (A x * A y).trace = 0) → y = 0
variable (A) in
def harm (g : SquareMatrix n K) : Prop := ∀ x, g * A x = A (g *ᵥ x) * g
variable (A) in
def traceForm4 : SquareMatrix n K := of fun a b => (A (Pi.single a 1) * A (Pi.single b 1)).trace
theorem eq_sum_single_smul (y : Vec2 n K) : A y = ∑ i, y i • A (Pi.single i 1) := (congrArg A (pi_eq_sum_univ' y)).trans (by simp only [map_sum, map_smul])
theorem traceForm_mulVec_apply (y : Vec2 n K) (a) : (traceForm4 A *ᵥ y) a = (A (Pi.single a 1) * A y).trace := by
  rw [eq_sum_single_smul y, Finset.mul_sum, trace_sum]
  simp only [mul_smul_comm, trace_smul, smul_eq_mul, mul_comm (y _)]; rfl
theorem dotProduct_traceForm2 (x y : Vec2 n K) : x ⬝ᵥ traceForm4 A *ᵥ y = (A x * A y).trace := by
  rw [eq_sum_single_smul x, Finset.sum_mul, trace_sum]
  simp only [smul_mul_assoc, trace_smul, smul_eq_mul, ← traceForm_mulVec_apply]; rfl
theorem harm.monoElt (h : harm A g) (x y) : g *ᵥ A x *ᵥ y = A (g *ᵥ x) *ᵥ g *ᵥ y := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem harm.mul (h : harm A g) (h' : harm A g') : harm A (g * g') := fun x => by rw [mul_assoc, h', ← mul_assoc, h, mulVec_mulVec, mul_assoc]
theorem harm.inv2 (h : harm A g) (e : g * g' = 1) : harm A g' := fun x => by
  have := h (g' *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at this
  rw [← mul_one (g' * _), ← e, mul_assoc, ← mul_assoc (A x), ← this, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem harm.translateWitt (h : harm A g) (e : g * g' = 1) (x y) : (A x * A (g *ᵥ y)).trace = (A y * A (g' *ᵥ x)).trace := by
  rw [← mul_one (A (g *ᵥ y)), ← e, ← mul_assoc _ g, ← h, ← mul_assoc, trace_mul_comm, ← mul_assoc, h.inv2 e, mul_assoc, ← mul_assoc g',
    mul_eq_one_comm.1 e, one_mul, trace_mul_comm]
theorem harm.empty2 (h : harm A g) (e : g * g' = 1) {k : ℕ} (z : A x ^ k = 0) : A (g *ᵥ x) ^ k = 0 := by
  rw [← mul_one (_ ^ k), ← e, ← mul_assoc, ← (SemiconjBy.pow_right (h x) k).eq, z, mul_zero, zero_mul]
theorem harm.cexp (h : harm A g) (e : g * g' = 1) (z : IsNilpotent (A x)) : g * exp (A x) = exp (A (g *ᵥ x)) * g := by
  obtain ⟨k, z⟩ := z
  rw [IsNilpotent.exp_eq_sum z, IsNilpotent.exp_eq_sum (h.empty2 e z), Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right (h x) i).eq]
theorem homogeneous_trans (h : ∀ i b, g *ᵥ A (Pi.single i 1) *ᵥ Pi.single b 1 = A (g *ᵥ Pi.single i 1) *ᵥ g *ᵥ Pi.single b 1) : harm A g := fun y => by
  conv_rhs => rw [pi_eq_sum_univ' y, mulVec_sum, map_sum, Finset.sum_mul]
  rw [eq_sum_single_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mulVec_smul, map_smul, mul_smul_comm, smul_mul_assoc, Matrix.ext_of_mulVec_single (M := g * A (Pi.single i 1))
      (N := A (g *ᵥ Pi.single i 1) * g) fun b => by rw [← mulVec_mulVec, h, mulVec_mulVec]]
section
variable (l : IsNondegenerateLieBracket A)
include l
theorem IsNondegenerateLieBracket.isUnit_det_killing : IsUnit (traceForm4 A).det := isUnit_iff_ne_zero.2 fun z => by
  obtain ⟨v, a, b⟩ := exists_mulVec_eq_zero_iff.2 z
  exact a (l.nd v fun x => by rw [← dotProduct_traceForm2, b, dotProduct_zero])
theorem IsNondegenerateLieBracket.rep (φ : Vec2 n K →ₗ[K] K) : ∃ y, ∀ x, (A x * A y).trace = φ x := ⟨(traceForm4 A)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
  rw [← dotProduct_traceForm2, mulVec_mulVec, mul_nonsing_inv _ l.isUnit_det_killing, one_mulVec]
  exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
theorem IsNondegenerateLieBracket.inj (h : A y = 0) : y = 0 := l.nd y fun x => by rw [h, mul_zero, trace_zero]
theorem IsNondegenerateLieBracket.inv2 (x y z) : (A (A x *ᵥ y) * A z).trace = -(A y * A (A x *ᵥ z)).trace := by
  rw [l.monoElt, l.monoElt, sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle (A y) (A z)]
theorem IsNondegenerateLieBracket.tripleUltrafilter {δ : SquareMatrix n K} (h : ∀ x, A (δ *ᵥ x) = δ * A x - A x * δ) : ∃ y, δ = A y := by
  obtain ⟨y, e⟩ := l.rep (traceLinearMap _ K K ∘ₗ LinearMap.mulRight K δ ∘ₗ A)
  refine ⟨y, Matrix.ext_of_mulVec_single fun b => sub_eq_zero.1 (l.nd _ fun a => ?_)⟩
  have : _ = (A (A (Pi.single b 1) *ᵥ a) * δ).trace := e (A (Pi.single b 1) *ᵥ a)
  rw [l.monoElt] at this
  rw [map_sub, h, l.monoElt]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (A a) _ (A (Pi.single b 1))] at this ⊢
  exact sub_eq_zero.2 this.symm
theorem IsNondegenerateLieBracket.exists_double_preimage (h : IsNilpotent (A x)) : ∃ z, A x *ᵥ A x *ᵥ z = x := by
  by_contra f
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (A x * A x).mulVecLin) (x := x)
    (fun ⟨z, e⟩ => f ⟨z, (mulVec_mulVec _ _ _).trans e⟩) inferInstance
  obtain ⟨y, hy⟩ := l.rep φ
  have z : A x *ᵥ A x *ᵥ y = 0 := l.nd _ fun v => by
    have : φ ((A x * A x) *ᵥ v) = 0 := (Submodule.eq_bot_iff _).1 q _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rwa [← hy, ← mulVec_mulVec, l.inv2, l.inv2, neg_neg] at this
  refine p ?_
  rw [← hy, trace_mul_comm]
  exact (isNilpotent_trace_of_isNilpotent (isNilpotent_mul_of_commutator K (Y := A (A x *ᵥ y)) h (by rw [l.monoElt, add_sub_cancel])
    (sub_eq_zero.1 (by rw [← l.monoElt, z, map_zero])))).eq_zero
theorem IsNondegenerateLieBracket.exp_preserves (h : IsNilpotent (A x)) : harm A (exp (A x)) := fun y => by
  have n1 := (hCompatSymm _ _).isNilpotent_add (isAction_left.empty2 h) (lin_spec.empty2 h)
  have c1 := (commute_leftMul_precomp (A x) (A x)).add_right (commute_leftMul_rightMul (A x) (A x))
  have hNilpotentSub := c1.isNilpotent_sub (isAction_right.empty2 h) n1
  obtain ⟨c, e, f⟩ := exp_mulVec_of_sq_nilpotent hNilpotentSub
  have z : (mulLeftLin (A x) - (hP5 (A x) + rightMulAction2 (A x))) A = 0 := LinearMap.ext fun v => by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, leftMulOp_apply, precompOp_apply, rightMulOp_apply, l.monoElt, sub_add_cancel, sub_self, LinearMap.zero_apply]
  have := IsNilpotent.exp_add_of_commute (c1.sub_left rfl).symm n1 hNilpotentSub
  rw [add_sub_cancel, e, mul_assoc, (f _ rfl).eq, IsNilpotent.exp_add_of_commute (hCompatSymm _ _) (isAction_left.empty2 h) (lin_spec.empty2 h), ← isAction_right.exp h, ← isAction_left.exp h,
    ← lin_spec.exp h] at this
  have := LinearMap.congr_fun (LinearMap.congr_fun this A) y
  simpa only [Module.End.mul_apply, LinearMap.add_apply, z, map_zero, add_zero, Module.End.one_apply, leftMulOp_apply, precompOp_apply, rightMulOp_apply] using this
theorem IsNondegenerateLieBracket.exists_exp_of_nilpotent (h : harm A g) (u : IsNilpotent (g - 1)) : ∃ z, IsNilpotent (A z) ∧ g = exp (A z) := by
  obtain ⟨k, u⟩ := u
  obtain ⟨N, n1, hNilpotentSub, -⟩ := exists_nilpotent_log_of_one_add k (g - 1) (by rw [pow_succ, u, zero_mul])
  rw [add_sub_cancel] at hNilpotentSub
  have := (jordan_components_eq (isAction_right (n := n) (K := K)) isAction_left lin_spec commute_leftMul_precomp commute_leftMul_rightMul hCompatSymm (one_mul 1) (one_mul 1) (.one_left N) n1
    (Polynomial.irreducible_X_sub_C (1 : K)).squarefree (by simp) (β := A) (LinearMap.ext fun x => by
      rw [one_mul, hNilpotentSub, Module.End.mul_apply, leftMulOp_apply, precompOp_apply, rightMulOp_apply]; exact h x)).2
  obtain ⟨z, rfl⟩ := l.tripleUltrafilter (δ := N) fun x => eq_sub_of_add_eq (by
    have := (LinearMap.congr_fun this x).symm
    rwa [LinearMap.add_apply, LinearMap.add_apply, leftMulOp_apply, precompOp_apply, rightMulOp_apply] at this)
  exact ⟨z, n1, hNilpotentSub.symm⟩
end
variable (K) in
def hDist7 (d : Fin n → ℤ) : SquareMatrix n K := diagonal fun a => (d a : K)
theorem coeffDiag_neg : hDist7 K (-d) = -hDist7 K d := by simp [hDist7]
variable (A) in
def right2 (d : Fin n → ℤ) : Prop := ∀ i a b, A (Pi.single i 1) a b ≠ 0 → d a = d i + d b
theorem diagonal_mulVec_single2 (v : Fin n → K) (i) : diagonal v *ᵥ Pi.single i 1 = v i • (Pi.single i 1 : Vec2 n K) := by
  ext a; by_cases e : a = i <;> simp [e]
theorem partitionEntropy (h : g = g') (a b) : g a b = g' a b := by rw [h]
theorem IsNondegenerateLieBracket.weightTriangular_of_diagonal (l : IsNondegenerateLieBracket A) (h : A x = hDist7 K d) : right2 A d := fun i a b z => by
  have := l.monoElt x (Pi.single i 1)
  rw [h, hDist7, diagonal_mulVec_single2, map_smul] at this
  have := partitionEntropy this a b
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at this
  exact Int.cast_injective (α := K) (mul_right_cancel₀ z (by push_cast; linear_combination -this))
variable (K d S) in
def IsIrreducibleClosed : Submodule K (Vec2 n K) where
  carrier := {y | ∀ a, d a ∉ S → y a = 0}
  add_mem' := fun a b i h => by rw [Pi.add_apply, a i h, b i h, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ a i h => by rw [Pi.smul_apply, a i h, smul_zero]
variable (K d S) in
def Condition : Submodule K (SquareMatrix n K) where
  carrier := {g | ∀ a b, d a - d b ∉ S → g a b = 0}
  add_mem' := fun a b i j h => by rw [Matrix.add_apply, a i j h, b i j h, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ a i j h => by rw [Matrix.smul_apply, a i j h, smul_zero]
theorem block_mulVec_mem (h : g ∈ Condition K d S) (h' : y ∈ IsIrreducibleClosed K d S') (k : ∀ s ∈ S, ∀ t ∈ S', s + t ∈ S'') : g *ᵥ y ∈ IsIrreducibleClosed K d S'' := fun a f =>
  show ∑ b, g a b * y b = 0 from Finset.sum_eq_zero fun b _ => by
    by_cases c : d b ∈ S'
    · rw [h a b fun z => f (sub_add_cancel (d a) _ ▸ k _ z _ c), zero_mul]
    · rw [h' b c, mul_zero]
theorem block_mul_mem (h : g ∈ Condition K d S) (h' : g' ∈ Condition K d S') (k : ∀ s ∈ S, ∀ t ∈ S', s + t ∈ S'') : g * g' ∈ Condition K d S'' := fun a b f =>
  Matrix.mul_apply.trans (Finset.sum_eq_zero fun s _ => by
    by_cases c : d s - d b ∈ S'
    · rw [h a s fun z => f (sub_add_sub_cancel (d a) _ _ ▸ k _ z _ c), zero_mul]
    · rw [h' s b c, mul_zero])
theorem adjoint_mem_block_of_grading (r : right2 A d) (h : y ∈ IsIrreducibleClosed K d S) : A y ∈ Condition K d S := eq_sum_single_smul (A := A) y ▸ sum_mem fun i _ => by
  by_cases c : d i ∈ S
  · exact Submodule.smul_mem _ _ fun a b f => by_contra fun z => f (by rwa [r i a b z, add_sub_cancel_right])
  · rw [h i c, zero_smul]; exact zero_mem _
theorem single_mem_weightSpace {b} (h : d b ∈ S) : (Pi.single b 1 : Vec2 n K) ∈ IsIrreducibleClosed K d S := fun _ f => Pi.single_eq_of_ne (fun z => f (by rwa [z])) _
theorem isNilpotent_of_mem_negative_block (h : g ∈ Condition K d (Iio 0)) : IsNilpotent g := by
  have : ∀ k : ℕ, g ^ (k + 1) ∈ Condition K d (Iio (-k)) := fun k => by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [pow_succ]; exact block_mul_mem ih h fun s a t b => by simp only [mem_Iio] at *; omega
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin n × Fin n => (d p.2 - d p.1).toNat
  exact ⟨B + 1, Matrix.ext fun a b => this B a b (by have := hB (a, b); simp only [mem_Iio] at *; omega)⟩
theorem isNilpotent_single_of_weight_ne_zero (r : right2 A d) {j} (h : d j ≠ 0) : IsNilpotent (A (Pi.single j 1)) := h.lt_or_gt.elim (fun c => isNilpotent_of_mem_negative_block (adjoint_mem_block_of_grading r (single_mem_weightSpace c))) fun c =>
  isNilpotent_of_mem_negative_block (d := -d) (adjoint_mem_block_of_grading (fun i a b z => by simp only [Pi.neg_apply, r i a b z, neg_add]) (single_mem_weightSpace (neg_neg_of_pos c)))
theorem entry_eq_zero_of_unipotent_lower (h : g - 1 ∈ Condition K d (Iio 0)) (a b) (e : d b < d a) : g a b = 0 := by
  have := h a b (by simp only [mem_Iio]; omega)
  rwa [Matrix.sub_apply, one_apply_ne fun z => by simp [z] at e, sub_zero] at this
theorem inverse_triangular (h : ∀ a b, d a < d b → g a b = 0) (e : g * g' = 1) (a b) (f : d a < d b) : g' a b = 0 := by
  haveI := invertibleOfRightInverse _ _ e
  rw [← inv_eq_right_inv e]
  exact blockTriangular_inv_of_blockTriangular (b := -d) (fun a b c => h a b (neg_lt_neg_iff.1 c)) (neg_lt_neg f)
theorem exists_triangular_correction (r : right2 A d) (h : harm A g) (p : ∀ c, compressionDet (indicator2 K fun a => c ≤ d a) g ≠ 0) :
    ∃ Y u', harm A (g * Y) ∧ g * Y - 1 ∈ Condition K d (Iio 0) ∧ g * Y * u' = 1 ∧ ∀ a b, d a < d b → Y a b = 0 := by
  have hProjApply : ∀ c (y : Vec2 n K) a, ((indicator2 K fun a => c ≤ d a) *ᵥ y) a = if c ≤ d a then y a else 0 := fun c y a => by
    simp [indicator2, mulVec_diagonal]
  have inj : ∀ c, ∀ y ∈ IsIrreducibleClosed K d (Ici c), g *ᵥ y ∈ IsIrreducibleClosed K d (Iio c) → y = 0 := fun c y a b => eq_zero_of_mulVec_eq_zero (p c) (by
    have : (indicator2 K fun a => c ≤ d a) *ᵥ y = y := funext fun s => by rw [hProjApply]; split_ifs with f; exacts [rfl, (a s f).symm]
    rw [add_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this, one_mulVec, sub_self, add_zero]
    funext s; rw [hProjApply]; split_ifs with f; exacts [b s f.not_gt, rfl])
  have hExistsPreimage : ∀ b, ∃ y ∈ IsIrreducibleClosed K d (Ici (d b)), g *ᵥ y - Pi.single b 1 ∈ IsIrreducibleClosed K d (Iio (d b)) := fun b => by
    obtain ⟨y, e⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (p (d b)).isUnit) (Pi.single b 1)
    refine ⟨(indicator2 K fun a => d b ≤ d a) *ᵥ y, fun a f => (hProjApply _ _ _).trans (if_neg f), fun a f => ?_⟩
    rw [← e, add_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.sub_apply, hProjApply, hProjApply,
      if_pos (not_lt.1 f), if_pos (not_lt.1 f), sub_self, add_zero, sub_self]
  choose y hAd2 y2 using hExistsPreimage
  have c : ∀ b, (g * (of y)ᵀ) *ᵥ Pi.single b 1 = g *ᵥ y b := fun b => by rw [← mulVec_mulVec, mulVec_single_one]; rfl
  have s0 : (of y)ᵀ ∈ Condition K d (Ici 0) := fun a b f => hAd2 b a fun z => f (mem_Ici.2 (sub_nonneg.2 (mem_Ici.1 z)))
  have s1 : g * (of y)ᵀ - 1 ∈ Condition K d (Iio 0) := fun a b f => by
    have := y2 b a fun z => f (mem_Iio.2 (sub_neg.2 (mem_Iio.1 z)))
    rw [← c, ← one_mulVec (Pi.single b (1 : K)), mulVec_mulVec, mul_one, ← sub_mulVec] at this
    simpa using this
  obtain ⟨u', hu⟩ := (isNilpotent_of_mem_negative_block s1).isUnit_add_one.exists_right_inv
  refine ⟨_, u', homogeneous_trans fun i b => ?_, s1, by rwa [sub_add_cancel] at hu, fun a b f => s0 a b (sub_neg.2 f).not_ge⟩
  have w : A (Pi.single i 1) *ᵥ Pi.single b 1 ∈ IsIrreducibleClosed K d {d i + d b} := block_mulVec_mem (adjoint_mem_block_of_grading r (single_mem_weightSpace (S := {d i}) rfl)) (single_mem_weightSpace (S := {d b}) rfl)
    (by rintro _ rfl _ rfl; rfl)
  have := inj (d i + d b) _ (sub_mem (block_mulVec_mem s0 w (by rintro s a _ rfl; simpa using a)) (block_mulVec_mem (adjoint_mem_block_of_grading r (hAd2 i)) (hAd2 b) fun _ a _ b =>
      mem_Ici.2 (add_le_add (mem_Ici.1 a) (mem_Ici.1 b)))) (by
    convert sub_mem (block_mulVec_mem s1 w (S'' := Iio (d i + d b)) (by rintro s a _ rfl; simpa using a)) (add_mem (add_mem
      (block_mulVec_mem (adjoint_mem_block_of_grading r (y2 i)) (y2 b) fun _ a _ b => mem_Iio.2 (add_lt_add (mem_Iio.1 a) (mem_Iio.1 b))) (block_mulVec_mem (adjoint_mem_block_of_grading r (y2 i)) (single_mem_weightSpace (S := {d b}) rfl)
        (by rintro s a _ rfl; simpa using a))) (block_mulVec_mem (adjoint_mem_block_of_grading r (single_mem_weightSpace (S := {d i}) rfl)) (y2 b) (by rintro _ rfl s a; simpa using a))) using 1
    simp only [mulVec_sub, h.monoElt, sub_mulVec, map_sub, one_mulVec, ← mulVec_mulVec]
    abel)
  rw [c, c, ← h.monoElt, ← mulVec_mulVec, sub_eq_zero.1 this]
variable (A d) in
structure TriangularFactorization2 (g u u' m v v' : SquareMatrix n K) : Prop where
  hu : harm A u ∧ u - 1 ∈ Condition K d (Iio 0) ∧ u * u' = 1
  hWitness : harm A v ∧ v - 1 ∈ Condition K (-d) (Iio 0) ∧ v * v' = 1
  hm : ∀ a b, d a ≠ d b → m a b = 0
  eq : g = u * m * v'
theorem leadingCoefficientSpace (r : right2 A d) (h : harm A g) (e : g * g' = 1) (p : ∀ c, compressionDet (indicator2 K fun a => c ≤ d a) g ≠ 0) : ∃ u u' m v v', TriangularFactorization2 A d g u u' m v v' := by
  obtain ⟨Y, u', a1, a2, a3, hSpec2⟩ := exists_triangular_correction r h p
  have e1 : u' * g * Y = 1 := by rw [mul_assoc, mul_eq_one_comm.1 a3]
  have e2 := mul_eq_one_comm.1 e1
  obtain ⟨m, v', hScaledLe, hTagCapacity, hFirstIndexCard, hConstructionCost⟩ := exists_triangular_correction (d := -d) (fun i a b z => by simp only [Pi.neg_apply, r i a b z, neg_add])
    (((a1.inv2 a3).mul h).inv2 e1) fun c => left_ne_zero_of_mul (by
      rw [← compress_mul indicator_mul_self (Or.inl (indicator_mul_eq_sandwich fun a b s t => hSpec2 a b (by simp only [Pi.neg_apply] at s t; omega))), e2, minorDet_one indicator_mul_self]
      exact one_ne_zero)
  refine ⟨_, u', m, _, v', ⟨a1, a2, a3⟩, ⟨hScaledLe, hTagCapacity, hFirstIndexCard⟩, fun a b f => f.lt_or_gt.elim (fun c => ?_) fun c => hConstructionCost a b (neg_lt_neg c),
    by rw [mul_assoc g, mul_assoc g, hFirstIndexCard, mul_one]⟩
  rw [← one_mul m, ← e1, mul_assoc]
  exact block_mul_mem (d := d) (S := Ici 0) (S' := Ici 0) (S'' := Ici 0) (fun a b f => inverse_triangular hSpec2 e2 a b (sub_neg.1 (not_le.1 f)))
    (fun a b f => entry_eq_zero_of_unipotent_lower hTagCapacity a b (neg_lt_neg (sub_neg.1 (not_le.1 f)))) (fun _ a _ b => mem_Ici.2 (add_nonneg (mem_Ici.1 a) (mem_Ici.1 b)))
      a b (sub_neg.2 c).not_ge
end

variable {K : Type} [NormedField K] [CharZero K] {A : LinearAdMaps n K} {d : Fin n → ℤ} {ι : Type} {u u' : ι → SquareMatrix n K} {h : Vec2 n K}
theorem IsNondegenerateLieBracket.bounded_inverses_of_bounded_automorphisms (l : IsNondegenerateLieBracket A) (a : ∀ i, harm A (u i)) (e : ∀ i, u i * u' i = 1) (b : TwistedWronskianAutomorphy u) : TwistedWronskianAutomorphy u' := by
  convert (TwistedWronskianAutomorphy.const (traceForm4 A)⁻¹).mul ((TwistedWronskianAutomorphy.const (traceForm4 A)).mul b).translateWitt using 2 with i
  rw [← nonsing_inv_mul_cancel_left _ (u' i) l.isUnit_det_killing]
  congr 1
  ext s t
  have := (a i).translateWitt (e i) (Pi.single t 1) (Pi.single s 1)
  rw [← traceForm_mulVec_apply, ← traceForm_mulVec_apply, mulVec_mulVec, mulVec_mulVec] at this
  simpa using this.symm
theorem IsNondegenerateLieBracket.pow_bound_le_counting_bound (l : IsNondegenerateLieBracket A) (hh : A h = hDist7 K d) (a : ∀ i, harm A (u i) ∧ u i - 1 ∈ Condition K d (Iio 0) ∧ u i * u' i = 1)
    (b : ∀ j, d j ≠ 0 → (fun i => (hDist7 K d * A (u' i *ᵥ Pi.single j 1)).trace) ∈ boundedSubring2 K ι) : TwistedWronskianAutomorphy u := by
  have r := l.weightTriangular_of_diagonal hh
  have h0 : h ∈ IsIrreducibleClosed K d {0} := fun s f => by
    have := congrFun (l.alt h h) s
    rw [hh, Pi.neg_apply, hDist7, mulVec_diagonal, self_eq_neg] at this
    exact (mul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 f)
  have hAd2 : ∀ i, A ((u i - 1) *ᵥ h) ∈ Condition K d (Iio 0) := fun i => adjoint_mem_block_of_grading r (block_mulVec_mem (a i).2.1 h0 (by rintro s p _ rfl; simpa using p))
  have y2 : ∀ j, (fun i => (traceForm4 A *ᵥ (u i - 1) *ᵥ h) j) ∈ boundedSubring2 K ι := fun j => by
    by_cases c : d j = 0
    · convert zero_mem (boundedSubring2 K ι) using 1
      funext i
      exact (traceForm_mulVec_apply _ _).trans (Finset.sum_eq_zero fun s _ => block_mul_mem (S'' := Iio 0) (adjoint_mem_block_of_grading r (single_mem_weightSpace (S := {0}) c)) (hAd2 i)
        (by rintro _ rfl s p; simpa using p) s s (by simp))
    · convert sub_mem (b j c) (const_mem_bounded2 ((traceForm4 A *ᵥ h) j)) using 1
      funext i
      rw [sub_mulVec, one_mulVec, mulVec_sub, Pi.sub_apply, traceForm_mulVec_apply, (a i).1.translateWitt (a i).2.2, hh]; rfl
  have hFamily : TwistedWronskianAutomorphy fun i => A ((u i - 1) *ᵥ h) := fun s t => by
    convert sum_mem5 Finset.univ fun k _ => mul_mem14 (sum_mem5 Finset.univ fun j _ => mul_mem14 (const_mem_bounded2 ((traceForm4 A)⁻¹ k j)) (y2 j))
      (const_mem_bounded2 (A (Pi.single k 1) s t)) using 2 with i
    beta_reduce
    rw [eq_sum_single_smul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => congrArg (· * A (Pi.single k 1) s t) ?_
    generalize (u i - 1) *ᵥ h = w
    conv_lhs => rw [← one_mulVec w, ← nonsing_inv_mul _ l.isUnit_det_killing, ← mulVec_mulVec]
    rfl
  intro s t
  by_contra f
  obtain ⟨s, p, q⟩ := exists_max_image {s | (fun i => u i s t) ∉ boundedSubring2 K ι} d (toFinite _) ⟨s, f⟩
  refine p ?_
  by_cases c : d s < d t
  · have z : (d t - d s : K) ≠ 0 := by exact_mod_cast sub_ne_zero.2 c.ne'
    convert mul_mem14 (sum_mem5 Finset.univ (f := fun k i => A ((u i - 1) *ᵥ h) s k * u i k t) fun k _ => ?_) (const_mem_bounded2 (d t - d s : K)⁻¹)
      using 2 with i
    · rw [← Matrix.mul_apply, sub_mulVec, one_mulVec, map_sub, sub_mul, ← (a i).1, hh, hDist7, Matrix.sub_apply, mul_diagonal, diagonal_mul]
      field_simp
    by_cases e : d s < d k
    · exact mul_mem14 (hFamily s k) (by_contra fun z => e.not_ge (q k z))
    · convert zero_mem (boundedSubring2 K ι) using 1
      funext i
      exact mul_eq_zero_of_left (hAd2 i s k fun z => e (sub_neg.1 (mem_Iio.1 z))) _
  · convert const_mem_bounded2 ((1 : SquareMatrix n K) s t) using 2 with i
    exact sub_eq_zero.1 ((a i).2.1 s t fun z => c (sub_neg.1 (mem_Iio.1 z)))
theorem IsNondegenerateLieBracket.hundred_le_lam (l : IsNondegenerateLieBracket A) (hh : A h = hDist7 K d) (G : Subgroup (SquareMatrix n K)ˣ) (g1 : ∀ g ∈ G, harm A g.1)
    (g2 : ∀ j, d j ≠ 0 → ∀ s : K, ∃ g ∈ G, g.1 = exp (A (s • Pi.single j 1))) : ∃ (p : G → G × G) (u u' m v v' : G → SquareMatrix n K),
      (range p).Finite ∧ TwistedWronskianAutomorphy u ∧ TwistedWronskianAutomorphy v ∧ ∀ g, TriangularFactorization2 A d ((p g).1 * g * (p g).2).1.1 (u g) (u' g) (m g) (v g) (v' g) := by
  have r := l.weightTriangular_of_diagonal hh
  obtain ⟨B, hB⟩ := Finite.exists_le fun a => |d a|
  obtain ⟨s, p, s1, p1, p2, hSpec⟩ := hermitianDomain2 (heightMinorProd_conj_mem_finiteSpan (ht := d) (I := Finset.Icc (-|B|) (|B| + 1)) (fun q : G × G => q.1.1.1) (fun q => q.2.1.1)
    fun g : G => g.1.1) fun y => ⟨(1, y⁻¹), by simp [heightMinorProd_one]⟩
  choose u u' m v v' c using fun g : G => leadingCoefficientSpace r (g1 _ ((p g).1 * g * (p g).2).2) (Units.mul_inv _) fun c => by
    convert Finset.prod_ne_zero_iff.1 (p2 g) (max (-|B|) (min c (|B| + 1))) (Finset.mem_Icc.2 (by have := abs_nonneg B; omega)) using 4 with a
    have := abs_le.1 ((hB a).trans (le_abs_self B))
    omega
  have key : ∀ {w w' : G → SquareMatrix n K} j, d j ≠ 0 → (∀ g, harm A (w g) ∧ w g * w' g = 1) → (∀ t : K, ∃ F : G × G → G × G, ∀ g,
      SameWeightHeightLe d (Finset.Icc (-|B|) (|B| + 1)) ((F (p g)).1.1.1 * g.1.1 * (F (p g)).2.1.1) = SameWeightHeightLe d (Finset.Icc (-|B|) (|B| + 1))
        (exp (A (w' g *ᵥ t • Pi.single j 1))) * SameWeightHeightLe d (Finset.Icc (-|B|) (|B| + 1)) ((p g).1 * g * (p g).2).1.1) →
      (fun g => (hDist7 K d * A (w' g *ᵥ Pi.single j 1)).trace) ∈ boundedSubring2 K G := fun {w w'} j e a b => by
    obtain ⟨N, z⟩ := isNilpotent_single_of_weight_ne_zero r e
    have z' := fun g => ((a g).1.inv2 (a g).2).empty2 (mul_eq_one_comm.1 (a g).2) z
    convert diagonal_sum_bounded (ht := d) (I := Finset.Icc (-|B|) (|B| + 1)) z' fun t => ?_ using 2 with g
    · refine (add_eq_left.2 (mul_eq_zero_of_right ((|B| + 1 : ℤ) : K) (isNilpotent_trace_of_isNilpotent ⟨N, z' g⟩).eq_zero)).symm.trans ?_
      rw [Finset.sum_comm, trace, trace, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := abs_le.1 ((hB a).trans (le_abs_self B))
      rw [← Finset.sum_filter, Finset.sum_const, show (Finset.Icc (-|B|) (|B| + 1)).filter (· ≤ d a) = Finset.Icc (-|B|) (d a) from
        Finset.ext fun c => by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, Int.card_Icc, nsmul_eq_mul, ← Int.cast_natCast,
        Int.toNat_of_nonneg (by omega), diag_apply, diag_apply, hDist7, diagonal_mul]
      push_cast; ring
    obtain ⟨F, f⟩ := b t
    convert finite_choice_mem_bounded s1 p1 fun q _ => hSpec (F q) using 2 with g
    rw [← map_smul, ← mulVec_smul]
    exact eq_div_of_mul_eq (p2 g) (f g).symm
  have hNilpotent : ∀ {j}, d j ≠ 0 → ∀ t : K, IsNilpotent (A (t • Pi.single j 1)) := fun e t => by rw [map_smul]; exact (isNilpotent_single_of_weight_ne_zero r e).smul t
  have hVZero : ∀ g a b, d a < d b → v' g a b = 0 := fun g => inverse_triangular (fun a b f => entry_eq_zero_of_unipotent_lower (c g).hWitness.2.1 a b (neg_lt_neg f)) (c g).hWitness.2.2
  have ul := fun g => entry_eq_zero_of_unipotent_lower (c g).hu.2.1
  have hMZero : ∀ g a b, d b < d a → m g a b = 0 := fun g a b f => (c g).hm a b f.ne'
  have mu : ∀ g a b, d a < d b → m g a b = 0 := fun g a b f => (c g).hm a b f.ne
  refine ⟨p, u, u', m, v, v', s1.subset (range_subset_iff.2 p1), l.pow_bound_le_counting_bound hh (fun g => (c g).hu) fun j e => key j e
    (fun g => ⟨(c g).hu.1, (c g).hu.2.2⟩) fun t => ?_, l.pow_bound_le_counting_bound (h := -h) (by rw [map_neg, hh, coeffDiag_neg]) (fun g => (c g).hWitness) fun j e => ?_, c⟩
  · obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := g2 j e t
    refine ⟨fun q => (⟨x, x1⟩ * q.1, q.2), fun g => ?_⟩
    have := ((c g).hu.1.inv2 (c g).hu.2.2).cexp (mul_eq_one_comm.1 (c g).hu.2.2) (hNilpotent e t)
    rw [show ((⟨x, x1⟩ * (p g).1 : G).1.1 * g.1.1 * (p g).2.1.1) = x.1 * ((p g).1 * g * (p g).2).1.1 by simp [mul_assoc], (c g).eq, scaled_C_zero_add_beta_le_C_zero_aux,
      ← one_mul (exp _), ← (c g).hu.2.2, mul_assoc (u g) (u' g), this, ← mul_assoc, ← mul_assoc, mul_assoc (u g), mul_assoc _ (u' g),
      mul_eq_one_comm.1 (c g).hu.2.2, mul_one, heightMinorProd_mul_of_triangular (Or.inr (hVZero g)), heightMinorProd_mul_of_triangular (Or.inr (mu g)), heightMinorProd_mul_of_triangular (Or.inl (ul g)),
      heightMinorProd_mul_of_triangular (Or.inr (hVZero g)), heightMinorProd_mul_of_triangular (Or.inr (mu g))]
    ring
  have e : d j ≠ 0 := neg_ne_zero.1 e
  convert neg_mem (key j e (fun g => ⟨(c g).hWitness.1, (c g).hWitness.2.2⟩) fun t => ?_) using 2 with g
  · rw [coeffDiag_neg, neg_mul, trace_neg]; rfl
  obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := g2 j e t
  refine ⟨fun q => (q.1, q.2 * ⟨x, x1⟩), fun g => ?_⟩
  have := ((c g).hWitness.1.inv2 (c g).hWitness.2.2).cexp (mul_eq_one_comm.1 (c g).hWitness.2.2) (hNilpotent e t)
  rw [show ((p g).1.1.1 * g.1.1 * ((p g).2 * ⟨x, x1⟩ : G).1.1) = ((p g).1 * g * (p g).2).1.1 * x.1 by simp [mul_assoc], (c g).eq, scaled_C_zero_add_beta_le_C_zero_aux,
    mul_assoc _ (v' g), this, mul_assoc, mul_assoc, heightMinorProd_mul_of_triangular (Or.inl (ul g)), heightMinorProd_mul_of_triangular (Or.inl (hMZero g)), heightMinorProd_mul_of_triangular (Or.inr (hVZero g)),
    heightMinorProd_mul_of_triangular (Or.inl (ul g)), heightMinorProd_mul_of_triangular (Or.inl (hMZero g))]
  ring

end PureShimura2.GeometricPointStabilizers.TriBits
