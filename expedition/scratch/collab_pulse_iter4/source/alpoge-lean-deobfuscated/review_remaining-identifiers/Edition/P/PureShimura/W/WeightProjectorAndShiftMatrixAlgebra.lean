/- Reading edition
Develops identities for the weight −1 diagonal projector, the block lift of a matrix and
the p-power shift matrix. Includes Killing-form compatibility, unit criteria modulo the
Jacobson radical and exponential normal forms.
-/

import P.PureShimura.W.WeightSupportedMatricesAndGoodPrimes

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
variable {n l p : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : SquareMatrix n A} {x y Z Z' : Vec2 n A}

theorem perm_apply_eq_of_fixes_torsion {ι : Type} (I : Ideal A) [IsAdicComplete I A] (T : (ι → A) → ι → A)
    (h : ∀ k v v', (∀ i, v i - v' i ∈ I ^ k) → ∀ i, T v i - T v' i ∈ I ^ (k + 1)) : ∃! v, T v = v := by
  have m : ∀ k (a b : A), a ≡ b [SMOD (I ^ k • ⊤ : Submodule A A)] ↔ a - b ∈ I ^ k := fun k a b => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have z : ∀ v v' : ι → A, (∀ k i, v i - v' i ∈ I ^ k) → v = v' := fun v v' e => funext fun i => sub_eq_zero.1
    (IsHausdorff.haus (I := I) inferInstance _ fun k => (m k _ _).2 ((sub_zero (v i - v' i)).symm ▸ e k i))
  have it : ∀ k v v' i, T^[k] v i - T^[k] v' i ∈ I ^ k := fun k v v' => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact h k _ _ ih
  choose v hWitness using fun i => IsPrecomplete.prec (I := I) inferInstance (f := fun k => T^[k] 0 i) fun {a b} e => (m _ _ _).2 (by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le e
    rw [Function.iterate_add_apply]; exact it a _ _ i)
  have e : T v = v := z _ _ fun k i => Ideal.pow_le_pow_right k.le_succ (by
    have := sub_mem ((m _ _ _).1 (hWitness i (k + 1))) (h k _ _ (fun i => (m _ _ _).1 (hWitness i k)) i)
    rwa [Function.iterate_succ_apply', sub_sub_sub_cancel_left] at this)
  exact ⟨v, e, fun w q => z _ _ fun k i => by
    simpa only [Function.iterate_fixed q, Function.iterate_fixed e] using it k w v i⟩
theorem mul_eq_iff_transpose_conj {K P P' Q Q' : SquareMatrix n A} (u : IsUnit K.det) (hP : Pᵀ * K = K * P') (hQ : Qᵀ * K = K * Q') (hg : gᵀ * K = K * g') :
    Q * (g * P) = g * P ↔ P' * g' * Q' = P' * g' := by
  have e1 : (g * P)ᵀ * K = K * (P' * g') := by rw [transpose_mul, mul_assoc, hg, ← mul_assoc, hP, mul_assoc]
  have e2 : (Q * (g * P))ᵀ * K = K * (P' * g' * Q') := by rw [transpose_mul, mul_assoc, hQ, ← mul_assoc, e1, mul_assoc]
  have v := (isUnit_iff_isUnit_det K).2 u
  exact ⟨fun h => v.mul_left_cancel (by rw [← e2, ← e1, h]), fun h => transpose_injective (v.mul_right_cancel (by rw [e2, e1, h]))⟩
theorem transpose_killing_eq_killing_inv (a : isLatticeAutomorphism H Λ g) : gᵀ * killingMatrix2 H.L A = killingMatrix2 H.L A * g⁻¹ :=
  (mul_nonsing_inv_cancel_right g _ (bounded_det2 a)).symm.trans (congrArg (· * g⁻¹) (L.harm.killingMatrix2 a.1.2 (mul_nonsing_inv _ (bounded_det2 a))))
theorem projector_mulVec_of_supported (a : ActiveKeysBounded H μ Λ Z) : adjointProjector H μ A *ᵥ Z = Z := funext fun i => by
  by_cases z : Z i = 0
  · simp [adjointProjector, mulVec_diagonal, z]
  · simp [adjointProjector, mulVec_diagonal, (a i z).1]
theorem supported_of_projector_mulVec (e : adjointProjector H μ A *ᵥ Z = Z) (a : IsIrreducibleClosed H Λ Z) : ActiveKeysBounded H μ Λ Z := fun i z =>
  ⟨by_contra fun c => z (by rw [← e]; simp [adjointProjector, mulVec_diagonal, c]), a i z⟩
theorem lift_mul_projector_eq : liftToGenericFiber H μ g * adjointProjector H μ A = adjointProjector H μ A * g * adjointProjector H μ A ∧ adjointProjector H μ A * liftToGenericFiber H μ g = adjointProjector H μ A * g * adjointProjector H μ A := by
  rw [liftToGenericFiber, add_mul, mul_add, sub_mul, mul_sub, mul_assoc _ _ (adjointProjector H μ A), ← mul_assoc (adjointProjector H μ A) (_ * g), ← mul_assoc _ _ g, SubmoduleModel]
  simp
theorem projector_map (τ : A →+* B) : (adjointProjector H μ A).map τ = adjointProjector H μ B := (diagonal_map (map_zero τ)).trans (by simp [adjointProjector, apply_ite τ])
theorem map22 (τ : A →+* B) : (liftToGenericFiber H μ g).map τ = liftToGenericFiber H μ (g.map τ) := by
  have : τ.mapMatrix (adjointProjector H μ A) = adjointProjector H μ B := projector_map τ
  show τ.mapMatrix _ = _
  rw [liftToGenericFiber, map_add, map_mul, map_mul, map_sub, map_one, this]; rfl
theorem isUnit_lift_map (u : IsUnit (liftToGenericFiber H μ g)) (τ : A →+* B) : IsUnit (liftToGenericFiber H μ (g.map τ)) := by
  rw [← map22]; exact u.map τ.mapMatrix
theorem det_unit_and_eq_inv_mul_vec {I : Ideal A} (j : I ≤ Ideal.jacobson ⊥) {a : A} (h : IsUnit (Ideal.Quotient.mk I a)) : IsUnit a := by
  obtain ⟨b, e⟩ := h.exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have := Ideal.mem_jacobson_bot.1 (j (Ideal.Quotient.eq.1 (show Ideal.Quotient.mk I (a * b) = Ideal.Quotient.mk I 1 from e))) 1
  exact isUnit_of_mul_isUnit_left (y := b) (by simpa using this)
variable (p H μ) in
def scaleByWeightDiffPower (f : SquareMatrix n A) : SquareMatrix n A := of fun i j => (p : A) ^ (H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ).toNat * f i j
theorem shift_map3 (τ : A →+* B) : (scaleByWeightDiffPower p H μ f).map τ = scaleByWeightDiffPower p H μ (f.map τ) := Matrix.ext fun _ _ => by simp [scaleByWeightDiffPower]
theorem shift_preserves_subfamily {S} (a : SubFamily H S f) : SubFamily H S (scaleByWeightDiffPower p H μ f) := fun i j e => a i j (right_ne_zero_of_mul e)
theorem weightOneDet_shift_mul_eq_lift_det : weightOneMinor H μ (hCofWeight p H μ A * g) = (liftToGenericFiber H (-μ) g).det := by
  rw [twoBlockTriangular_det _ (fun i => H.wt i ⬝ᵥ μ = 1) fun i a j b => by
    simp [liftToGenericFiber, adjointProjector, a, one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) (b ▸ a)), diagonal_apply_ne _ (ne_of_apply_ne (H.wt · ⬝ᵥ μ) (b ▸ a))],
    show toSquareBlockProp (liftToGenericFiber H (-μ) g) (fun i => ¬ H.wt i ⬝ᵥ μ = 1) = 1 from Matrix.ext fun i j => by
      simp [liftToGenericFiber, adjointProjector, toSquareBlockProp_def, i.2, one_apply, diagonal_apply, Subtype.ext_iff], det_one, mul_one]
  exact congrArg det (Matrix.ext fun i j => by
    simp [liftToGenericFiber, adjointProjector, hCofWeight, toSquareBlockProp_def, i.2, j.2, one_apply, diagonal_apply])

namespace TaggedIndex
variable (G : TaggedIndex H μ A)
include G
theorem lowerTriangular_iff_projector : isWeightTriangular H μ f ↔ adjointProjector H μ A * f * adjointProjector H μ A = adjointProjector H μ A * f ∧ adjointProjector H (-μ) A * (f * adjointProjector H (-μ) A) = f * adjointProjector H (-μ) A := by
  simp only [isWeightTriangular, ← Matrix.ext_iff, ← forall_and, adjointProjector, diagonal_mul, mul_diagonal, dotProduct_neg, neg_inj]
  refine forall₂_congr fun i j => ?_
  obtain ⟨a, b⟩ := abs_le.1 (G.w i)
  obtain ⟨c, d⟩ := abs_le.1 (G.w j)
  generalize H.wt i ⬝ᵥ μ = u at *
  generalize H.wt j ⬝ᵥ μ = v at *
  interval_cases u <;> interval_cases v <;> simp [eq_comm]
theorem projector_mulVec_h_eq_zero : adjointProjector H μ A *ᵥ G.h = 0 := funext fun i => by
  by_cases z : G.h i = 0
  · simp [adjointProjector, mulVec_diagonal, z]
  · simp [adjointProjector, mulVec_diagonal, show H.wt i = 0 from G.gradingElement_weight_zero i z]
theorem projector_mulVec_mulVec_h_eq_zero (a : isWeightTriangular H μ f) : adjointProjector H μ A *ᵥ f *ᵥ G.h = 0 := by
  rw [mulVec_mulVec, ← (G.lowerTriangular_iff_projector.1 a).1, ← mulVec_mulVec, projector_mulVec_h_eq_zero, mulVec_zero]
theorem isWeightTriangular_of_projector_kills (a : isLatticeAutomorphism H Λ f) (u : IsUnit (liftToGenericFiber H μ f)) (z : adjointProjector H μ A *ᵥ f *ᵥ G.h = 0) : isWeightTriangular H μ f := by
  have y : isWeightTriangular H μ (ad H.L A (f *ᵥ G.h)) := isWeightTriangular_iff_subFamily.2 (IsIrreducibleClosed.ad fun i e => by
    have : H.wt i ⬝ᵥ μ ≠ -1 := fun c => e (by simpa [adjointProjector, mulVec_diagonal, c] using congrFun z i)
    have := abs_le.1 (G.w i)
    show 0 ≤ _ ⬝ᵥ μ
    omega)
  have hYProp := (G.lowerTriangular_iff_projector.1 y).1
  have e := a.1.2 G.h
  rw [G.ad_gradingElement] at e
  have d : weightDiagonal2 H μ A * adjointProjector H μ A = -adjointProjector H μ A := by
    rw [weightDiagonal2, adjointProjector, diagonal_mul_diagonal, diagonal_neg]; congr; ext i; split_ifs with c <;> simp [*]
  have y2 : adjointProjector H μ A * ad H.L A (f *ᵥ G.h) = -adjointProjector H μ A := u.mul_right_cancel (by
    rw [← hYProp, mul_assoc, neg_mul, lift_mul_projector_eq.2, ← mul_assoc, ← mul_assoc, hYProp, mul_assoc _ _ f, ← e, mul_assoc, mul_assoc, d,
      mul_neg, mul_neg, mul_assoc])
  have hProjMulNeg : adjointProjector H μ A * f * weightDiagonal2 H μ A = -(adjointProjector H μ A * f) := by rw [mul_assoc, e, ← mul_assoc, y2, neg_mul]
  have hProjIdem : adjointProjector H μ A * f * adjointProjector H μ A = adjointProjector H μ A * f := by
    generalize adjointProjector H μ A * f = M at hProjMulNeg
    ext i j
    have := congrFun₂ hProjMulNeg i j
    obtain ⟨c, d⟩ := abs_le.1 (G.w j)
    simp only [weightDiagonal2, adjointProjector, mul_diagonal, Matrix.neg_apply] at this ⊢
    generalize H.wt j ⬝ᵥ μ = v at *
    interval_cases v
    · simp
    · simpa [eq_comm] using this
    · rw [Int.cast_one] at this
      simp only [Int.reduceNeg, reduceCtorEq, reduceIte]
      linear_combination (-Ring.inverse 2) * this + M i j * G.eq_zero_of_zsmul_eq_zero
  refine G.lowerTriangular_iff_projector.2 ⟨hProjIdem, (mul_eq_iff_transpose_conj G.k adjointProjector_transpose_killing adjointProjector_transpose_killing (transpose_killing_eq_killing_inv a)).2 (u.mul_left_cancel ?_)⟩
  rw [← mul_assoc, ← mul_assoc, lift_mul_projector_eq.1, hProjIdem, mul_nonsing_inv_cancel_right _ _ (bounded_det2 a), SubmoduleModel]
theorem ex_mul_adjointProjector (a : ActiveKeysBounded H μ Λ Z) : ex H Z * adjointProjector H μ A = adjointProjector H μ A := Matrix.ext_of_mulVec_single fun j => by
  rw [← mulVec_mulVec]
  exact G.ex_lo_eq (Λ := ⊤) (fun i e => ⟨(a i e).1, trivial⟩) (supported_of_projector_mulVec (by rw [mulVec_mulVec, SubmoduleModel]) fun _ _ => trivial)
theorem lowerTriangular_mul_exp_iff (a : isLatticeAutomorphism H Λ g) (u : IsUnit (liftToGenericFiber H μ g)) (z : ActiveKeysBounded H μ Λ Z) :
    isWeightTriangular H μ (g * ex H Z) ↔ liftToGenericFiber H μ g *ᵥ Z = -(adjointProjector H μ A *ᵥ g *ᵥ G.h) := by
  have e : adjointProjector H μ A *ᵥ (g * ex H Z) *ᵥ G.h = liftToGenericFiber H μ g *ᵥ Z + adjointProjector H μ A *ᵥ g *ᵥ G.h := by
    rw [← mulVec_mulVec, G.exp_mulVec_gradingElement z, mulVec_add, mulVec_add, add_comm, ← projector_mulVec_of_supported z, mulVec_mulVec Z (liftToGenericFiber H μ g), lift_mul_projector_eq.1,
      ← mulVec_mulVec, ← mulVec_mulVec]
  rw [eq_neg_iff_add_eq_zero, ← e]
  exact ⟨G.projector_mulVec_mulVec_h_eq_zero, G.isWeightTriangular_of_projector_kills (bounded_mul4 a (G.exp_isLatticeAutomorphism z)) (by rwa [liftToGenericFiber, mul_assoc, mul_assoc, G.ex_mul_adjointProjector z, ← mul_assoc])⟩
theorem activeKeysBounded_inv_projector (a : SubFamily H Λ g) (u : IsUnit (liftToGenericFiber H μ g)) (b : SubFamily H Λ k) : ActiveKeysBounded H μ Λ ((liftToGenericFiber H μ g)⁻¹ *ᵥ adjointProjector H μ A *ᵥ k *ᵥ G.h) := by
  have d := (isUnit_iff_isUnit_det _).1 u
  have s : SubFamily H Λ (adjointProjector H μ A) := diagonal_weightSupported Λ.zero_mem _
  have q : ∀ a ∈ (Λ : Set (Fin l → ℤ)), ∀ b ∈ (Λ : Set (Fin l → ℤ)), a + b ∈ (Λ : Set (Fin l → ℤ)) :=
    fun _ s _ t => Λ.add_mem s t
  have s1 : SubFamily H Λ (1 - adjointProjector H μ A) := by rw [adjointProjector, ← diagonal_one, diagonal_sub]; exact diagonal_weightSupported Λ.zero_mem _
  have hMemLambda : SubFamily H Λ (liftToGenericFiber H μ g) := ((s.mul a q).mul s q).add s1
  have s2 : SubFamily H Λ (liftToGenericFiber H μ g)⁻¹ := SubFamily.inv2 Λ.toAddSubmonoid hMemLambda d
  have hWtZero : IsIrreducibleClosed H Λ G.h := fun i h => by rw [show H.wt i = 0 from G.gradingElement_weight_zero i h]; exact Λ.zero_mem
  have e : adjointProjector H μ A * ((liftToGenericFiber H μ g)⁻¹ * adjointProjector H μ A) = (liftToGenericFiber H μ g)⁻¹ * adjointProjector H μ A := u.mul_left_cancel (by
    rw [← mul_assoc, lift_mul_projector_eq.1.trans lift_mul_projector_eq.2.symm, mul_assoc, mul_nonsing_inv_cancel_left _ _ d, SubmoduleModel])
  refine supported_of_projector_mulVec ?_ (s2.modularAction (s.modularAction (b.modularAction hWtZero q) q) q)
  generalize k *ᵥ G.h = v
  rw [mulVec_mulVec v, mulVec_mulVec v, e]
theorem hundred_le_lam (a : isLatticeAutomorphism H Λ g) (u : IsUnit (liftToGenericFiber H μ g)) : ∃! Z, ActiveKeysBounded H μ Λ Z ∧ isWeightTriangular H μ (g * ex H Z) := by
  have d := (isUnit_iff_isUnit_det _).1 u
  have z : ActiveKeysBounded H μ Λ _ := IsIrreducibleClosed.neg2 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (G.activeKeysBounded_inv_projector a.2 u a.2)
  have b := fun Z => G.lowerTriangular_mul_exp_iff (Z := Z) a u
  generalize adjointProjector H μ A *ᵥ g *ᵥ G.h = v at z b
  refine ⟨_, ⟨z, (b _ z).2 (by rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ d, one_mulVec])⟩, fun Z h => ?_⟩
  rw [← mulVec_neg, ← (b Z h.1).1 h.2, mulVec_mulVec, nonsing_inv_mul _ d, one_mulVec]
theorem isUnit_lift_of_lowerTriangular (a : isLatticeAutomorphism H Λ g) (h : isWeightTriangular H μ g) : IsUnit (liftToGenericFiber H μ g) := (isUnit_iff_isUnit_det _).2 <| isUnit_det_of_right_inverse (B := liftToGenericFiber H μ g⁻¹) (by
  rw [liftToGenericFiber, liftToGenericFiber, (G.lowerTriangular_iff_projector.1 h).1, add_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc, (G.lowerTriangular_iff_projector.1 h).1,
    mul_nonsing_inv_cancel_right _ _ (bounded_det2 a), ← (G.lowerTriangular_iff_projector.1 h).1]
  simp only [mul_sub, sub_mul, one_mul, mul_one, ← mul_assoc, SubmoduleModel, (G.lowerTriangular_iff_projector.1 h).1]
  abel)
theorem isUnit_lift_of_isUnit_mod_jacobson {I : Ideal A} (j : I ≤ Ideal.jacobson ⊥) (h : IsUnit (liftToGenericFiber H μ (g.map (Ideal.Quotient.mk I)))) : IsUnit (liftToGenericFiber H μ g) :=
  (isUnit_iff_isUnit_det _).2 (det_unit_and_eq_inv_mul_vec j (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map22]; exact (isUnit_iff_isUnit_det _).1 h))
theorem isUnit_lift_inv_of_neg_det (a : isLatticeAutomorphism H Λ g) (u : IsUnit (liftToGenericFiber H (-μ) g).det) : IsUnit (liftToGenericFiber H μ g⁻¹) := by
  have : (liftToGenericFiber H (-μ) g)ᵀ * killingMatrix2 H.L A = killingMatrix2 H.L A * liftToGenericFiber H μ g⁻¹ := by
    rw [liftToGenericFiber, liftToGenericFiber, transpose_add, transpose_mul, transpose_mul, transpose_sub, transpose_one, add_mul, sub_mul, mul_assoc, mul_assoc,
      adjointProjector_transpose_killing, ← mul_assoc gᵀ, transpose_killing_eq_killing_inv a, ← mul_assoc, ← mul_assoc, adjointProjector_transpose_killing, mul_add, mul_sub, one_mul, mul_one, mul_assoc, mul_assoc, mul_assoc]
  have := congrArg det this
  rw [det_mul, det_mul, det_transpose, mul_comm] at this
  exact (isUnit_iff_isUnit_det _).2 (G.k.mul_left_cancel this ▸ u)
theorem exists_unique_exp_normal_form {π : A} (r : IsRegular π) (j : π ∈ Ideal.jacobson ⊥) (a : isLatticeAutomorphism H Λ g)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) : ∃! Z, ActiveKeysBounded H μ Λ Z ∧ isWeightTriangular H μ (g * ex H (π • Z)) := by
  have G' := G.map (Ideal.Quotient.mk (Ideal.span {π}))
  have h' : isWeightTriangular H μ (g.map (Ideal.Quotient.mk (Ideal.span {π}))) := fun i j e =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (h i j e))
  have u' := G'.isUnit_lift_of_lowerTriangular (map_ringHom2 a _) h'
  obtain ⟨Z, ⟨z, e⟩, u⟩ := G.hundred_le_lam a (G.isUnit_lift_of_isUnit_mod_jacobson ((Ideal.span_singleton_le_iff_mem _).2 j) u')
  have := (G'.hundred_le_lam (map_ringHom2 a _) u').unique (y₂ := 0) ⟨IsIrreducibleClosed.map (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z _, by
    rw [← G.map_ex, ← Matrix.map_mul]; exact isWeightTriangular_map e _⟩ ⟨fun _ e => (e rfl).elim, by rwa [ex_zero, mul_one]⟩
  choose Y hY using fun i => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun this i))
  obtain rfl : Z = π • Y := funext hY
  exact ⟨Y, ⟨fun i c => z i fun q => c (r.left.mul_left_eq_zero_iff.1 q), e⟩, fun Y' h => funext fun i => r.left
    (congrFun (u (π • Y') ⟨IsIrreducibleClosed.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) h.1 π, h.2⟩) i)⟩
theorem shift_mul_ad_eq_ad_mul_shift (x : Vec2 n A) : (p : A) • (hCofWeight p H μ A * ad H.L A x) = ad H.L A (hCofWeight p H μ A *ᵥ x) * hCofWeight p H μ A := by
  rw [← smul_mul_assoc, hCofWeight, ← diagonal_smul]
  refine intervalGrading (μ := μ) _ _ _ (fun q i j e => ?_) x
  have := abs_le.1 (G.w q); have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  rw [Pi.smul_apply, smul_eq_mul, ← pow_succ', ← pow_add]
  congr 1; omega
theorem shift_mul_shift_neg : hCofWeight p H μ A * hCofWeight p H (-μ) A = (p : A) ^ 2 • 1 := by
  rw [hCofWeight, hCofWeight, diagonal_mul_diagonal, smul_one_eq_diagonal]
  congr; ext i
  have := abs_le.1 (G.w i)
  rw [← pow_add, dotProduct_neg]; congr 1; omega
theorem shift_ad_commute_of_weight {s : ℤ} {a b : ℕ} (z : IsIrreducibleClosed H {v | v ⬝ᵥ μ = s} Z) (e : s + b = a) :
    (p : A) ^ a • (hCofWeight p H μ A * ad H.L A Z) = (p : A) ^ b • (ad H.L A Z * hCofWeight p H μ A) := Matrix.ext fun i j => by
  by_cases c : ad H.L A Z i j = 0
  · simp [hCofWeight, c]
  have := z.ad i j c
  have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  simp only [Set.mem_setOf, sub_dotProduct, hCofWeight, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at *
  rw [mul_comm (ad H.L A Z i j), ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  congr 2; omega
theorem shift_mul_exp (z : ActiveKeysBounded H μ Λ Z) : hCofWeight p H μ A * ex H Z = ex H ((p : A) • Z) * hCofWeight p H μ A := by
  have := G.shift_ad_commute_of_weight (p := p) (a := 0) (b := 1) (fun i e => (z i e).1) rfl
  rw [pow_zero, one_smul, pow_one, ← smul_mul_assoc, ← L.ad_smul] at this
  simp only [ex, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, this]
  rw [mul_assoc _ (hCofWeight p H μ A), this, mul_assoc]
theorem exp_mul_shift_of_neg_supported (z : ActiveKeysBounded H (-μ) Λ Z) : ex H Z * hCofWeight p H μ A = hCofWeight p H μ A * ex H ((p : A) • Z) := by
  have := G.shift_ad_commute_of_weight (p := p) (s := 1) (a := 1) (b := 0) (fun i e => neg_inj.1 ((dotProduct_neg _ _).symm.trans (z i e).1)) rfl
  rw [pow_zero, one_smul, pow_one, ← mul_smul_comm, ← L.ad_smul] at this
  simp only [ex, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, this]
  rw [mul_assoc _ (hCofWeight p H μ A), this, mul_assoc]
theorem mul_index_eq_index_mul_shift (a : isWeightTriangular H μ f) : f * hCofWeight p H μ A = hCofWeight p H μ A * scaleByWeightDiffPower p H μ f := Matrix.ext fun i j => by
  rw [hCofWeight, mul_diagonal, diagonal_mul, scaleByWeightDiffPower, of_apply]
  by_cases c : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ
  · simp [a i j c]
  have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  rw [mul_comm, ← mul_assoc, ← pow_add]
  congr 2; omega
theorem automorphism_of_shift_conj (r : IsRegular (p : A)) (a : isLatticeAutomorphism H Λ g) (e : g * hCofWeight p H μ A = hCofWeight p H μ A * g') : isLatticeAutomorphism H Λ g' := by
  have d := congrArg det e
  rw [det_mul, det_mul, mul_comm, hCofWeight, det_diagonal, Finset.prod_pow_eq_pow_sum] at d
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 ((r.pow _).left d ▸ bounded_det2 a), fun x => pScaling_mul_left_cancel (H := H) (μ := μ) r (smul_left_cancel_of_isRegular r ?_)⟩,
    fun i j c => a.2 i j fun z => c ((r.pow _).left.mul_left_eq_zero_iff.1 ((diagonal_mul _ g' i j).symm.trans
      ((congrFun₂ e i j).symm.trans ((mul_diagonal _ g i j).trans (by rw [z, zero_mul])))))⟩
  rw [← mul_assoc, ← e, mul_assoc, ← mul_smul_comm, G.shift_mul_ad_eq_ad_mul_shift, ← mul_assoc, a.1.2, mulVec_mulVec, mul_assoc, e, ← mul_assoc,
    ← mulVec_mulVec, ← G.shift_mul_ad_eq_ad_mul_shift, smul_mul_assoc, mul_assoc]
theorem exists_twisted_conjugate2 (r : IsRegular (p : A)) (j : (p : A) ∈ Ideal.jacobson ⊥) (a : isLatticeAutomorphism H Λ g)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → (p : A) ∣ g i j) : ∃ g', isLatticeAutomorphism H Λ g' ∧ g * hCofWeight p H μ A = hCofWeight p H μ A * g' := by
  obtain ⟨Z, ⟨z, e⟩, -⟩ := G.exists_unique_exp_normal_form r j a h
  have := G.mul_index_eq_index_mul_shift (p := p) e
  rw [mul_assoc, ← G.shift_mul_exp z, ← mul_assoc] at this
  have := (mul_nonsing_inv_cancel_right _ _ (bounded_det2 (G.exp_isLatticeAutomorphism z))).symm.trans ((congrArg (· * (ex H Z)⁻¹) this).trans (mul_assoc _ _ _))
  exact ⟨_, G.automorphism_of_shift_conj r a this, this⟩
end TaggedIndex

end PureShimura2.LatticeModel.TriBits
