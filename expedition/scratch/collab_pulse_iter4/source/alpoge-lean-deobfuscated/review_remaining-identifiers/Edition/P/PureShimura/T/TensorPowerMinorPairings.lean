/- Reading edition
Studies diagonal sum and tensor power embeddings of matrices, proving commutator,
exponential and transpose compatibilities. Uses minor-vector pairings to show their
vanishing forces singular products and annihilated vectors.
-/

import P.PureShimura.T.TensorPowerMatrixMinors
import P.PureShimura.E.EmbeddingExtensionAndPadicValuations

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.ComplexStructure
open Matrix Polynomial PureShimura2.EntrywiseAnalyticAt.G Function
open NormedSpace (exp)
section
variable {R : Type} [Ring R] [Algebra ℝ R] {G : Submodule ℝ R} (monoElt : ∀ x ∈ G, ∀ y ∈ G, x * y - y * x ∈ G)
include monoElt
theorem commutator_mem_pow {x : R} (h : x ∈ G) (n : ℕ) : ∀ M ∈ G ^ n, x * M - M * x ∈ G ^ n := by
  induction n with
  | zero =>
    intro M u
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (pow_zero G ▸ u)
    rw [Algebra.commutes, sub_self]; exact zero_mem _
  | succ n i =>
    rw [pow_succ]
    refine fun M u => Submodule.mul_induction_on u (fun P p Q q => ?_) fun a b p q => ?_
    · rw [show x * (P * Q) - P * Q * x = (x * P - P * x) * Q + P * (x * Q - Q * x) by noncomm_ring]
      exact add_mem (Submodule.mul_mem_mul (i P p) q) (Submodule.mul_mem_mul p (monoElt x h Q q))
    · rw [show x * (a + b) - (a + b) * x = (x * a - a * x) + (x * b - b * x) by noncomm_ring]; exact add_mem p q
theorem eq_zero_on_pow_of_decomposition (f : R →+ ℂ) (J : R) (wt : ∀ Q, Commute Q J → f Q = 0) (dec : ∀ x ∈ G, ∃ x₁ ∈ G, ∃ k ∈ G, ∃ x₀ ∈ G, ∃ c d : ℂ,
    x = x₁ + k + x₀ ∧ Commute k J ∧ (∀ M, f (x₁ * M) = c * f M) ∧ ∀ M, f (M * x₀) = d * f M) (n : ℕ) : ∀ M ∈ G ^ n, f M = 0 := by
  have key : ∀ i j, (∀ n < i + j, ∀ M ∈ G ^ n, f M = 0) → ∀ P ∈ G ^ i, ∀ Q ∈ G ^ j, Commute Q J → f (P * Q) = 0 := fun i => by
    induction i with
    | zero =>
      intro j _ P u Q _ c
      obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (pow_zero G ▸ u)
      exact wt _ (.mul_left (Algebra.commutes r J) c)
    | succ i h =>
      intro j z P u Q q c
      have z' : ∀ A ∈ G ^ i, ∀ B ∈ G ^ j, f (A * B) = 0 := fun A a B b =>
        z (i + j) (by omega) _ (pow_add G i j ▸ Submodule.mul_mem_mul a b)
      refine Submodule.mul_induction_on (C := fun P => f (P * Q) = 0) (pow_succ G i ▸ u) (fun P p x a => ?_) fun a b p q => by
        rw [add_mul, map_add, p, q, add_zero]
      obtain ⟨x₁, a1, k, a2, x₀, a3, c', d, rfl, e, l, r⟩ := dec x a
      rw [show P * (x₁ + k + x₀) * Q = x₁ * (P * Q) - (x₁ * P - P * x₁) * Q + P * (k * Q) + P * Q * x₀ + P * (x₀ * Q - Q * x₀) by
        noncomm_ring, map_add, map_add, map_add, map_sub, l, r, z' P p Q q, z' _ (commutator_mem_pow monoElt a1 i P p) Q q, z' P p _ (commutator_mem_pow monoElt a3 j Q q),
        h (j + 1) (fun n w => z n (by omega)) P p _ (pow_succ' G j ▸ Submodule.mul_mem_mul a2 q) (e.mul_left c)]
      simp
  induction n using Nat.strong_induction_on with
  | _ n h => exact fun M u => mul_one M ▸ key n 0 h M u 1 (pow_zero G ▸ Submodule.mem_one.2 ⟨1, map_one _⟩) (.one_left _)
end
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def slotEmbedding (l : κ) : Matrix ι ι ℂ →ₐ[ℂ] Matrix (κ → ι) (κ → ι) ℂ := .ofLinearMap
  ⟨⟨fun x => tau2 (update (fun _ => 1) l x), fun x y => by ext; simp only [tensor_update_apply, Matrix.add_apply, mul_add]⟩, fun c x => by
    ext; simp only [tensor_update_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]⟩
  ((congrArg tau2 (update_eq_self l _)).trans rho_one) fun x y => .symm ((tau_mul_tau _ _).trans (congrArg tau2 (funext fun j => by
    by_cases h : j = l <;> simp [h])))
theorem slotEmbedding_commute {l l' : κ} (h : l ≠ l') (x y : Matrix ι ι ℂ) : Commute (slotEmbedding l x) (slotEmbedding l' y) :=
  (tau_mul_tau _ _).trans (.trans (congrArg tau2 (funext fun j => by by_cases a : j = l <;> simp [a, h])) (tau_mul_tau _ _).symm)
theorem diagSum_commutator (x y : Matrix ι ι ℂ) : tensorDerivation κ (x * y - y * x) = tensorDerivation κ x * tensorDerivation κ y - tensorDerivation κ y * tensorDerivation κ x := by
  change ∑ l, slotEmbedding l _ = (∑ l, slotEmbedding l x) * (∑ l, slotEmbedding l y) - (∑ l, slotEmbedding l y) * ∑ l, slotEmbedding l x
  rw [Finset.sum_mul, Finset.mul_sum _ _ (∑ l, slotEmbedding l y), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fintype.sum_eq_single l fun j h => sub_eq_zero.2 (slotEmbedding_commute h.symm x y),
    map_sub, map_mul, map_mul]
theorem exp_diagSum_eq_tensorPower (x : Matrix ι ι ℂ) : exp (tensorDerivation κ x) = rho2 κ (exp x) := by
  have : ∀ s : Finset κ, exp (∑ l ∈ s, slotEmbedding l x) = tau2 fun l => if l ∈ s then exp x else 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, ite_false]; exact rho_one.symm
    | insert l s m i =>
      open scoped Matrix.Norms.Operator in
      rw [Finset.sum_insert m, Matrix.exp_add_of_commute _ _ (.sum_right _ _ _ fun j h => slotEmbedding_commute (ne_of_mem_of_not_mem h m).symm x x), i,
        show exp (slotEmbedding l x) = slotEmbedding l (exp x) from (NormedSpace.map_exp (slotEmbedding (ι := ι) l) (slotEmbedding l).toLinearMap.continuous_of_finiteDimensional x).symm]
      exact (tau_mul_tau _ _).trans (congrArg tau2 (funext fun j => by by_cases a : j = l <;> simp [a, m]))
  exact (this .univ).trans (congrArg tau2 (funext fun l => by simp))
theorem diagSum_transpose (x : Matrix ι ι ℂ) : (tensorDerivation κ x)ᵀ = tensorDerivation κ xᵀ := by
  ext I J
  simp only [tensorDerivation, LinearMap.coe_mk, AddHom.coe_mk, transpose_apply, Matrix.sum_apply, tensor_update_apply, Matrix.one_apply, eq_comm]
def F (Y : Matrix κ ι ℂ) (X : Matrix ι κ ℂ) : Matrix (κ → ι) (κ → ι) ℂ →ₗ[ℂ] ℂ where
  toFun M := minorDet2 Y ⬝ᵥ M *ᵥ minorDet2 Xᵀ
  map_add' _ _ := by rw [add_mulVec, dotProduct_add]
  map_smul' _ _ := by rw [smul_mulVec, dotProduct_smul]; rfl
variable {Y X' : Matrix κ ι ℂ} {X Y' : Matrix ι κ ℂ} {x j α P E : Matrix ι ι ℂ}
theorem form_mul_left_eq_trace (u : Y * Y' = 1) (h : Commute x (Y' * Y)) (M) : F Y X (tensorDerivation κ x * M) = (x * (Y' * Y)).trace * F Y X M := by
  have : Y * x = Y * x * Y' * Y := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h.eq, Matrix.mul_assoc, ← Matrix.mul_assoc, u, Matrix.one_mul]
  show minorDet2 Y ⬝ᵥ _ *ᵥ _ = _ * (minorDet2 Y ⬝ᵥ _)
  rw [← mulVec_mulVec, dotProduct_mulVec, minors_vecMul_derivation this, smul_dotProduct, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]; rfl
theorem minorPairing_mul_right (u : X' * X = 1) (h : Commute x (X * X')) (M) : F Y X (M * tensorDerivation κ x) = (x * (X * X')).trace * F Y X M := by
  have : Xᵀ * xᵀ = (X' * x * X)ᵀ * Xᵀ := by
    rw [← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h.eq, Matrix.mul_assoc, Matrix.mul_assoc, u,
      Matrix.mul_one]
  show minorDet2 Y ⬝ᵥ _ *ᵥ _ = _ * (minorDet2 Y ⬝ᵥ _)
  rw [← mulVec_mulVec, ← vecMul_transpose (tensorDerivation κ x), diagSum_transpose, minors_vecMul_derivation this, mulVec_smul, dotProduct_smul, trace_transpose,
    Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]; rfl
theorem form_map_ringHom (σ : ℂ →+* ℂ) (M) : F (Y.map σ) (X.map σ) (M.map σ) = σ (F Y X M) := by
  have : ∀ A : Matrix κ ι ℂ, minorDet2 (A.map σ) = σ ∘ minorDet2 A := fun A => funext fun I => (σ.map_det _).symm
  show minorDet2 _ ⬝ᵥ _ *ᵥ minorDet2 (Xᵀ.map σ) = σ (_ ⬝ᵥ _)
  rw [this, this, σ.map_dotProduct]
  exact congrArg _ (funext fun I => (σ.map_mulVec _ _ I).symm)
theorem det_eq_zero_of_minorPairing_vanish (h : F Y X (rho2 κ x) = 0) : (Y * x * X).det = 0 := by
  have e : minorDet2 Xᵀ = rho2 κ X *ᵥ minorDet2 1 := by
    rw [← vecMul_transpose, show (rho2 κ X)ᵀ = rho2 κ Xᵀ from rfl, minors_vecMul_tensorPow, Matrix.one_mul]
  have z : ∀ Z : Matrix κ κ ℂ, minorDet2 Z = Z.det • minorDet2 (1 : Matrix κ κ ℂ) := fun Z => funext fun I => by
    show det (Z.submatrix id I) = Z.det * det ((1 : Matrix κ κ ℂ).submatrix id I)
    rw [← det_mul]; congr 1; ext; simp [Matrix.mul_apply, Matrix.one_apply]
  have c : minorDet2 (1 : Matrix κ κ ℂ) = fun I => ((minorDet2 (1 : Matrix κ κ ℝ) I : ℝ) : ℂ) := funext fun I =>
    .trans (congrArg det (by ext; simp [Matrix.one_apply, apply_ite])) (Complex.ofRealHom.map_det _).symm
  change minorDet2 Y ⬝ᵥ _ *ᵥ _ = 0 at h
  rw [e, mulVec_mulVec, ← tensorPow_mul2, dotProduct_mulVec, minors_vecMul_tensorPow, z, smul_dotProduct, ← Matrix.mul_assoc, c] at h
  refine (mul_eq_zero.1 h).resolve_right fun h => ?_
  have : minorDet2 (1 : Matrix κ κ ℝ) ⬝ᵥ minorDet2 1 = 0 := by simp only [dotProduct] at h ⊢; exact_mod_cast h
  simpa [minorDet2] using congrFun (dotProduct_self_eq_zero.1 this) id

theorem exists_fixed_vector_annihilated {n : ℕ} (r : (Fin n → ℝ) →ₗ[ℝ] Matrix ι ι ℂ) (monoElt : ∀ x y, ∃ z, r z = r x * r y - r y * r x) (σ : ℂ →+* ℂ)
    (fx : ∀ k, (r (Pi.single k 1)).map σ = r (Pi.single k 1)) (p : P * P = P) (e : E * E = E) (t : P.trace = E.trace)
    (jp : Commute j (P.map σ)) (hCommE4 : Commute j (E.map σ)) (d : (j * P.map σ).trace ≠ (j * E.map σ).trace)
    (dec : ∀ x, ∃ x₁ k x₀, x = x₁ + k + x₀ ∧ Commute (r x₁) (E.map σ) ∧ Commute (r k) j ∧ Commute (r x₀) (P.map σ)) :
    ∀ B ∈ Submonoid.closure (exp '' Set.range r), ∃ v, v ≠ 0 ∧ P *ᵥ v = v ∧ E *ᵥ B *ᵥ v = 0 := by
  obtain ⟨N, X', X, rfl, u, -⟩ := exists_idempotent_factorization P p
  obtain ⟨N', Y, Y', rfl, w, -⟩ := exists_idempotent_factorization E e
  obtain rfl : N = N' := by
    rw [trace_mul_comm, u, trace_mul_comm, w, trace_one, trace_one] at t
    simpa using t
  simp only [Matrix.map_mul] at jp hCommE4 d dec
  have u' : X'.map σ * X.map σ = 1 := by rw [← Matrix.map_mul, u, Matrix.map_one _ (map_zero σ) (map_one σ)]
  have w' : Y.map σ * Y'.map σ = 1 := by rw [← Matrix.map_mul, w, Matrix.map_one _ (map_zero σ) (map_one σ)]
  let D := (tensorDerivation (a := ι) (R := ℂ) (Fin N)).restrictScalars ℝ ∘ₗ r
  have z := eq_zero_on_pow_of_decomposition (G := LinearMap.range D) (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      obtain ⟨z, h⟩ := monoElt x y
      exact ⟨z, (congrArg (tensorDerivation (Fin N)) h).trans (diagSum_commutator _ _)⟩) (F (Y.map σ) (X.map σ)).toAddMonoidHom (tensorDerivation _ j)
    (fun Q c => (mul_eq_zero.1 ((sub_mul _ _ _).trans (sub_eq_zero.2 ((minorPairing_mul_right u' jp Q).symm.trans
      ((congrArg _ c.eq).trans (form_mul_left_eq_trace w' hCommE4 Q)))))).resolve_left (sub_ne_zero.2 d)) (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨x₁, k, x₀, rfl, a, b, c⟩ := dec x
      exact ⟨_, ⟨x₁, rfl⟩, _, ⟨k, rfl⟩, _, ⟨x₀, rfl⟩, _, _, by rw [map_add, map_add], sub_eq_zero.1
        ((diagSum_commutator (r k) j).symm.trans (by rw [b.eq, sub_self, map_zero])), form_mul_left_eq_trace w' a, minorPairing_mul_right u' c⟩)
  let S := Algebra.adjoin ℂ (Set.range fun k => D (Pi.single k 1))
  have hVanishOnS : ∀ M ∈ S, F Y X M = 0 := fun M h => by
    refine (Submodule.span_le (p := LinearMap.ker (F Y X))).2 (fun M h => ?_) ((Algebra.adjoin_eq_span ℂ _).le h)
    obtain ⟨⟨n, a⟩, b⟩ : (∃ n, M ∈ LinearMap.range D ^ n) ∧ M.map σ = M := by
      induction h using Submonoid.closure_induction with
      | mem _ h => obtain ⟨k, rfl⟩ := h; exact ⟨⟨1, (pow_one (LinearMap.range D)).ge ⟨_, rfl⟩⟩, (tensorDerivation_map σ _).trans (congrArg _ (fx k))⟩
      | one => exact ⟨⟨0, (pow_zero (LinearMap.range D)).ge (Submodule.mem_one.2 ⟨1, map_one _⟩)⟩, Matrix.map_one _ (map_zero σ) (map_one σ)⟩
      | mul _ _ _ _ a b =>
        obtain ⟨⟨i, a⟩, a'⟩ := a; obtain ⟨⟨k, b⟩, b'⟩ := b
        exact ⟨⟨i + k, pow_add (LinearMap.range D) i k ▸ Submodule.mul_mem_mul a b⟩, by rw [Matrix.map_mul, a', b']⟩
    exact (map_eq_zero σ).1 ((form_map_ringHom σ M).symm.trans ((congrArg _ b).trans (z n M a)))
  intro B h
  have : rho2 (Fin N) B ∈ S := by
    induction h using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := h
      open scoped Matrix.Norms.Operator in
      refine exp_diagSum_eq_tensorPower (κ := Fin N) (r x) ▸ NormedSpace.exp_mem (R := ℂ) (s := S) S.toSubmodule.closed_of_finiteDimensional ?_
      show D x ∈ S
      rw [pi_eq_sum_univ' x, map_sum]
      exact sum_mem fun k _ => by
        rw [map_smul, ← Complex.coe_smul]; exact S.smul_mem (Algebra.subset_adjoin ⟨k, rfl⟩) _
    | one => rw [rho_one]; exact one_mem S
    | mul _ _ _ _ a b => rw [tensorPow_mul2]; exact mul_mem a b
  obtain ⟨v, v0, hMulVecZero⟩ := exists_mulVec_eq_zero_iff.2 (det_eq_zero_of_minorPairing_vanish (hVanishOnS _ this))
  refine ⟨X *ᵥ v, fun h => v0 ?_, by rw [mulVec_mulVec, Matrix.mul_assoc, u, Matrix.mul_one], ?_⟩
  · rw [← one_mulVec v, ← u, ← mulVec_mulVec, h, mulVec_zero]
  · rw [← mulVec_mulVec, mulVec_mulVec _ Y, mulVec_mulVec _ (Y * B), hMulVecZero, mulVec_zero]
end PureShimura2.ModularFunctionBounds.ComplexStructure
