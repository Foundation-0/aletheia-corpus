/- Reading edition
Provides homogeneous coefficient vector lemmas, Galois twisting, an Ackermann comparison,
and arithmetic power bounds leading to a contradiction for cyclic orbit height gaps.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.CyclicOrbitHeightGap
open MvPolynomial Matrix
variable {ι T : Type} [Fintype ι] [AddCommGroup T] {x : T → ι → Q} {e : ℕ}

theorem dot_product_monomials_smul (p : HomogeneousFormCoeffs e ι) (c : Q) (z : ι → Q) : p ⬝ᵥ tensorPower e (c • z) = p ⬝ᵥ tensorPower e z * c ^ e := by
  simp only [dotProduct, tensorPower, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by ring
theorem exists_polynomial_eval_eq_dot_product (p : HomogeneousFormCoeffs e ι) : ∃ P : MvPolynomial ι Q, ∀ z, P.eval z = p ⬝ᵥ tensorPower e z :=
  ⟨∑ w, C (p w) * ∏ s, X (w s), fun z => by simp [dotProduct, tensorPower]⟩
theorem map_dot_product_monomials (γ : Q ≃+* Q) (p : HomogeneousFormCoeffs e ι) (z : ι → Q) : γ ((γ.symm ∘ p) ⬝ᵥ tensorPower e z) = p ⬝ᵥ tensorPower e (γ ∘ z) := by
  simp [dotProduct, tensorPower]

theorem sub2 (of : ∀ e (P : MvPolynomial ι Q), P.IsHomogeneous e → ∃ p : HomogeneousFormCoeffs e ι, ∀ y, P.eval y = p ⬝ᵥ tensorPower e y) {k : GroundField} {β : ℕ}
    (cut : CutOutByHomogeneousRelations β x) (is_galois_of_algebraic_alg_closed : ∀ γ : Q ≃+* Q, (∀ z ∈ k, γ z = z) → ∃ ρ : T ≃+ T, ∀ a, NonzeroScalarProportional (x (ρ a)) (γ ∘ x a)) {a : T}
    (hAlgebraic32 : ∀ m : ℤ, Corresponds k (x (m • a))) (ir : ∀ p q, VanishesToOrder (fun m : ℤ => x (m • a)) (p * q) →
      VanishesToOrder (fun m : ℤ => x (m • a)) p ∨ VanishesToOrder (fun m : ℤ => x (m • a)) q) {Γ : AddSubgroup T}
    (h : (Γ : Set T) = valClosure x (AddSubgroup.zmultiples a)) : a ∈ Γ ∧
    (∀ y ≠ 0, (∀ P, VanishesToOrder (fun b : Γ => x b) P → P.eval y = 0) → ∃ b : Γ, NonzeroScalarProportional y (x b)) ∧
    (∀ P P', VanishesToOrder (fun b : Γ => x b) (P * P') → VanishesToOrder (fun b : Γ => x b) P ∨ VanishesToOrder (fun b : Γ => x b) P') ∧
    ∀ (γ : Q ≃ₐ[k] Q) (b : Γ), ∃ b' : Γ, NonzeroScalarProportional (x b') (γ ∘ x b) := by
  have m0 : a ∈ Γ := h.ge fun e p o => o a (AddSubgroup.mem_zmultiples a)
  have up : ∀ P, VanishesToOrder (fun m : ℤ => x (m • a)) P → VanishesToOrder (fun b : Γ => x b) P := fun P v b c => by
    choose p hp using fun e => of e _ (homogeneousComponent_isHomogeneous e P)
    have s : ∀ (z : ι → Q) (c : Q), P.eval (c • z) =
        (∑ d ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial d (p d ⬝ᵥ tensorPower d z)).eval c := fun z c => by
      rw [Polynomial.eval_finset_sum]
      refine (congrArg (eval (c • z)) (sum_homogeneousComponent P).symm).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun d _ => ?_))
      rw [hp, dot_product_monomials_smul, Polynomial.eval_monomial]
    rw [s, Finset.sum_eq_zero fun d l => ?_, Polynomial.eval_zero]
    rw [h.le b.2 d (p d) ?_, map_zero]
    rintro _ ⟨m, rfl⟩
    simpa [Polynomial.coeff_monomial, Finset.mem_range_succ_iff.1 l, Finset.mem_range.1 l] using congrArg (·.coeff d)
      (Polynomial.funext (q := 0) fun c => (s _ c).symm.trans ((v m c).trans Polynomial.eval_zero.symm))
  refine ⟨m0, fun y hY o => ?_, fun P P' v => (ir P P' fun m => v ⟨_, zsmul_mem m0 m⟩).imp (up P) (up P'), fun γ b => ?_⟩
  · have w : ∀ e (p : HomogeneousFormCoeffs e ι), (∀ b ∈ Γ, p ⬝ᵥ tensorPower e (x b) = 0) → p ⬝ᵥ tensorPower e y = 0 := fun e p z => by
      obtain ⟨P, hP⟩ := exists_polynomial_eval_eq_dot_product p
      exact (hP y).symm.trans (o P fun b c => by rw [hP, dot_product_monomials_smul, z b b.2, zero_mul])
    obtain ⟨b, c, c0, rfl⟩ := cut y hY fun p z => w _ p fun b _ => z b
    exact ⟨⟨b, h.ge fun e p z => (mul_eq_zero.1 ((dot_product_monomials_smul p c _).symm.trans (w e p fun b m => h.le m e p z))).resolve_right
      (pow_ne_zero e c0)⟩, c, c0, rfl⟩
  · obtain ⟨ρ, hρ⟩ := is_galois_of_algebraic_alg_closed γ.toRingEquiv fun z m => γ.commutes ⟨z, m⟩
    refine ⟨⟨ρ b, h.ge fun e p z => ?_⟩, hρ b⟩
    obtain ⟨c, -, hCEq⟩ := hρ b
    rw [hCEq, dot_product_monomials_smul, ← map_dot_product_monomials, h.le b.2 e _ ?_, map_zero, zero_mul]
    rintro _ ⟨m, rfl⟩
    obtain ⟨y, hYMem, d, d0, hGammaEq⟩ := hAlgebraic32 m
    have q : γ.toRingEquiv ∘ x (m • a) = (γ d / d) • x (m • a) := by
      rw [hGammaEq, smul_smul, div_mul_cancel₀ _ d0]
      exact funext fun i => (map_mul γ d (y i)).trans (congrArg (γ d * ·) (γ.commutes ⟨_, hYMem i⟩))
    refine γ.toRingEquiv.injective ?_
    rw [map_dot_product_monomials, q, dot_product_monomials_smul, z _ ⟨m, rfl⟩, zero_mul, map_zero]

theorem height_eq_of_reindex_and_proportional (hk : ProjectiveHeightLaws) {κ : Type} [Fintype κ] (σ : κ ≃ ι) {y : κ → Q} {z : ι → Q} (h : NonzeroScalarProportional y (z ∘ σ)) : ht y = ht z :=
  ((hk κ κ y y).2.1 _ h).trans (le_antisymm ((hk ι κ z _).2.2.2.2.2.1 fun j => .inr ⟨σ j, 1, IsOfFinOrder.one, (one_mul _).symm⟩)
    ((hk κ ι _ z).2.2.2.2.2.1 fun j => .inr ⟨σ.symm j, 1, IsOfFinOrder.one, by simp⟩))

theorem two_mul_eight_mul_le_ack_five (g : ℕ) : 2 * (8 * g) ≤ ack 5 g := by
  have a := (ack_succ_right_le_ack_succ_left 3 (g + 1)).trans (ack_succ_right_le_ack_succ_left 4 g)
  rw [ack_three, add_assoc, add_assoc, pow_add] at a
  have b : g < 2 ^ g := Nat.lt_two_pow_self
  refine le_trans ?_ a
  omega
theorem scale2 {d r w : ℕ} (d0 : 0 < d) (h : r ≤ w * d) (n : ℕ) : (2 * r) ^ n ≤ (2 * d) ^ ((1 + w) * n) := by
  rw [pow_mul, pow_add, pow_one]
  refine Nat.pow_le_pow_left ((Nat.mul_le_mul_left 2 h).trans ?_) n
  rw [mul_comm w, ← mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.lt_pow_self (by omega)).le
theorem two_mul_pow_le_of_exponent_bound {d r w a a' b c c' : ℕ} (d0 : 0 < d) (h : r ≤ w * d) (l : a ≤ a') (m : 9 * (1 + w) * (a' + b) ≤ c) (l' : c ≤ c') :
    (2 * r) ^ a ≤ (2 * d) ^ c' :=
  (scale2 d0 h a).trans (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.mul_le_mul_left (1 + w) l]))
theorem false_of_incompatible_height_bounds {d r w a a' b c n : ℕ} {t q : ℝ} (d0 : 0 < d) (h : r ≤ w * d) (l : a ≤ a') (hBPos8 : 0 < b) (m : 9 * (1 + w) * (a' + b) ≤ c)
    (hn : n ≤ (2 * d) ^ b) (h1 : 1 ≤ (2 * r : ℝ) ^ a * t) (h2 : t ≤ (16 * (1 : ℕ) + 1) * (((n : ℤ) : ℝ) ^ 2 * q))
    (h3 : ((2 * d) ^ c : ℕ) * q ≤ 1) (q0 : 0 ≤ q) : False := by
  have k : (2 * r) ^ a * n ^ 2 * 2 ^ 5 ≤ (2 * d) ^ c := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (scale2 d0 h a) (Nat.pow_le_pow_left hn 2)) (Nat.pow_le_pow_left (by omega : 2 ≤ 2 * d) 5)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.mul_le_mul_left (1 + w) l])
  have k' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 k) q0
  have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 * r) ^ a)
  generalize (((2 * d) ^ c : ℕ) : ℝ) = N at h3 k'
  push_cast at k' this
  linarith

end CanonicalHeights2.P.CyclicOrbitHeightGap
