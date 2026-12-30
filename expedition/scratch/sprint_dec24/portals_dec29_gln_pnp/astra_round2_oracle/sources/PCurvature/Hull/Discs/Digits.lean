import PCurvature.Hull.Discs.Defs

namespace PCurvatureTheory.Hull
open NumberField Finset

variable {F : Type} [Field F] [NumberField F] {ι κ κ' κ'' : Type} [Fintype κ] {D D' x : F} {r r' : ℝ} {A B : Matrix κ' κ F}

namespace Discs

theorem house_le (hr : 0 ≤ r) (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ r) : house x ≤ r := (pi_norm_le_iff_of_nonneg hr).2 h

theorem house_conj (τ : F ≃ₐ[ℚ] F) (x : F) : house (τ x) = house x := by
  have h (τ : F ≃ₐ[ℚ] F) (x : F) : house (τ x) ≤ house x :=
    house_le (house_nonneg x) fun φ => norm_embedding_le_house x (φ.comp τ.toRingEquiv.toRingHom)
  exact (h τ x).antisymm (by simpa using h τ.symm (τ x))

theorem house_zero : house (0 : F) = 0 := by simp [house]
theorem house_one : house (1 : F) = 1 := by simp [house]
theorem house_neg (x : F) : house (-x) = house x := by simp [house]

end Discs

namespace Digits
open Discs

theorem house_le (h : Digits D r A) (q p) : house (A q p) ≤ r :=
  (single_le_sum (fun p _ => house_nonneg (A q p)) (mem_univ p)).trans (h.sum_le q)

theorem norm_le (h : Digits D r A) (φ : F →+* ℂ) (q p) : ‖φ (A q p)‖ ≤ r := (norm_embedding_le_house _ φ).trans (h.house_le q p)

theorem norm_mulVec_le [Fintype κ'] (h : Digits D r A) (φ : F →+* ℂ) (x : κ → ℂ) : ‖(A.map φ).mulVec x‖ ≤ r * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg h.nonneg (norm_nonneg x))).2 fun q => (norm_sum_le _ _).trans ?_
  grw [← h.sum_le q, sum_mul]
  exact sum_le_sum fun p _ => norm_mul_le_of_le (norm_embedding_le_house _ φ) (norm_le_pi_norm x p)

theorem of_house_le (hr : 0 ≤ r) (h : ∀ q p, IsIntegral ℤ (D * A q p) ∧ house (A q p) ≤ r) : Digits D (Fintype.card κ * r) A :=
  ⟨by positivity, fun q p => (h q p).1, fun q => by simpa using sum_le_card_nsmul univ _ r fun p _ => (h q p).2⟩

theorem mono (h : Digits D r A) (hr : r ≤ r') : Digits D r' A := ⟨h.nonneg.trans hr, h.integral, fun q => (h.sum_le q).trans hr⟩

theorem mul_left (h : Digits D r A) (hD : IsIntegral ℤ D') : Digits (D' * D) r A :=
  ⟨h.nonneg, fun q p => mul_assoc D' D _ ▸ hD.mul (h.integral q p), h.sum_le⟩

theorem pow_mono {m n : ℕ} (h : Digits (D ^ m) r A) (hD : IsIntegral ℤ D) (hn : m ≤ n) (hr : r ≤ r') : Digits (D ^ n) r' A :=
  pow_sub_mul_pow D hn ▸ (h.mul_left (hD.pow _)).mono hr

theorem zero : Digits D 0 (0 : Matrix κ' κ F) := ⟨le_rfl, by simp [isIntegral_zero], by simp [Discs.house_zero]⟩

theorem diagonal [DecidableEq κ] {d : κ → F} (hr : 0 ≤ r) (h : ∀ q, IsIntegral ℤ (D * d q) ∧ house (d q) ≤ r) : Digits D r (.diagonal d) := by
  refine ⟨hr, fun q p => ?_, fun q => ?_⟩
  · rw [Matrix.diagonal_apply]; split_ifs <;> simp [h, isIntegral_zero]
  · simp [Matrix.diagonal_apply, apply_ite house, Discs.house_zero, h]

theorem one [DecidableEq κ] : Digits 1 1 (1 : Matrix κ κ F) := diagonal zero_le_one (by simp [isIntegral_one, Discs.house_one])

theorem neg (h : Digits D r A) : Digits D r (-A) :=
  ⟨h.nonneg, fun q p => by simpa using (h.integral q p).neg, by simpa [Discs.house_neg] using h.sum_le⟩

theorem add (h : Digits D r A) (h' : Digits D r' B) : Digits D (r + r') (A + B) := by
  refine ⟨add_nonneg h.nonneg h'.nonneg, fun q p => by simpa [mul_add] using (h.integral q p).add (h'.integral q p), fun q => ?_⟩
  grw [← h.sum_le q, ← h'.sum_le q, ← sum_add_distrib]
  exact sum_le_sum fun p _ => house_add_le _ _

theorem sum {s : Finset ι} {A : ι → Matrix κ' κ F} (h : ∀ i ∈ s, Digits D r (A i)) : Digits D (#s * r) (∑ i ∈ s, A i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using zero
  | cons i s hi ih =>
    rw [forall_mem_cons] at h
    rw [sum_cons, card_cons]
    exact (h.1.add (ih h.2)).mono (by push_cast; linarith)

theorem smul (h : Digits D r A) (hx : IsIntegral ℤ (D' * x)) (hr : house x ≤ r') : Digits (D' * D) (r' * r) (x • A) := by
  have h0 := (house_nonneg x).trans hr
  refine ⟨mul_nonneg h0 h.nonneg, fun q p => mul_mul_mul_comm D' x D _ ▸ hx.mul (h.integral q p), fun q => ?_⟩
  grw [← h.sum_le q, mul_sum]
  exact sum_le_sum fun p _ => (house_mul_le _ _).trans (mul_le_mul_of_nonneg_right hr (house_nonneg _))

theorem mul [Fintype κ'] {A : Matrix κ'' κ' F} (h : Digits D r A) (h' : Digits D' r' B) : Digits (D * D') (r * r') (A * B) := by
  refine ⟨mul_nonneg h.nonneg h'.nonneg, fun q p => ?_, fun q => ?_⟩
  · rw [Matrix.mul_apply, mul_sum]
    exact .sum _ fun k _ => mul_mul_mul_comm D _ D' _ ▸ (h.integral q k).mul (h'.integral k p)
  · calc _ ≤ ∑ p, ∑ k, house (A q k) * house (B k p) :=
          sum_le_sum fun p _ => (house_sum_le_sum_house _ _).trans (sum_le_sum fun k _ => house_mul_le _ _)
      _ ≤ ∑ k, house (A q k) * r' := by
          rw [sum_comm]
          exact sum_le_sum fun k _ => by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (h'.sum_le k) (house_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (h.sum_le q) h'.nonneg

theorem map (h : Digits D r A) (τ : F ≃ₐ[ℚ] F) : Digits (τ D) r (A.map τ) :=
  ⟨h.nonneg, fun q p => by simpa using map_isIntegral_int τ (h.integral q p), by simpa [house_conj] using h.sum_le⟩

end Digits

namespace Alike
variable [DecidableEq κ] {A B A' B' : Matrix κ κ F}

theorem refl (A : Matrix κ κ F) : Alike 1 1 A A := ⟨1, by simp, .one, .one⟩

theorem of_inv (e : B * A = 1) (h : Digits D r A) (h' : Digits D r B) : Alike D r A 1 := ⟨⟨A, B, mul_eq_one_comm.1 e, e⟩, (mul_one A).symm, h, h'⟩

theorem symm : Alike D r A B → Alike D r B A := fun ⟨d, e, h, h'⟩ => ⟨d⁻¹, by rw [e, Units.inv_mul_cancel_left], h', h⟩

theorem trans : Alike D r A B → Alike D' r' B B' → Alike (D * D') (r * r') A B' := fun ⟨d, e, h, h'⟩ ⟨d', e', k, k'⟩ =>
  ⟨d * d', by rw [e, e', Units.val_mul, mul_assoc], h.mul k, by rw [mul_comm D, mul_comm r]; exact k'.mul h'⟩

theorem mono (h : Alike D r A B) (hr : r ≤ r') : Alike D r' A B := h.imp fun _ h => ⟨h.1, h.2.1.mono hr, h.2.2.mono hr⟩

theorem pow_mono {m n : ℕ} (h : Alike (D ^ m) r A B) (hD : IsIntegral ℤ D) (hn : m ≤ n) (hr : r ≤ r') : Alike (D ^ n) r' A B :=
  h.imp fun _ h => ⟨h.1, h.2.1.pow_mono hD hn hr, h.2.2.pow_mono hD hn hr⟩

theorem mul_right (h : Alike D r A B) (S : Matrix κ κ F) : Alike D r (A * S) (B * S) := h.imp fun _ h => ⟨by rw [h.1, mul_assoc], h.2⟩

theorem smul (h : Alike D r A B) (x : F) : Alike D r (x • A) (x • B) := h.imp fun _ h => ⟨by rw [h.1, Matrix.mul_smul], h.2⟩

theorem mul (h : Alike D r A (x • 1)) (h' : Alike D' r' A' B) : Alike (D * D') (r * r') (A * A') (x • B) :=
  (h.mul_right A').trans (by simpa using h'.smul x)

theorem map (h : Alike D r A B) (τ : F ≃ₐ[ℚ] F) : Alike (τ D) r (A.map τ) (B.map τ) := by
  obtain ⟨d, rfl, h, h'⟩ := h
  let f : Matrix κ κ F →* Matrix κ κ F := τ.toRingEquiv.toRingHom.mapMatrix.toMonoidHom
  exact ⟨d.map f, f.map_mul _ _, h.map τ, h'.map τ⟩

theorem digits : Alike D r A B → Digits D' r' B → Digits (D * D') (r * r') A := fun ⟨_, e, h, _⟩ k => e ▸ h.mul k

theorem norm_le (h : Alike D r A B) (φ : F →+* ℂ) (x : κ → ℂ) : ‖(A.map φ).mulVec x‖ ≤ r * ‖(B.map φ).mulVec x‖ := by
  obtain ⟨d, rfl, h, -⟩ := h
  rw [Matrix.map_mul, ← Matrix.mulVec_mulVec]
  exact h.norm_mulVec_le φ _

end Alike
end PCurvatureTheory.Hull
