/- Reading edition
Defines a lower valuation condition and finds a common exponent satisfying two valuation
inequalities by transferring lower bounds between successive thresholds.
-/

import P.AdditionalResults.B.BoxFiltrationsAndUniformLogExponents
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.BoxDescent.W
open Set UniformBounds2
open BoundContext (maxValuation2)
open Fintype (card)
open DerivationHeights.Frame2.J (map_log_jacobian_det)
theorem exists_fin_range_cover_of_encard_le {α : Type} [Nonempty α] {S : Set α} {s : ℕ} (h : S.encard ≤ s) : ∃ f : Fin s → α, S ⊆ range f := by
  have := (finite_of_encard_le_coe h).fintype
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := S) (β := Fin s) (by
    rw [encard_eq_coe_toFinset_card, Nat.cast_le, toFinset_card] at h
    rwa [Fintype.card_fin])
  exact ⟨Function.extend g Subtype.val fun _ => Classical.arbitrary α, fun a m => ⟨g ⟨a, m⟩, g.injective.extend_apply _ _ _⟩⟩
theorem exists_order_embedding_constant_predicates {κ : Type} [Fintype κ] {N : ℕ} (C : ℕ) (h : card κ ≤ N) (Q : Fin (2 ^ N * C + 1) → κ → Prop) : ∃ f : Fin (C + 1) ↪o Fin (2 ^ N * C + 1), ∀ i j, Q (f i) = Q (f j) := by
  classical
  obtain ⟨y, l⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card Q (n := C) (by
    rw [Fintype.card_fun, Fintype.card_prop, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right C (Nat.pow_le_pow_right two_pos h)))
  have m := fun i => (Finset.mem_filter.1 (Finset.orderEmbOfCardLe_mem _ (Nat.succ_le_of_lt l) i)).2
  exact ⟨_, fun i j => (m i).trans (m j).symm⟩
variable {k K σ ι β : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype β] {O : ValuationSubring K} {π : K}
theorem exponent_arith_bound (un : IsValuationUniformizer O π) {a w : K} (h : O.valuation a < O.valuation w) : O.valuation a ≤ O.valuation (π * w) := by
  have p := zero_le.trans_lt h
  have := un.2.2 (a / w) (by rw [map_div₀]; exact (div_lt_one₀ p).2 h)
  rwa [map_div₀, div_le_iff₀ p, ← map_mul] at this
def HasScaledJacobianBound (D : σ → Derivation k K K) (x : ι → K) (c m : ℕ) (p : K) (U : β → K) (O : ValuationSubring K) (ρ : ℕ) : Prop :=
  ∃ π, IsValuationUniformizer O π ∧ ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (p * π ^ ρ) * (ht x O ^ c * O.valuation (map_log_jacobian_det D u) ^ m) ≤ maxValuation2 O U
theorem eq_zero_of_zsmul_eq_zero {D : σ → Derivation k K K} {x : ι → K} {c m m' : ℕ} {p p' X : K} {U U' : β → K} {v : σ → K} (un : IsValuationUniformizer O π) (hMem211 : ∀ j, v j ∈ O)
    (hMaximal20 : ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (map_log_jacobian_det D u) ≤ O.valuation (map_log_jacobian_det D v)) (e : ht x O = O.valuation X) (up : maxValuation2 O U ≤ O.valuation (p * (X ^ c * map_log_jacobian_det D v ^ m))) (r : ℕ)
    (h : HasScaledJacobianBound D x c m' p' U' O r) (tr : ∀ ρ < r, HasScaledJacobianBound D x c m p U O ρ → HasScaledJacobianBound D x c m' p' U' O ρ) :
    ∃ ρ, O.valuation (p' * π ^ ρ * (X ^ c * map_log_jacobian_det D v ^ m')) ≤ maxValuation2 O U' ∧ maxValuation2 O U ≤ O.valuation (p * π ^ ρ * (X ^ c * map_log_jacobian_det D v ^ m)) := by
  have lo : ∀ ρ, HasScaledJacobianBound D x c m' p' U' O ρ → O.valuation (p' * π ^ ρ * (X ^ c * map_log_jacobian_det D v ^ m')) ≤ maxValuation2 O U' := fun ρ ⟨π', u', q⟩ => by
    have := q v hMem211
    simp only [map_mul, map_pow, e, le_antisymm (un.2.2 _ u'.2.1) (u'.2.2 _ un.2.1)] at this ⊢
    exact this
  induction r with
  | zero => exact ⟨0, lo 0 h, by rwa [pow_zero, mul_one]⟩
  | succ r ih =>
    by_cases q : HasScaledJacobianBound D x c m p U O r
    · exact ih (tr r r.lt_succ_self q) fun ρ l => tr ρ (l.trans r.lt_succ_self)
    obtain ⟨u, huMem, l⟩ : ∃ u : σ → K, (∀ j, u j ∈ O) ∧ maxValuation2 O U < O.valuation (p * π ^ r) * (ht x O ^ c * O.valuation (map_log_jacobian_det D u) ^ m) := by
      by_contra! n
      exact q ⟨π, un, n⟩
    refine ⟨r + 1, lo _ h, Finset.sup_le fun a _ => (exponent_arith_bound un (w := p * π ^ r * (X ^ c * map_log_jacobian_det D v ^ m)) ((valuation_le_maxValuation O U a).trans_lt (l.trans_le ?_))).trans_eq (congrArg _ (by ring))⟩
    rw [map_mul _ (p * π ^ r), map_mul _ (X ^ c), map_pow _ X, map_pow _ (map_log_jacobian_det D v), e]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' (hMaximal20 u huMem) m))
end UniformPoints2.BoxDescent.W
