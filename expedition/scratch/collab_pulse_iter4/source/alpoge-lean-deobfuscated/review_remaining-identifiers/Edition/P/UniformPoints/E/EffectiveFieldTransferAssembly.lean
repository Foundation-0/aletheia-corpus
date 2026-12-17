/- Reading edition
Combines arithmetic computability, two effective hypersurface hypotheses, and a growth
estimate to establish the required transfer statement.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.UniformPoints.I.IntegerRelationsUnderReindexing

set_option autoImplicit false
namespace UniformPoints2.FieldEmbeddingTransfer2
open MvPolynomial SmoothHypersurfaces2.Vojta

theorem exists_computable_bound_rationals (hComputableComp : SmoothHypersurfaces2.Vojta.ArithmeticComputability2) (wd : SmoothHypersurfaces2.Vojta.WordPolynomialBounds) (ch : SmoothHypersurfaces2.Vojta.JacobianParameterHeightBound) (grw : UniformPoints2.boundedPredicatesMonotone) : UniformPoints2.existsComputableBoundRationals := by
  obtain ⟨E₀, p0, k, hkComp, H⟩ := ch
  refine ⟨fun b => E₀ b + 3 ^ 2 ^ k b, ((hComputableComp _ _).2 p0.to_comp ((hComputableComp _ _).2 (Computable.const 3) ((hComputableComp _ _).2 (Computable.const 2) hkComp).2.2.1).2.2.1).1, ?_⟩
  rintro b m p c τ u f ⟨p1, pb, finalCost, minimalActivityWeight, fr, hIsometryId, t0, v, hv, intCastMulVec⟩
  have hbPos : 1 ≤ b := le_trans p1 pb
  obtain ⟨q, hqTrue, hqFalse, hqTau, hqRest⟩ : ∃ q : Bool ⊕ Fin p ⊕ Fin c × Fin p → ℚ, q (.inl true) = f ∧ q (.inl false) = 1 ∧ (∀ a, q (.inr (.inl a)) = τ a) ∧
      ∀ j i, q (.inr (.inr (j, i))) = u j i := ⟨Sum.elim (cond · f 1) (Sum.elim τ fun x => u x.1 x.2), rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨y, hyNum, y2⟩ : ∃ y : (Bool ⊕ Fin p ⊕ Fin c × Fin p) × Bool → ℤ, (∀ t, y (t, true) = (q t).num) ∧ ∀ t, y (t, false) = (q t).den :=
    ⟨fun x => cond x.2 (q x.1).num (q x.1).den, fun _ => rfl, fun _ => rfl⟩
  have hVal : ∀ x, Val b (fun x => (y x : ℚ)) (y x) := fun x => ⟨X x, (wd _ _ b).1 (total_degree_and_coeff_bound_X x hbPos).1 (total_degree_and_coeff_bound_X x hbPos).2, aeval_X _ x⟩
  have hRepq : ∀ t, HasBoundedRationalExpression b (fun x => (y x : ℚ)) (q t) := fun t => by
    refine ⟨_, ?_, hVal (t, false), ?_⟩
    · rw [y2]
      exact Int.cast_ne_zero.2 (Int.natCast_ne_zero.2 (q t).den_nz)
    · rw [y2, Int.cast_natCast, Rat.den_mul_eq_num, ← hyNum]
      exact hVal _
  have hJacData : HasBoundedJacobianData (E₀ b) b (fun x => (y x : ℚ)) τ := by
    refine ⟨c, finalCost, m, minimalActivityWeight, u, v, fun _ => 1, f, fun P w => fr P (((wd _ P _).2.2 w).1 _ (Nat.le_add_right _ _)), hIsometryId, hqTrue ▸ hRepq _,
      fun a => ⟨t0 a, hqTau a ▸ hRepq _⟩, fun j => ⟨one_ne_zero, (hv j).1, hqFalse ▸ hRepq _, fun i => ⟨hqRest j i ▸ hRepq _, (hv j).2 i⟩⟩,
      fun k => intCastMulVec fun j => .inl (k j), fun k => ?_⟩
    obtain ⟨N, n1, hNPos, Q, h1, h2⟩ := intCastMulVec k
    simp only [mul_one]
    refine ⟨N, n1, hNPos, Q, fun j => ?_, h2⟩
    obtain ⟨_, ⟨a, a1, rfl⟩, e⟩ := h1 j
    refine ((grw ℚ (Fin c) (fun j => scaledAndReciprocalFamily (base_scale_input (u j) (v j) ^ m / f) τ (u j) 1 (k j)) (Q j)).1 _ _
      (Function.Embedding.inl.trans Function.Embedding.inr) b b le_rfl rfl).1 ⟨_, ⟨fun w => a (Option.map
        (Function.Embedding.inl.trans Function.Embedding.inr : Fin c ↪ Unit ⊕ Fin c ⊕ Fin c) ∘ w), fun _ => a1 _, rfl⟩, Eq.trans ?_ e⟩
    refine aeval_word_sum_restrict_support (Function.Embedding.inl.trans Function.Embedding.inr : Fin c ↪ Unit ⊕ Fin c ⊕ Fin c)
      (Sum.elim (fun _ => 0) (Sum.elim (fun j => scaledAndReciprocalFamily (base_scale_input (u j) (v j) ^ m / f) τ (u j) 1 (k j)) fun _ => 0)) ?_ a
    rintro (_ | i | _) n
    exacts [rfl, absurd ⟨i, rfl⟩ n, rfl]
  obtain ⟨P, d1, d2, z, n⟩ := rel τ ⟨0, p1⟩ (H b b p 1 _ ℚ _ τ le_rfl pb one_pos hJacData (fun O _ i => intCast_mem O _) ⟨0, p1⟩)
    (Nat.le_add_left _ (E₀ b))
  exact n (fr P ((wd _ P _).1 d1 d2) z)

end UniformPoints2.FieldEmbeddingTransfer2
