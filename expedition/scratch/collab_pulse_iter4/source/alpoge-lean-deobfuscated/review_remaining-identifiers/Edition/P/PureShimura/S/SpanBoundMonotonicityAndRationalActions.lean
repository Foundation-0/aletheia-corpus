/- Reading edition
Collects monotonicity of span and size bounds in their budget parameters, compatibility of
rational reindexing with matrix products, and agreement of the integral general linear
action with its rational matrix form.
-/

import P.PureShimura.N.NonarchimedeanLiouvilleBounds
import P.PureShimura.A.ApproxClosureCongruenceLemmas
import P.PureShimura.B.BoundedIntegralityClosureProperties
import P.PureShimura.C.CramerKernelSpanAndIntegralBounds
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Auxiliary56.BoundMonotonicityAndRationalAction
open Matrix Complex Asymptotics PureShimura2.Z.logT PureShimura2.AlgebraicIdempotentExists PureShimura2.AlgebraicIdempotentExists.Q
open Transfer4 (RulePiece queryKey ForwardStep)
open W (reindexRat HasBoundedRepresentative IntegralBoundedRelation CoordinateRankEmbedding GaussianRayAgreement)
open E (ComplexSubfield)
variable {D : Datum2} {κ : Type} [Fintype κ] {B B' : ℝ} {p E N : ℕ}
theorem spanProductsNonzero_mono2 {A κ : Type} [Fintype κ] {X : Set A} {B B' k a a'} {b : A → κ → ℂ} (h : IntegralBoundedRelation X B k a b) (l : B ≤ B')
    (e : ∀ y ∈ X, a' y = a y) : IntegralBoundedRelation X B' k a' b := h.imp fun _ q => ⟨q.1, q.2.1, fun y m => e y m ▸ q.2.2.1 y m, fun σ x t z =>
  (q.2.2.2 σ x t z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 l) (by positivity))⟩
theorem uniformBasisDegreeBound_mono2 {z : κ → ℂ} (h : HasBoundedRepresentative B z) (l : B ≤ B') : HasBoundedRepresentative B' z := h.imp_right (.imp fun _ a => ⟨a.1, fun i => W.CramerKernelSpan.mono (a.2 i) l⟩)
theorem ne_zero_of_coordinateRankEmbedding {r M w Δ : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} (h : CoordinateRankEmbedding D M w z Δ) {x} (q : x ∈ D.X) : z x ≠ 0 :=
  (h.exists_uniform_bound8 x q).elim fun a h e => h.1 (by rw [e, dotProduct_zero])
theorem gaussianRayAgreement_mono {z : Vec2 D.n ℝ → κ → ℂ} {Ξ s 𝔇} (h : GaussianRayAgreement D z Ξ B s 𝔇) (l : B ≤ B') : GaussianRayAgreement D z Ξ B' s 𝔇 :=
  ⟨h.1.imp fun _ a => ⟨fun i j => (a.1 i j).trans (Real.exp_le_exp.2 l), a.2⟩, h.2.1.imp fun _ a => ⟨a.1, W.CramerKernelSpan.mono a.2.1 l,
    fun i => spanProductsNonzero_mono2 (a.2.2 i) l fun _ _ => rfl⟩, h.2.2.1.trans l, h.2.2.2.1, fun μ => W.CramerKernelSpan.mono (h.2.2.2.2.1 μ) l, h.2.2.2.2.2⟩
theorem add_one_le_pow_of_two_le {t : ℝ} (h : 2 ≤ t) (a : ℕ) : (a : ℝ) + 1 ≤ t ^ a := by
  linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
theorem reindexRat_mul {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : Vec2 c ℝ) :
    reindexRat (α * β) y = reindexRat α (reindexRat β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem reindexRat_eq_arithmeticAction2 (γ : IntGL D.n) (y : Vec2 D.n ℝ) : reindexRat (queryKey γ.1) y = act2 γ y := actOn_intCast_eq_arithmeticAction γ y
theorem castMatrix_mul4 {n : ℕ} (γ δ : IntGL n) : queryKey (γ * δ).1 = queryKey γ.1 * queryKey δ.1 := map_mul (height_mul2 n) _ _
theorem castMatrix_inv_mul_self {n : ℕ} (γ : IntGL n) : queryKey γ⁻¹.1 * queryKey γ.1 = 1 := mul_eq_one_comm.1 (evalPolynomial_mul_inv γ)
theorem pos_of_forwardStep {C : D.ThetaFamilyData} {v : RulePiece p} {x y} (h : ForwardStep C v E N x y) : 0 < E :=
  let ⟨_, j, _, l, _⟩ := h 0 0 0 ⟨(EntrywiseAnalyticAt.P.relMatrix D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  (pow_pos v.hp.1.pos j).trans_le l
theorem uniformBasisDegreeBound_of_integralSize {C : D.ThetaFamilyData} {k : ComplexSubfield} {y η} (m : y ∈ D.X) (h : C.HasIntegralHeightBound k y η) : HasBoundedRepresentative η (C.θ 3 y) :=
  ⟨(first_index_card_le_two_pow_T C).model.ne y m, h.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩
open MvPolynomial in
theorem gaussianRayAgreement_bounds {r : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} {Ξ B s 𝔇} (h : GaussianRayAgreement D z Ξ B s 𝔇) : (∀ i, IntegralBoundedRelation D.X (B + 2 * r) 1 (s · i) z) ∧
    ∀ y ∈ D.X, ∀ η, HasBoundedRepresentative η (z y) → HasBoundedRepresentative (B + 2 * r + η) (s y) := by
  obtain ⟨⟨A, a, e⟩, ⟨d, d0, -, b⟩, -⟩ := h
  have k : ∀ i, IntegralBoundedRelation D.X (B + 2 * r) 1 (s · i) z := fun i => W.estimates6.isDomain_of_prime_regular _ _ (r * Real.exp B) 1 1 _ _ {()} (fun _ => 0)
    (fun _ => -∑ j, C (A i j : ℂ) * X j) (fun _ _ => one_pos) (fun _ _ => ⟨(IsHomogeneous.sum _ _ _ fun _ _ =>
      isHomogeneous_C_mul_X _ _).neg, neg_mem (sum_mem fun j _ => mul_mem (W.estimates6.C_mem_integralPolys (isIntegral_intCast _)) (W.estimates6.X_mem j))⟩)
    (fun y _ => by simp [e y, mulVec, dotProduct]) (by positivity) (fun σ x _ _ => by
      simp only [map_neg, norm_neg, map_sum, map_mul, map_intCast, eval₂Hom_X', Nat.sub_zero, pow_one]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Real.exp B * ‖x‖) fun j _ => ?_).trans_eq (by
        rw [Finset.card_fin, nsmul_eq_mul, mul_assoc]))
      rw [norm_mul, norm_intCast]
      exact mul_le_mul (a i j) (norm_le_pi_norm x j) (norm_nonneg _) (Real.exp_pos _).le) (by
      rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, ← mul_assoc, Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
  refine ⟨k, fun y m η ⟨n, t, t0, q⟩ => ⟨fun o => n (_root_.funext fun i => ?_), t, t0, fun i => by
    simpa only [pow_one, Nat.cast_one, one_mul] using isBoundedAlgebraic_mul_of_le (le_of_mem_set (k i) m) q⟩⟩
  have := (le_of_mem_set (b i) m).2 (.refl ℂ)
  rw [o, show (RingEquiv.refl ℂ) ∘ (0 : Fin (complexDimension2 D.L D.y₀ + 1) → ℂ) = 0 from rfl, norm_zero, pow_one, mul_zero] at this
  exact (mul_eq_zero.1 (norm_le_zero_iff.1 this)).resolve_left d0

end PureShimura2.Auxiliary56.BoundMonotonicityAndRationalAction
