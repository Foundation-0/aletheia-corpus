/- Reading edition
Shows how bounded spanning-product data composes under powers and scalars, and that ray
agreement and Hom bounds are monotone. It also gives elementary exponential estimates like
a + 1 ≤ tᵃ for t ≥ 2.
-/

import P.PureShimura.A.ApproxClosureCongruenceLemmas
import P.PureShimura.E.EquivariantPullbackAndIntegralBounds
set_option autoImplicit false
noncomputable section

namespace PureShimura2.AlgebraicIdempotentExists.Q
open Matrix Complex PureShimura2.Z.logT
open Transfer4 (Lower2)
open W (reindexRat AdmissibleExtension isIrreducibleDatum IntegralBoundedRelation IsBoundedAlgebraic HasBoundedRepresentative Le ExplicitAbc CoordinateRankEmbedding scaledOrbitSet GaussianRayAgreement domainComplexDimension)
open SubdataAndModularForms (hasBoundedRepresentationData)
open W.BoundedIntegralClosure (bounded_integrality_closure)
open GeometricPointStabilizers (SymplecticGrowth ThetaHeightUnderHeckeBound)
variable {D₀ D : Datum2} {κ κ' : Type} [Fintype κ] [Fintype κ'] {B B' : ℝ}

theorem spanProducts_power_compose {A : Type} {X : Set A} {w w₀ k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} {c : A → κ' → ℂ} {d ρ : ℂ} (h : IntegralBoundedRelation X B w a b)
    (h' : ∀ i, IntegralBoundedRelation X B' w₀ (fun x => d * (ρ • b x) i ^ k) c) (hK6 : 0 < k) (w0 : 0 < w₀) :
    IntegralBoundedRelation X (k * B + w * B') (w * w₀) (fun x => d ^ w * (ρ ^ w * a x) ^ k) c :=
  (bounded_integrality_closure _ _ _ _ _ B' _ _ _ _ c w0 ((bounded_integrality_closure _ _ κ _ _ 0 _ _ _ _ 0 hK6 (bounded_integrality_closure _ _ κ _ _ 0 _ _ _ _ 0 hK6
    ((bounded_integrality_closure _ _ κ _ _ 0 _ _ _ _ 0 hK6 h).2.2.2.2 fun _ => ρ)).2.1).2.2.2.2 fun _ => d)).1 h'
theorem uniformBasisDegreeBound_mono {z : κ → ℂ} (h : HasBoundedRepresentative B z) (l : B ≤ B') : HasBoundedRepresentative B' z := h.imp_right (.imp fun _ a => ⟨a.1, fun i => W.CramerKernelSpan.mono (a.2 i) l⟩)
theorem coordinateRankEmbedding_ne_zero {r M w Δ : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} (h : CoordinateRankEmbedding D M w z Δ) {x} (q : x ∈ D.X) : z x ≠ 0 :=
  (h.exists_uniform_bound8 x q).elim fun a h e => h.1 (by rw [e, dotProduct_zero])
theorem coordinateRankEmbedding_mono {r M w Δ Δ' : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} (h : CoordinateRankEmbedding D M w z Δ) (l : Δ ≤ Δ') : CoordinateRankEmbedding D M w z Δ' :=
  ⟨⟨h.pos.1, h.pos.2.1, h.pos.2.2.1, h.pos.2.2.2.1, h.pos.2.2.2.2.trans l⟩, h.coordForm, h.sep, h.theta_tangent_eq_zero_of_proportional, h.int, fun M' k n f a b c =>
    (h.dim M' k n f a b c).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)), h.boundedCoannihilator, h.exists_uniform_bound8, h.modular_form_division_statement⟩
theorem gaussianRayAgreement_mono {z : Vec2 D.n ℝ → κ → ℂ} {Ξ s 𝔇} (h : GaussianRayAgreement D z Ξ B s 𝔇) (l : B ≤ B') : GaussianRayAgreement D z Ξ B' s 𝔇 :=
  ⟨h.1.imp fun _ a => ⟨fun i j => (a.1 i j).trans (Real.exp_le_exp.2 l), a.2⟩, h.2.1.imp fun _ a => ⟨a.1, W.CramerKernelSpan.mono a.2.1 l,
    fun i => mono37 (a.2.2 i) l fun _ _ => rfl⟩, h.2.2.1.trans l, h.2.2.2.1, fun μ => W.CramerKernelSpan.mono (h.2.2.2.2.1 μ) l, h.2.2.2.2.2⟩
theorem growthBound_mono2 {α : SymplecticGrowth D₀ D} {N N' X X' : ℕ} (h : AdmissibleExtension D₀ D α N X) (l : N ≤ N') (l' : X ≤ X') : AdmissibleExtension D₀ D α N' X' :=
  ⟨h.1.imp fun _ a => ⟨a.1, a.2.1.trans l, a.2.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Int.ofNat_le.2 l'), h.2.2.2.2.2⟩
theorem hom_bound_of_den_dvd {α : SquareMatrix D.n ℚ} {N : ℕ} (h : D.EquivariantBasisChanges D α) (p : 0 < N) (d : ∀ i j, (α i j).den ∣ N) :
    AdmissibleExtension D D α N ((killingMatrix2 D.L ℤ).det.natAbs + 3) := ⟨⟨N, p, le_rfl, d⟩, h.1, h.2.2.1, h.2.2.2, by push_cast; omega, fun v _ =>
  Submodule.subset_span ⟨1, α⁻¹ *ᵥ v, fun _ => (one_mul _).trans (mul_one _).symm, by
    rw [one_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_of_basisChange h), one_mulVec]⟩⟩
theorem growthBound_one : AdmissibleExtension D D 1 ((killingMatrix2 D.L ℤ).det.natAbs + 3) ((killingMatrix2 D.L ℤ).det.natAbs + 3) :=
  hom_bound_of_den_dvd basisChange_one (by omega) (den_dvd_of_smul_mem_integral (by omega) (nsmul_mem (one_mem _) _))
theorem nat_add_one_le_pow {t : ℝ} (h : 2 ≤ t) (a : ℕ) : (a : ℝ) + 1 ≤ t ^ a := by
  linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
theorem succ_mul_add_pow_le_pow {t : ℝ} (h : 2 ≤ t) (a b c : ℕ) : (b + 1) * (t + a) ^ c ≤ t ^ (b + (a + 1) * c) := by
  rw [pow_add, pow_mul]
  refine mul_le_mul (nat_add_one_le_pow h b) (pow_le_pow_left₀ (by positivity) ?_ c) (by positivity) (by positivity)
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right (nat_add_one_le_pow h a) (show 0 ≤ t by linarith), le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t by linarith)]

end PureShimura2.AlgebraicIdempotentExists.Q
