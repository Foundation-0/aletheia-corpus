/- Reading edition
Transfers degree and denominator bounds from coordinate families to canonical theta
coordinates, then combines period topology and theta comparisons to establish scheme-level
uniformity consequences.
-/

import P.PureShimura.S.SpanBoundCompositionAndMonotonicity
import P.PureShimura.M.ModularJetAlgebraStatementFramework
import P.PureShimura.M.ModelValuationInterfaceStatements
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

variable (S : Scheme2) (R : ∀ D : Datum2, ℕ → (Vec2 D.n ℝ → Fin (domainComplexDimension D + 1) → ℂ) → MvPolynomial (Fin (domainComplexDimension D + 1)) ℂ → Prop)
theorem uniform_theta_bounds_of_family (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (seq2 : thetaComparisonOfDegreeBounds) (cr : hasBoundedRepresentationData D₀) (al : HasBoundedAnnihilatingPolynomial (S.C D₀)) (h : ∀ n, ∃ (c : ℕ) (r : Datum2 → ℕ → ℕ)
    (z : ∀ D M, Vec2 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X → 3 ≤ X →
    (∃ w, CoordinateRankEmbedding D 3 w (z D 3) ((X + 2) ^ c) ∧ scaledOrbitSet D 3 w ((S.C D).θ 3) (z D 3) ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X →
      ∃ s 𝔇, GaussianRayAgreement D (z D 3) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ R D w s 𝔇) ∧
    ∀ D' ι' M', isIrreducibleDatum D' → AdmissibleExtension D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
      ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic ((X + Real.log N + 2) ^ c) d ∧ ∀ α, AdmissibleExtension D' D α N X → (∀ i k, (α i k).den ∣ N) →
        ∃ j, D'.IsHolomorphicAtIdentity j ∧ ExplicitAbc D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D 3 (reindexRat α y)) (z D' M')) (n : ℕ) :
    ∃ c : ℕ, ∀ D ι (X : ℕ), isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X →
      ∃ (r w : ℕ) (z : Vec2 D.n ℝ → Fin r → ℂ), CoordinateRankEmbedding D 3 w z ((X + 2) ^ c) ∧ scaledOrbitSet D 3 w ((S.C D).θ 3) z ∧
        (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, GaussianRayAgreement D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ R D w s 𝔇) ∧
        ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, AdmissibleExtension D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
          encodedChartWitness ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c) := by
  obtain ⟨c, r, z, h⟩ := h (n + D₀.n)
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ := cr
  obtain ⟨c₀, -⟩ := height_bound_of_offdiag D₀
  have hD0Aux := growthBound_one (D := D₀)
  obtain ⟨w₀, e0, z0, -⟩ := (h D₀ 1 _ s0 (by omega) hD0Aux (by omega)).1
  obtain ⟨ρ, d₀, k, B₀, hRho12, d0, hK6, t0, -⟩ := seq2 D₀ _ _ _ _ _ al e0 z0
  obtain ⟨b, hb⟩ := exists_nat_ge B₀
  generalize (killingMatrix2 D₀.L ℤ).det.natAbs = a at hD0Aux e0
  have hPowBoundL : ∀ (X : ℕ) (L : ℝ), 0 ≤ L → ((k + w₀ + b : ℕ) + 1) * ((X + (a + 3) : ℕ) + L + 2) ^ c ≤
      (X + L + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X L l =>
    le_of_eq_of_le (by push_cast; ring) (succ_mul_add_pow_le_pow (le_add_of_nonneg_left (by positivity)) (a + 3) _ c)
  have hPowBound : ∀ X : ℕ, (k + w₀ + b + 1) * (X + (a + 3) + 2) ^ c ≤ (X + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X => by
    have := hPowBoundL X 0 le_rfl
    rw [add_zero, add_zero] at this
    exact_mod_cast this
  refine ⟨k + w₀ + b + (a + 3 + 1) * c, fun D ι X s l hSize => ?_⟩
  obtain ⟨⟨w, e1, hWitness, ch⟩, h3⟩ := h D ι (X + (a + 3)) s (by omega) (growthBound_mono2 hSize (by omega) (by omega)) (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D₀ 1 3 s0 (growthBound_mono2 hD0Aux (by omega) (by omega)) three_pos dvd_rfl (by omega)
  refine ⟨_, w, _, coordinateRankEmbedding_mono e1 ((Nat.le_mul_of_pos_left _ (by omega)).trans (hPowBound X)), hWitness, fun Ξ q => ?_, w₁ * k, w₂ * w₀,
    le_trans (by nlinarith [Nat.zero_le (w₁ * (w₀ + b + 1)), Nat.zero_le (w₂ * (k + b + 1))])
      ((Nat.mul_le_mul_left _ lw).trans (hPowBound X)), fun N α hAlphaNorm dα hThetaBounds => ?_⟩
  · have relativeMass : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact (ch Ξ q).imp fun _ => .imp fun _ a => ⟨gaussianRayAgreement_mono a.1 ((le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (hPowBoundL X _ relativeMass)), a.2⟩
  obtain ⟨d, d1, -, h3⟩ := h3 N hThetaBounds
  obtain ⟨j, hj, t1, t2⟩ := h3 α (growthBound_mono2 hAlphaNorm le_rfl (by omega)) dα
  have relativeMass := Real.log_natCast_nonneg N
  refine ⟨⟨hAlphaNorm.2.2.1, hAlphaNorm.2.2.2.1⟩, mul_pos p1 hK6, mul_pos p2 z0.1, by positivity,
    fun x => d₀ ^ w₂ * (ρ ^ w₂ * (d * j x ^ w₁)) ^ k, (EntrywiseAnalyticAt.P.holomorphic_iff_chart c₀).2 (((((((EntrywiseAnalyticAt.P.holomorphic_iff_chart c₀).1 hj).pow w₁).const_mul
      d).const_mul _).pow k).const_mul _), fun x q => mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d0.ne'))
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hRho12) (mul_ne_zero d1 (pow_ne_zero _ fun e => ?_)))),
    fun i => mono37 (spanProducts_power_compose (t1 i) t0 hK6 z0.1) (le_trans ?_ (hPowBoundL X _ relativeMass)) fun x _ => ?_⟩
  · obtain ⟨i, n⟩ := Function.ne_iff.1 (coordinateRankEmbedding_ne_zero e0 q)
    have := (le_of_mem_set (t2 i) q).2 (.refl ℂ)
    rw [e, zero_smul, show (RingEquiv.refl ℂ) ∘ (0 : Fin (r D 3) → ℂ) = 0 from rfl, norm_zero, zero_pow p1.ne', mul_zero] at this
    exact mul_ne_zero d1 (pow_ne_zero _ n) (norm_le_zero_iff.1 this)
  · have : (w₂ : ℝ) ≤ ((X + (a + 3) : ℕ) + Real.log N + 2) ^ c := le_trans (by exact_mod_cast le_add_self.trans lw)
      (pow_le_pow_left₀ (a := ((X + (a + 3) : ℕ) : ℝ) + 2) (by positivity) (by linarith) c)
    generalize (((X + (a + 3) : ℕ) : ℝ) + Real.log N + 2) ^ c = T at this
    push_cast
    linarith [mul_le_mul_of_nonneg_left hb w₂.cast_nonneg, mul_le_mul_of_nonneg_right this b.cast_nonneg,
      mul_nonneg (by positivity : (0 : ℝ) ≤ w₀ + 1) (w₂.cast_nonneg.trans this)]
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem scheme_theta_comparison_consequences (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (seq2 : thetaComparisonOfDegreeBounds) (h : ModelValuationsAndHeights.ModelProjectiveEmbeddingBounds S) : Auxiliary56.consequencesOfThetaComparison S := fun D₀ cr al n =>
  (uniform_theta_bounds_of_family S (fun D w s 𝔇 => ∃ β h, Auxiliary56.IsGoodSection D 3 w s 𝔇 β h) height_bound_of_offdiag seq2 cr al (fun n => (h D₀ cr n).imp fun _ => .imp fun _ => .imp
    fun _ h D ι X a b c d => (h D ι X 3 a b c three_pos dvd_rfl d).imp_left (.imp fun _ e => ⟨e.1, e.2.1, fun Ξ q =>
      let ⟨s, 𝔇, β, g, u, v⟩ := e.2.2 Ξ q; ⟨s, 𝔇, u, β, g, v⟩⟩)) n).imp fun _ h D ι X a b c =>
    let ⟨r, w, z, e1, e2, e3, hRest18⟩ := h D ι X a b c
    ⟨r, w, z, e1, e2, fun Ξ q => let ⟨s, 𝔇, u, β, g, v⟩ := e3 Ξ q; ⟨s, 𝔇, β, g, u, v⟩, hRest18⟩

theorem scheme_bounds_of_theta_comparison (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) : ThetaComparisonAssembly S := fun _ seq2 pl h => by
  have hSProp : consequencesOfThetaComparison S := fun D₀ cr al n => (uniform_theta_bounds_of_family S (fun _ _ _ _ => True) height_bound_of_offdiag seq2 cr al (fun n => (h D₀ cr n).imp fun _ => .imp
    fun _ => .imp fun _ h D ι X a b c d => let ⟨⟨w, e1, e2⟩, e3, hRest18⟩ := h D ι X 3 a b c three_pos dvd_rfl d
      ⟨⟨w, e1, e2, fun Ξ q => (e3 Ξ q).imp fun _ => .imp fun _ u => ⟨u, trivial⟩⟩, hRest18⟩) n).imp fun _ h D ι X a b c =>
    let ⟨r, w, z, e1, e2, e3, hRest18⟩ := h D ι X a b c
    ⟨r, w, z, e1, e2, fun Ξ q => (e3 Ξ q).imp fun _ => .imp fun _ u => u.1, hRest18⟩
  refine ⟨hSProp, fun D cr => ?_⟩
  by_cases al : HasBoundedAnnihilatingPolynomial (S.C D)
  swap
  · exact ⟨0, fun y q η _ _ _ p => (al ⟨y, q, η, p⟩).elim⟩
  obtain ⟨c, h⟩ := hSProp D cr al D.n
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ := cr
  obtain ⟨r, w, z, e0, z0, -, w₁, w₂, -, h⟩ := h D 1 _ s0 le_rfl growthBound_one
  obtain ⟨ρ, d, k, B₀, hRho12, d0, hK6, -, t0⟩ := seq2 D _ _ _ _ _ al e0 z0
  obtain ⟨b, hb⟩ := exists_nat_ge B₀
  refine ⟨b + k + k * w₂ + ((killingMatrix2 D.L ℤ).det.natAbs + 3 + 1) * (c + 1), fun y q η α N hNPos p hm hBound => ?_⟩
  have dα := den_dvd_of_smul_mem_integral hBound.1 (intMatrix_denom_iff.1 hBound).2.2.1
  have m := hm.2 y q
  obtain ⟨-, s, s0, hs⟩ := (pl _ _ _ _ _ _ _ _ _ _ (h N α (hom_bound_of_den_dvd (equivariantBasisChanges_of_hom_det hm hBound.2.1) hBound.1 dα) dα hBound.1)).1 y q η hNPos (coordinateRankEmbedding_ne_zero e0 m) p
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq ((s / ρ) ^ k * d) z0.1
  have relativeMass := Real.log_natCast_nonneg N
  refine ⟨(first_index_card_le_two_pow_T _).model.ne _ m, t, ne_zero_pow z0.1.ne' (e.trans_ne (mul_ne_zero (pow_ne_zero _ (div_ne_zero s0 hRho12))
    (Nat.cast_ne_zero.2 d0.ne'))), fun i => isBoundedAlgebraic_root z0.1 (by positivity) ?_⟩
  rw [mul_pow, e, mul_assoc]
  refine W.CramerKernelSpan.mono (isBoundedAlgebraic_mul_of_le (le_of_mem_set (t0 i) m) fun i => by
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hRho12]; exact hs i) (le_trans ?_ (succ_mul_add_pow_le_pow (by linarith) _ _ _))
  generalize (killingMatrix2 D.L ℤ).det.natAbs + 3 = a
  have a0 : (0 : ℝ) ≤ a := a.cast_nonneg
  have u1 : 1 ≤ η + Real.log N + 2 + a := by linarith
  have hPowMono := (pow_le_pow_left₀ (by positivity) (show a + Real.log N + 2 ≤ η + Real.log N + 2 + a by linarith) c).trans
    (pow_le_pow_right₀ u1 c.le_succ)
  have hLeSelfPow := le_self_pow₀ u1 c.succ_ne_zero
  generalize (η + Real.log N + 2 + a) ^ (c + 1) = T at hPowMono hLeSelfPow ⊢
  push_cast
  linarith [mul_le_mul_of_nonneg_left hPowMono k.cast_nonneg, le_mul_of_one_le_right b.cast_nonneg (u1.trans hLeSelfPow),
    mul_le_mul_of_nonneg_left (show η ≤ T by linarith) (by positivity : (0 : ℝ) ≤ k * w₂)]

end PureShimura2.AlgebraicIdempotentExists.Q
