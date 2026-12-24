/- Reading edition
Deduces effective periodic coordinate witnesses and theta transport bounds from strong
coordinate witnesses and scaled theta comparisons, then derives stabilizer witnesses and
general theta comparison consequences.
-/

import P.SpecialPoints.E.EffectiveStabilizerBoundFramework
import P.PureShimura.U.UniformThetaComparisonConsequences
import P.PureShimura.R.RapidTowersAndExplicitRelations

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.AlgebraicIdempotentExists.Q
open Matrix Complex PureShimura2.Z.logT
open Transfer4 (Lower2)
open W (reindexRat AdmissibleExtension isIrreducibleDatum IntegralBoundedRelation IsBoundedAlgebraic HasBoundedRepresentative Le ExplicitAbc CoordinateRankEmbedding scaledOrbitSet GaussianRayAgreement domainComplexDimension)
open SubdataAndModularForms (hasBoundedRepresentationData)
open W.BoundedIntegralClosure (bounded_integrality_closure)
open GeometricPointStabilizers (SymplecticGrowth ThetaHeightUnderHeckeBound)
open PureShimura2.ModelValuationsAndHeights.T
variable {D₀ D : Datum2} {S : Scheme2} {n c : ℕ} {r : Datum2 → ℕ → ℕ} {z : ∀ D M, Vec2 D.n ℝ → Fin (r D M) → ℂ}
theorem periodic_witness_of_strong_witness {rank10 : ℕ} (hCore17 : PureShimuraBounds2.ScaleAtLeast65536 rank10) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (s0 : isIrreducibleDatum D₀) (_ : c ≤ rank10) (kl : (killingMatrix2 D₀.L ℤ).det.natAbs ≤ PureShimuraBounds2.A 6 rank10)
    (seq2 : PureShimuraBounds2.EffectiveStabilizerBounds.scaledThetaComparison S D₀ ((PureShimuraBounds2.EffectiveStabilizerBounds.proj2 D₀ + 5) ^ c) rank10 (z D₀ 3)) (h : PureShimuraBounds2.EffectiveStabilizerBounds.strongCoordinateWitness S D₀ (n + D₀.n) c r z) : ∃ c ≤ PureShimuraBounds2.A 30 rank10, PureShimuraBounds2.EffectiveStabilizerBounds.periodicCoordinateWitness S D₀ n c := by
  replace h := fun D ι X a b c d => h D ι X 3 a b c three_pos dvd_rfl d
  obtain ⟨c₀, -⟩ := height_bound_of_offdiag D₀
  have exists_injective_family_of_distinct_fibers := growthBound_one (D := D₀)
  obtain ⟨w₀, e0, z0, -⟩ := (h D₀ 1 _ s0 (by omega) exists_injective_family_of_distinct_fibers (by omega)).1
  obtain ⟨ρ, d₀, k, _, hRho12, d0, -, hK6, t0, -⟩ := seq2 _ e0
  obtain ⟨b, _, hb⟩ : ∃ b ≤ rank10, (rank10 : ℝ) ≤ b := ⟨_, le_rfl, le_rfl⟩
  clear seq2
  generalize (killingMatrix2 D₀.L ℤ).det.natAbs = a at exists_injective_family_of_distinct_fibers e0 kl
  have : w₀ ≤ PureShimuraBounds2.A 9 rank10 := (le_self_add.trans e0.pos.2.2.2.2).trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hCore17 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hCore17 | apply PureShimuraBounds2.Setup6.segmentProfile hCore17 | apply PureShimuraBounds2.Setup6.scale2 hCore17 | apply PureShimuraBounds2.Setup6.toPoint2 hCore17)
  have scale2 : ∀ (X : ℕ) (L : ℝ), 0 ≤ L → ((k + w₀ + b : ℕ) + 1) * ((X + (a + 3) : ℕ) + L + 2) ^ c ≤
      (X + L + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X L l =>
    le_of_eq_of_le (by push_cast; ring) (succ_mul_add_pow_le_pow (le_add_of_nonneg_left (by positivity)) (a + 3) _ c)
  have hPowBound : ∀ X : ℕ, (k + w₀ + b + 1) * (X + (a + 3) + 2) ^ c ≤ (X + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X => by
    have := scale2 X 0 le_rfl
    rw [add_zero, add_zero] at this
    exact_mod_cast this
  refine ⟨k + w₀ + b + (a + 3 + 1) * c, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hCore17 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hCore17 | apply PureShimuraBounds2.Setup6.segmentProfile hCore17 | apply PureShimuraBounds2.Setup6.scale2 hCore17 | apply PureShimuraBounds2.Setup6.toPoint2 hCore17, fun D ι X s l hInput => ?_⟩
  obtain ⟨⟨w, e1, hOneLeZ2, ch⟩, h3⟩ := h D ι (X + (a + 3)) s (by omega) (growthBound_mono2 hInput (by omega) (by omega)) (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D₀ 1 3 s0 (growthBound_mono2 exists_injective_family_of_distinct_fibers (by omega) (by omega)) three_pos dvd_rfl (by omega)
  refine ⟨_, w, _, coordinateRankEmbedding_mono e1 ((Nat.le_mul_of_pos_left _ (by omega)).trans (hPowBound X)), hOneLeZ2, fun Ξ q => ?_, w₁ * k, w₂ * w₀,
    le_trans (by nlinarith [Nat.zero_le (w₁ * (w₀ + b + 1)), Nat.zero_le (w₂ * (k + b + 1))])
      ((Nat.mul_le_mul_left _ lw).trans (hPowBound X)), fun N α hAlphaNorm dα hPos13 => ?_⟩
  · have relativeMass : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact (ch Ξ q).imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ a => ⟨gaussianRayAgreement_mono a.1 ((le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (scale2 X _ relativeMass)), a.2⟩
  obtain ⟨d, d1, -, h3⟩ := h3 N hPos13
  obtain ⟨j, hj, t1, t2⟩ := h3 α (growthBound_mono2 hAlphaNorm le_rfl (by omega)) dα
  have relativeMass := Real.log_natCast_nonneg N
  refine ⟨⟨hAlphaNorm.2.2.1, hAlphaNorm.2.2.2.1⟩, mul_pos p1 hK6, mul_pos p2 z0.1, by positivity,
    fun x => d₀ ^ w₂ * (ρ ^ w₂ * (d * j x ^ w₁)) ^ k, (EntrywiseAnalyticAt.P.holomorphic_iff_chart c₀).2 (((((((EntrywiseAnalyticAt.P.holomorphic_iff_chart c₀).1 hj).pow w₁).const_mul
      d).const_mul _).pow k).const_mul _), fun x q => mul_ne_zero (pow_ne_zero _ d0)
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hRho12) (mul_ne_zero d1 (pow_ne_zero _ fun e => ?_)))),
    fun i => mono37 (spanProducts_power_compose (t1 i) t0 hK6 z0.1) (le_trans ?_ (scale2 X _ relativeMass)) fun x _ => ?_⟩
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
theorem theta_transport_of_strong_witness {rank10 : ℕ} (hCore17 : PureShimuraBounds2.ScaleAtLeast65536 rank10) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (s0 : isIrreducibleDatum D) (_ : c ≤ rank10) (kl : (killingMatrix2 D.L ℤ).det.natAbs ≤ PureShimuraBounds2.A 6 rank10)
    (seq2 : PureShimuraBounds2.EffectiveStabilizerBounds.scaledThetaComparison S D ((PureShimuraBounds2.EffectiveStabilizerBounds.proj2 D + 5) ^ c) rank10 (z D 3)) (h : PureShimuraBounds2.EffectiveStabilizerBounds.strongCoordinateWitness S D (n + D.n) c r z) : ∃ c ≤ PureShimuraBounds2.A 30 rank10, PureShimuraBounds2.EffectiveStabilizerBounds.thetaTransportBound S D c := by
  obtain ⟨c₀, -⟩ := height_bound_of_offdiag D
  have exists_injective_family_of_distinct_fibers := growthBound_one (D := D)
  obtain ⟨⟨w, e0, -⟩, h3⟩ := h D 1 _ 3 s0 (by omega) exists_injective_family_of_distinct_fibers three_pos dvd_rfl (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D 1 3 s0 exists_injective_family_of_distinct_fibers three_pos dvd_rfl (by omega)
  obtain ⟨ρ, d₀, k, _, hRho12, d0, hdBound, hK6, t0⟩ := seq2 w e0
  obtain ⟨-, -, -, w0, relativeMass⟩ := e0.pos
  obtain ⟨ρ₁, e1⟩ := IsAlgClosed.exists_pow_nat_eq (ρ ^ w₂) p1
  have : w ≤ PureShimuraBounds2.A 9 rank10 := (le_self_add.trans relativeMass).trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hCore17 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hCore17 | apply PureShimuraBounds2.Setup6.segmentProfile hCore17 | apply PureShimuraBounds2.Setup6.scale2 hCore17 | apply PureShimuraBounds2.Setup6.toPoint2 hCore17)
  have : w₁ ≤ PureShimuraBounds2.A 9 rank10 := (le_self_add.trans lw).trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hCore17 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hCore17 | apply PureShimuraBounds2.Setup6.segmentProfile hCore17 | apply PureShimuraBounds2.Setup6.scale2 hCore17 | apply PureShimuraBounds2.Setup6.toPoint2 hCore17)
  have : w₂ ≤ PureShimuraBounds2.A 9 rank10 := (le_add_self.trans lw).trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hCore17 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hCore17 | apply PureShimuraBounds2.Setup6.segmentProfile hCore17 | apply PureShimuraBounds2.Setup6.scale2 hCore17 | apply PureShimuraBounds2.Setup6.toPoint2 hCore17)
  have : rank10 ≤ rank10 := le_rfl
  have kw := mul_pos hK6 w0
  refine ⟨(k + w + (w * w₁ + k * w * w₂)) * ((w₁ + w₂ + (w + k * w)) * (w * rank10 + 1)) + (w + w * w₁ * k + k * w * w₂ * w) +
    ((killingMatrix2 D.L ℤ).det.natAbs + 3 + 1) * c, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hCore17 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hCore17 | apply PureShimuraBounds2.Setup6.segmentProfile hCore17 | apply PureShimuraBounds2.Setup6.scale2 hCore17 | apply PureShimuraBounds2.Setup6.toPoint2 hCore17, w, w * w₁ * k, k * w * w₂ * w, w0, by positivity, by positivity,
    le_add_self.trans le_self_add, fun N hPos13 => ?_⟩
  obtain ⟨d, d1, hdSpec, h3⟩ := h3 N hPos13
  have l1 := Real.log_natCast_nonneg N
  have f := succ_mul_add_pow_le_pow (t := Real.log N + 2) (by linarith) ((killingMatrix2 D.L ℤ).det.natAbs + 3) ((k + w + (w * w₁ + k * w * w₂)) *
    ((w₁ + w₂ + (w + k * w)) * (w * rank10 + 1)) + (w + w * w₁ * k + k * w * w₂ * w)) c
  rw [add_assoc _ (Real.log N), add_comm _ (Real.log N + 2)] at hdSpec h3
  have u : 1 ≤ (Real.log N + 2 + ((killingMatrix2 D.L ℤ).det.natAbs + 3 : ℕ)) ^ c := one_le_pow₀ (le_add_of_le_of_nonneg (by linarith) (Nat.cast_nonneg _))
  generalize (Real.log N + 2 + ((killingMatrix2 D.L ℤ).det.natAbs + 3 : ℕ)) ^ c = T at f hdSpec h3 u
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (w * rank10 + 1) * T := ⟨_, rfl⟩
  have hOneLeW : (1 : ℝ) ≤ w := Nat.one_le_cast.2 w0
  have hSectLeMul : (rank10 : ℝ) ≤ w * rank10 := le_mul_of_one_le_left rank10.cast_nonneg hOneLeW
  have hMulLeB : (w * rank10 : ℝ) ≤ B := hB ▸ (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity) u)
  have hTLeB : T ≤ B := hB ▸ le_mul_of_one_le_left (by linarith) (le_add_of_nonneg_left (by positivity))
  have hBNonneg : 0 ≤ B := by linarith
  have hSectLeSum : (rank10 : ℝ) ≤ (w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B := (hSectLeMul.trans hMulLeB).trans (le_add_of_nonneg_of_le (by positivity)
    (le_mul_of_one_le_left hBNonneg (Nat.one_le_cast.2 (by omega))))
  have hOneLeZ2 := W.CramerKernelSpan.mono (W.CramerKernelSpan.pow hdBound w) hMulLeB
  have hMono := W.CramerKernelSpan.mono hdSpec hTLeB
  have hProdBound := W.CramerKernelSpan.mul (W.CramerKernelSpan.pow hOneLeZ2 (w₁ + w₂)) (W.CramerKernelSpan.pow hMono (w + k * w))
  have hMonoSum := W.CramerKernelSpan.mono hdBound hSectLeSum
  replace f := le_trans (a := (k + w : ℕ) * ((w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B) + (w * w₁ + k * w * w₂ : ℕ) *
    ((w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B)) (by
      rw [Nat.cast_add (_ * _) (w + _ + _), add_assoc, add_mul]
      exact le_add_of_le_of_nonneg (le_of_eq (by rw [hB]; push_cast; ring)) (by positivity)) f
  refine ⟨_, mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ d0)) (pow_ne_zero _ d1))) (pow_ne_zero _ d0),
    W.CramerKernelSpan.mono (W.CramerKernelSpan.mul (W.CramerKernelSpan.pow hProdBound _) (W.CramerKernelSpan.pow hMonoSum _)) f, fun α b dα => ?_⟩
  obtain ⟨j, hj, t⟩ := h3 α b dα
  have t1 : ExplicitAbc D.X B (d₀ ^ w) w (k * w) (fun y i => (S.C D).θ 3 (reindexRat α y) i ^ w) fun y => ρ • z D 3 (reindexRat α y) :=
    ⟨fun i => mono37 (section_bound_comp_mapsTo (bounded_integrality_closure _ _ Unit _ _ 0 _ _ _ _ 0 w0 (t0.2 i)).2.2.1 b.2.2.2.1) hMulLeB fun _ _ => (mul_pow _ _ _).symm,
      fun i => mono37 (section_bound_comp_mapsTo (bounded_integrality_closure _ _ Unit _ _ 0 _ _ _ _ 0 w0 (t0.1 i)).2.1 b.2.2.2.1) hMulLeB fun _ _ => by rw [mul_pow, pow_mul]⟩
  have t2 := explicit_relation_smul t1 (σ := fun y => (ρ₁ / ρ * j y) ^ k) (τ := fun y => ρ₁ / ρ * j y) fun _ => (pow_mul _ _ _).symm
  rw [show (fun y => (ρ₁ / ρ * j y) • ρ • z D 3 (reindexRat α y)) = fun y => ρ₁ • j y • z D 3 (reindexRat α y) from funext fun y => by
    rw [smul_smul, smul_smul, mul_right_comm, div_mul_cancel₀ _ hRho12]] at t2
  exact ⟨_, (EntrywiseAnalyticAt.P.holomorphic_iff_chart c₀).2 ((((EntrywiseAnalyticAt.P.holomorphic_iff_chart c₀).1 hj).const_mul (ρ₁ / ρ)).pow k), explicit_relation_mono (explicit_relation_trans (explicit_relation_trans t2
    (explicit_relation_smul (explicit_relation_mono t hTLeB) (σ := fun _ => ρ₁) (τ := fun _ => ρ) fun _ => e1) hOneLeZ2 hMono w0 kw p1 p2) (explicit_relation_mono t0 hSectLeSum) hProdBound hMonoSum
      (mul_pos w0 p1) (mul_pos kw p2) hK6 w0) f⟩
theorem theta_stabilizer_of_transport_bound (h : PureShimuraBounds2.EffectiveStabilizerBounds.thetaTransportBound S D c) : PureShimuraBounds2.EffectiveStabilizerBounds.thetaStabilizerWitness S D (c + (0 + 1) * c) := fun y q η α N hNPos p hm hCond => by
  obtain ⟨e, w, w', e0, w0, -, l, h⟩ := h
  obtain ⟨d, d0, -, h⟩ := h N hCond.1
  have dα := den_dvd_of_smul_mem_integral hCond.1 (intMatrix_denom_iff.1 hCond).2.2.1
  obtain ⟨j, -, t⟩ := h α (hom_bound_of_den_dvd (equivariantBasisChanges_of_hom_det hm hCond.2.1) hCond.1 dα) dα
  have relativeMass := Real.log_natCast_nonneg N
  obtain ⟨n0, s, s0, hs⟩ := uniform_basis_bound_of_explicit t d0 w0 (by positivity) q p
  obtain ⟨τ, a⟩ := IsAlgClosed.exists_pow_nat_eq (s * j y) e0
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 n0
  refine ⟨(first_index_card_le_two_pow_T _).model.ne _ (hm.2 y q), τ, ne_zero_pow e0.ne' (a.trans_ne (mul_ne_zero s0 (left_ne_zero_of_mul n1))), fun i =>
    isBoundedAlgebraic_root e0 (by positivity) ?_⟩
  rw [mul_pow, a, mul_assoc]
  refine W.CramerKernelSpan.mono (hs i) (le_trans ?_ (succ_mul_add_pow_le_pow (by linarith) 0 c c))
  rw [Nat.cast_zero, add_zero, add_one_mul, add_comm]
  exact add_le_add (mul_le_mul (Nat.cast_le.2 (by omega)) (le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))) hNPos
    c.cast_nonneg) (pow_le_pow_left₀ (by linarith) (by linarith) c)
theorem _root_.PureShimuraBounds2.EffectiveStabilizerBounds.hSubstEval (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (S : Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.consequencesOfThetaComparison S := by
  rintro D n rank10 ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ hCore17 sz ⟨c, l, r, z, h, seq2⟩
  have k := theta_transport_of_strong_witness hCore17 height_bound_of_offdiag s0 l (PureShimuraBounds2.Setup6.killing_det_le_ack hCore17 sz) seq2 h
  exact ⟨periodic_witness_of_strong_witness hCore17 height_bound_of_offdiag s0 l (PureShimuraBounds2.Setup6.killing_det_le_ack hCore17 sz) seq2 h, k, k.elim fun c ⟨_, a⟩ => ⟨_, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hCore17 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hCore17 | apply PureShimuraBounds2.Setup6.segmentProfile hCore17 | apply PureShimuraBounds2.Setup6.scale2 hCore17 | apply PureShimuraBounds2.Setup6.toPoint2 hCore17, theta_stabilizer_of_transport_bound a⟩⟩
end PureShimura2.AlgebraicIdempotentExists.Q
