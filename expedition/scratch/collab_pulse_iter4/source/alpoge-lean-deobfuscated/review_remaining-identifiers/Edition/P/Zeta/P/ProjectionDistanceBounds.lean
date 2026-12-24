/- Reading edition
Bounds the distance between a lifted approximant and its stabilizer projection by an
explicit entropy-based error, then specializes it to at most (4T)⁻¹ and to any prescribed
inverse power of T.
-/

module

public import P.Zeta.P.ProductCompatibilityRescaling
public import P.Zeta.C.CoarsenedScalePushforward
public import P.Zeta.P.ProjectedPartitionSumApproximation
public import P.Zeta.S.ShiftedCellGramSmallness
public import P.Zeta.A.AffineRelatedCellsPartitionDistance
public import P.Zeta.C.ConditionalEntropyArithmetic
public import P.ZeroEstimates.M.ModularDigitCarryEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ProductCompatibleRescaling

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem vanishing_weights_comparison_bound (hS : BandApproximantExists) (k c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (s : InfiniteDepthScaling) (g : ExtendedGridPoint) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      ProductCompatibility c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.VanishingWeights s Q a) (B : SampleDomain → ZMod Q) (X : SampleDomain → ZMod q), Uniform2 (pair2 B X) →
        dist (J.Y (shift2 B (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B)
          (stabilizerProj X (J.Y (shift2 B (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B) ⊞₂ partitionValue w.A.toEquivariantModel B) ≤
          2 * ((50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
              20 * entropyScale (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T))) +
            √(2 * (s.T ^ c₁)⁻¹ + 2 * (50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
              20 * entropyScale (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T))) * √(Real.log Q))) := by
  obtain ⟨cK, hcK⟩ := CoarsenedPushforwardFamily.exists_pushforward_combination_family hS k
  obtain ⟨cF, hF⟩ := SelectedCoordinatePairs.gram_shifted_cell_partition_small hS c₁
  refine ⟨cK + cF + 2, ?_⟩
  intro w s g q₀ l L m a q _ hSetEq8 Q _ hQ hLogQBound6 J B X hBX
  obtain ⟨hG', hGPrimeAux, ⟨J', hJ'⟩, Q₂, hQ₂, hQTwoAux, hQTwoSpec, ⟨J₂⟩⟩ :=
    hcK w s g q₀ l L m a q (hSetEq8.mono (by omega)) Q hQ hLogQBound6 J
  haveI := hQ₂
  obtain ⟨hRF, hGBound, hq₀, hQ0LeT, hlLeL, hL, hm, hst, hle, hon, hJoin, hTransfer, -⟩ :=
    hSetEq8.mono (show cF ≤ cK + cF + 2 by omega)
  have hip := hF w s g hRF hGBound q₀ hq₀ hQ0LeT l L hlLeL hL a m hm hst hle hon hJoin q hTransfer Q hQ hLogQBound6 J B X hBX
  obtain ⟨⟨⟨hFirstLe4, -⟩, -⟩, -⟩ := hSetEq8.mono (show 2 ≤ cK + cF + 2 by omega)
  have hT := s.hundred_le_T
  have hTPos4 : 0 < s.T := by linarith
  have hQPos9 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQTwoPos : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hqLeQ : q ≤ Q := by
    have h1 : (q : ℝ) ≤ q * s.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
    exact_mod_cast h1.trans hQ
  have hTauLeInvPow3 : s.τ ≤ (s.T ^ 12)⁻¹ := by
    have h1 : s.e / s.T ≤ (s.T ^ 3)⁻¹ := by
      rw [div_le_iff₀ hTPos4]
      have h3 : s.T ^ 3 = s.T ^ 2 * s.T := by ring
      calc s.e ≤ (s.T ^ 2)⁻¹ := hFirstLe4
        _ = (s.T ^ 3)⁻¹ * s.T := by rw [h3, mul_inv, mul_assoc, inv_mul_cancel₀ hTPos4.ne', mul_one]
    calc s.τ ≤ (s.e / s.T) ^ 4 := s.tauBound2
      _ ≤ ((s.T ^ 3)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg s.tPowInvPos.le hTPos4.le) h1 4
      _ = (s.T ^ 12)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hτ1 : s.τ ≤ 1 := hTauLeInvPow3.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have hQLeQTwo : Q ≤ Q₂ := by
    have : (Q : ℝ) ≤ Q₂ := by nlinarith [s.tauPos]
    exact_mod_cast this
  obtain ⟨D, hNondegD, hIndepDBX⟩ := exists_nondegenerate_indep (ZMod Q₂) hBX.1
  have hIndepBX : Indep B X := (nondegenerate_pair_iff.1 hBX).2.2
  have hNondegB : Uniform2 B := Locality.nondegenerate_fst_of_pair hBX
  have hNondegX : Uniform2 X := Locality.nondegenerate_snd_of_pair hBX
  have hXD : Indep X D := hIndepDBX.symm.mono (Locality.snd_factors_through_pair B X) (Locality.factors_through_self D)
  have hIndepBXD : Indep B (pair2 X D) := (Indep.box_assoc2 hIndepDBX hIndepBX).2.mono (Locality.factors_through_self B) (fun ω ω' h => by
      simp only [pair2, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
  have hNondegBXD : Uniform2 fun ω => (B ω, X ω, D ω) :=
    nondegenerate_pair_iff.2 ⟨hNondegB, nondegenerate_pair_iff.2 ⟨hNondegX, hNondegD, hXD⟩, hIndepBXD⟩
  set V : SampleDomain → ZMod Q := shift2 B (lift2 X) with hVDef
  have hVFactorsBX : determinedBy V (pair2 B X) :=
    Locality.determined_comp (pair2 B X) (fun p : ZMod Q × ZMod q => p.1 + ((p.2.val : ℤ) : ZMod Q))
  have hNondegV : Uniform2 V := Locality.nondegenerate_fst_of_pair (hBX.pair_add_function_of_snd (fun x : ZMod q => ((x.val : ℤ) : ZMod Q)))
  have hIndepVD : Indep V D := hIndepDBX.symm.mono hVFactorsBX (Locality.factors_through_self D)
  set ι : ZMod Q → ZMod Q₂ := fun b => ((b.val : ℕ) : ZMod Q₂) with hι
  set V₃ : SampleDomain → ZMod Q₂ := fun ω => D ω + ι (V ω) with hV₃
  have hVThreeNondeg : Uniform2 V₃ := (Indep.shearMatrix hNondegD hIndepVD.symm (fun v => Equiv.addRight (ι v))).1
  set B'' : SampleDomain → ZMod Q₂ := fun ω => D ω + ι (B ω) with hBPrimeLe
  set V₂ : SampleDomain → ZMod Q₂ := shift2 B'' (lift2 X) with hV₂
  have hNondegVTwo : Uniform2 V₂ := by
    have h := (Indep.shearMatrix hNondegD hIndepDBX
      (fun p : ZMod Q × ZMod q => Equiv.addRight (ι p.1 + ((p.2.val : ℤ) : ZMod Q₂)))).1
    have heq : V₂ = fun ω => (Equiv.addRight (ι (B ω) + (((X ω).val : ℤ) : ZMod Q₂))) (D ω) := by
      funext ω
      simp only [hV₂, hBPrimeLe, shift2, lift2, Equiv.coe_addRight]
      ring
    rw [heq]
    exact h
  have hcast : ∀ n : ℕ, n < Q₂ → ((n : ZMod Q₂)).val = n := fun n hn => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  have hunit := SelectedCoordinatePairs.dist_partition_sums_of_affine_relation w J₂ J' (degreeVec := 1) le_rfl (fun P _ => Nat.coprime_one_left P) hNondegD.1
    (by
      show (Fintype.card (ZMod Q₂) : ℝ) ≤ Real.exp (4 * s.T)
      rw [ZMod.card]
      calc (Q₂ : ℝ) = Real.exp (Real.log Q₂) := (Real.exp_log hQTwoPos).symm
        _ ≤ Real.exp (4 * s.T) := Real.exp_le_exp.2 (by linarith))
    hNondegV hIndepVD (fun d : ZMod Q₂ => ((d.val : ℕ) : ℤ)) hVThreeNondeg (by
      refine (ZeroEstimates.FrameShift.prob_mono10 (B := fun ω => Q₂ - Q ≤ (D ω).val) fun ω h => ?_).trans ?_
      · by_contra hlt
        push_neg at hlt
        apply h
        have hVl : (V ω).val < Q := ZMod.val_lt _
        have hCastVal : (ι (V ω)).val = (V ω).val := hcast _ (by omega)
        have hValAddEq : (D ω + ι (V ω)).val = (D ω).val + (V ω).val := by
          rw [ZMod.val_add_of_lt (by rw [hCastVal]; omega), hCastVal]
        have key : (((D ω + ι (V ω)).val : ℕ) : ℤ) = (((D ω).val : ℕ) : ℤ) + ((1 : ℕ) : ℤ) * (((V ω).val : ℕ) : ℤ) := by
          rw [hValAddEq]; push_cast; ring
        exact key
      · refine (ZeroEstimates.FrameShift.prob_le_val_le hNondegD (Q₂ - Q)).trans ?_
        rw [Nat.sub_sub_self hQLeQTwo]
        show (Q : ℝ) / Q₂ ≤ s.τ / 4
        rw [div_le_div_iff₀ hQTwoPos (by norm_num)]
        linarith)
  rw [hJ'] at hunit
  have hVThreeNeVTwoLe : prob (fun ω => lift2 V₃ ω ≠ lift2 V₂ ω) ≤ (q : ℝ) / Q := by
    refine (ZeroEstimates.FrameShift.prob_mono10 (B := fun ω => Q - q ≤ (B ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      have hXValLtQ : (X ω).val < q := ZMod.val_lt _
      have hx : ((((X ω).val : ℤ) : ZMod Q)).val = (X ω).val := by
        rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hV : (V ω).val = (B ω).val + (X ω).val := by
        show (B ω + (((X ω).val : ℤ) : ZMod Q)).val = _
        rw [ZMod.val_add_of_lt (by rw [hx]; omega), hx]
      have h32 : V₃ ω = V₂ ω := by
        show D ω + ι (V ω) = D ω + ι (B ω) + (((X ω).val : ℤ) : ZMod Q₂)
        simp only [hι, hV, Nat.cast_add, Int.cast_natCast]
        ring
      show (((V₃ ω).val : ℕ) : ℤ) = (((V₂ ω).val : ℕ) : ℤ)
      rw [h32]
    · refine (ZeroEstimates.FrameShift.prob_le_val_le hNondegB (Q - q)).trans ?_
      rw [Nat.sub_sub_self hqLeQ]
  have hSmallBound5 : (q : ℝ) / Q ≤ (s.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ hQPos9]
    have hTLeTPowTen : 0 < s.T ^ 10 := by positivity
    calc (q : ℝ) = (s.T ^ 10)⁻¹ * (q * s.T ^ 10) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ hTLeTPowTen.ne', one_mul]
      _ ≤ (s.T ^ 10)⁻¹ * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hqDivQLeQuarter : (q : ℝ) / Q ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ s.T ^ 10 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    exact hSmallBound5.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h4)
  have hJTwoAux := ZeroEstimates.Setup2.VanishingWeights.dist_le_of_disagreement w J₂ J₂ hVThreeNondeg hNondegVTwo hqDivQLeQuarter hVThreeNeVTwoLe
  have hd : dist (J.Y V ⊞₂ partitionValue w.A.toEquivariantModel D) (J₂.Y V₂ ⊞₂ partitionValue w.A.toEquivariantModel D) ≤
      50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
        20 * entropyScale (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T)) := by
    have h2 : dist (J₂.Y V₃ ⊞₂ partitionValue w.A.toEquivariantModel D) (J₂.Y V₂ ⊞₂ partitionValue w.A.toEquivariantModel D) ≤
        dist (J₂.Y V₃) (J₂.Y V₂) := by
      have := dist_box_eq_of_compatible (J₂.Y V₃) (partitionValue w.A.toEquivariantModel D) (J₂.Y V₂) (partitionValue w.A.toEquivariantModel D)
      simpa using this
    calc dist (J.Y V ⊞₂ partitionValue w.A.toEquivariantModel D) (J₂.Y V₂ ⊞₂ partitionValue w.A.toEquivariantModel D)
        ≤ dist (J.Y V ⊞₂ partitionValue w.A.toEquivariantModel D) (J₂.Y V₃ ⊞₂ partitionValue w.A.toEquivariantModel D) +
          dist (J₂.Y V₃ ⊞₂ partitionValue w.A.toEquivariantModel D) (J₂.Y V₂ ⊞₂ partitionValue w.A.toEquivariantModel D) := dist_triangle _ _ _
      _ ≤ _ := add_le_add (by rw [dist_comm]; exact hunit) (h2.trans hJTwoAux)
  have ha0 : (J.Y V).mean2 = 0 := J.mean V hNondegV
  have hYFixedBX : Invariant2 (pair2 B X) (J.Y V) := Invariant2.mono (J.fix V hNondegV) hVFactorsBX
  have hMeanYTwo : (J₂.Y V₂).mean2 = 0 := J₂.mean V₂ hNondegVTwo
  have hYTwoFixed : Invariant2 (pair2 (fun ω => D ω + ι (B ω)) X) (J₂.Y V₂) :=
    Invariant2.mono (J₂.fix V₂ hNondegVTwo)
      (Locality.determined_comp (pair2 B'' X) (fun p : ZMod Q₂ × ZMod q => p.1 + ((p.2.val : ℤ) : ZMod Q₂)))
  have hMomentEst := (SelectedCoordinatePairs.dist_projected_partition_sum_le w.A hNondegBXD ι ha0 hYFixedBX hMeanYTwo hYTwoFixed hd hip).2.2
  have hH : H B = Real.log Q := by rw [hNondegB.H, ZMod.card]
  rw [hH] at hMomentEst
  exact hMomentEst

theorem proj_dist_le_inv_four_T (hS : BandApproximantExists) :
    ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (s : InfiniteDepthScaling) (g : ExtendedGridPoint) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      ProductCompatibility c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.VanishingWeights s Q a) (B : SampleDomain → ZMod Q) (X : SampleDomain → ZMod q), Uniform2 (pair2 B X) →
        dist (J.Y (shift2 B (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B)
          (stabilizerProj X (J.Y (shift2 B (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B) ⊞₂ partitionValue w.A.toEquivariantModel B) ≤ (4 * s.T)⁻¹ := by
  obtain ⟨c, hc⟩ := vanishing_weights_comparison_bound hS 4 5
  refine ⟨c + 2, ?_⟩
  intro w s g q₀ l L m a q _ hSetEq8 Q _ hQ hLogQBound6 J B X hBX
  refine (hc w s g q₀ l L m a q (hSetEq8.mono (by omega)) Q hQ hLogQBound6 J B X hBX).trans ?_
  obtain ⟨⟨⟨hFirstLe4, -⟩, -⟩, -⟩ := hSetEq8.mono (show 2 ≤ c + 2 by omega)
  have hT := s.hundred_le_T
  have hTPos4 : 0 < s.T := by linarith
  have hQPos9 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hTauLeInvPow3 : s.τ ≤ (s.T ^ 12)⁻¹ := by
    have h1 : s.e / s.T ≤ (s.T ^ 3)⁻¹ := by
      rw [div_le_iff₀ hTPos4]
      have h3 : s.T ^ 3 = s.T ^ 2 * s.T := by ring
      calc s.e ≤ (s.T ^ 2)⁻¹ := hFirstLe4
        _ = (s.T ^ 3)⁻¹ * s.T := by rw [h3, mul_inv, mul_assoc, inv_mul_cancel₀ hTPos4.ne', mul_one]
    calc s.τ ≤ (s.e / s.T) ^ 4 := s.tauBound2
      _ ≤ ((s.T ^ 3)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg s.tPowInvPos.le hTPos4.le) h1 4
      _ = (s.T ^ 12)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hSmallBound5 : (q : ℝ) / Q ≤ (s.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ hQPos9]
    have hTLeTPowTen : 0 < s.T ^ 10 := by positivity
    calc (q : ℝ) = (s.T ^ 10)⁻¹ * (q * s.T ^ 10) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ hTLeTPowTen.ne', one_mul]
      _ ≤ (s.T ^ 10)⁻¹ * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hPrimeParameterBound : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  exact ConditionalEntropyErrorBounds.error_sum_le_inv_four_T hT (by positivity) hSmallBound5 s.tauPos.le hTauLeInvPow3 (by positivity) le_rfl le_rfl
    (Real.log_nonneg hPrimeParameterBound) (by linarith)

theorem proj_dist_le_inv_pow (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (s : InfiniteDepthScaling) (g : ExtendedGridPoint) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      ProductCompatibility c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ c ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.VanishingWeights s Q a) (B : SampleDomain → ZMod Q) (X : SampleDomain → ZMod q), Uniform2 (pair2 B X) →
        dist (J.Y (shift2 B (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B)
          (stabilizerProj X (J.Y (shift2 B (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B) ⊞₂ partitionValue w.A.toEquivariantModel B) ≤ (s.T ^ c₁)⁻¹ := by
  obtain ⟨c, hc⟩ := vanishing_weights_comparison_bound hS (2 * c₁ + 2) (2 * c₁ + 2)
  refine ⟨c + 8 * c₁ + 10, ?_⟩
  intro w s g q₀ l L m a q _ hSetEq8 Q _ hQ hLogQBound6 J B X hBX
  have hT := s.hundred_le_T
  have hTPos4 : 0 < s.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ s.T := by linarith
  have hQPos9 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hqMulTPowLeQ : (q : ℝ) * s.T ^ (8 * c₁ + 10) ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by omega)) (by positivity)) hQ
  have hqMulTTenLeQ : (q : ℝ) * s.T ^ 10 ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by omega)) (by positivity)) hQ
  refine (hc w s g q₀ l L m a q (hSetEq8.mono (by omega)) Q hqMulTTenLeQ hLogQBound6 J B X hBX).trans ?_
  obtain ⟨⟨⟨heC, -⟩, -⟩, -⟩ := hSetEq8.mono (show 8 * c₁ + 10 ≤ c + 8 * c₁ + 10 by omega)
  have hτ : s.τ ≤ (s.T ^ (8 * c₁ + 10))⁻¹ := by
    have he0 := s.tPowInvPos
    have h1 : s.e / s.T ≤ s.e := div_le_self he0.le hOneLeT
    have he1 : s.e ≤ 1 := s.power_bound.trans (by rw [div_le_one hTPos4]; exact hOneLeT)
    have h2 : (s.e / s.T) ^ 4 ≤ s.e / s.T :=
      pow_le_of_le_one (by positivity) (h1.trans he1) (by norm_num)
    exact s.tauBound2.trans (h2.trans (h1.trans heC))
  have hSmallBound5 : (q : ℝ) / Q ≤ (s.T ^ (8 * c₁ + 10))⁻¹ := by
    rw [div_le_iff₀ hQPos9]
    have hTPowPos : 0 < s.T ^ (8 * c₁ + 10) := by positivity
    calc (q : ℝ) = (s.T ^ (8 * c₁ + 10))⁻¹ * (q * s.T ^ (8 * c₁ + 10)) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ hTPowPos.ne', one_mul]
      _ ≤ (s.T ^ (8 * c₁ + 10))⁻¹ * Q := mul_le_mul_of_nonneg_left hqMulTPowLeQ (by positivity)
  have hPrimeParameterBound : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  exact ConditionalEntropyErrorBounds.error_sum_le_inv_pow c₁ hT (by positivity) hSmallBound5 s.tauPos.le hτ (by positivity) le_rfl le_rfl
    (Real.log_nonneg hPrimeParameterBound) (by linarith)

end ZetaTheory.ProductCompatibleRescaling
