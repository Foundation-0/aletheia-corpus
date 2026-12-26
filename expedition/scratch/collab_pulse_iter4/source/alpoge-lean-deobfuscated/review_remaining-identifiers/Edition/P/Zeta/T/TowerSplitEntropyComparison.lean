/- Reading edition
Bounds the partition distance between each tower coordinate and its split pair using
conditional entropy, then deduces a Busemann lower comparison between the profile tower
and its split box sum.
-/

module

public import P.Zeta.D.DescentStepConeElements
public import P.Zeta.D.DescentStepMomentAndNormBounds
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.E.EquivariantKernelNormBounds
public import P.Auxiliary.V.ValuationPairingPrimeSums

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStepComparison
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace TowerSplitApprox

theorem eq_of_mod_and_div_eq {D : Type} [Fintype D] [DecidableEq D] {P M N : ℕ} [NeZero N] (hN : N = P * M)
    {x y : ResidueVector D N} (h1 : Local2.ModularCascade.castMod P x = Local2.ModularCascade.castMod P y)
    (h2 : Local2.ModularCascade.divValMap P M x = Local2.ModularCascade.divValMap P M y) : x = y := by
  funext c
  have e1 := congrFun h1 c
  have e2 := congrFun h2 c
  simp only [Local2.ModularCascade.castMod, Local2.ModularCascade.divValMap] at e1 e2
  rw [ZMod.natCast_eq_natCast_iff'] at e1 e2
  have hNPos2 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hP : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · rw [h, zero_mul] at hN; omega
    · exact h
  have hx : (x c).val < M * P := by rw [mul_comm, ← hN]; exact (x c).val_lt
  have hy : (y c).val < M * P := by rw [mul_comm, ← hN]; exact (y c).val_lt
  have qx : (x c).val / P < M := (Nat.div_lt_iff_lt_mul hP).2 hx
  have hDivLtM : (y c).val / P < M := (Nat.div_lt_iff_lt_mul hP).2 hy
  rw [Nat.mod_eq_of_lt qx, Nat.mod_eq_of_lt hDivLtM] at e2
  apply ZMod.val_injective
  rw [← Nat.div_add_mod (x c).val P, ← Nat.div_add_mod (y c).val P, e1, e2]

theorem partition_element_eq_of_same_fibers (E : ZeroDensityData2 L) {Γ Δ : Type} (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : partitionValue E.w.W Z = partitionValue E.w.W Z' := by
  unfold partitionValue
  congr 2
  exact Setoid.ext fun ω ω' => h ω ω'

theorem dist_finsetBoxSum_le_sum {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

theorem dist_partition_split_le_entropy (E : ZeroDensityData2 L) {S : Local2.ModularCascade.ScaleConditions}
    (X : Local2.ModularCascade.Construction3 S E.w.D) {j : ℕ} (hj : j < S.r) {τ T : ℝ}
    (hτ : 2 * (Fintype.card E.w.D : ℝ) * S.Ω / S.N (j + 1) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log (Fintype.card (ResidueVector E.w.D S.P × ResidueVector E.w.D (S.carryModulus j))) ≤ T) :
    dist (partitionValue E.w.W (X.X' j)) (partitionValue E.w.W fun ω => (X.δ j ω, X.H j ω)) ≤ 2 * ZeroEstimates.entropyScale τ T := by
  have hsplit : partitionValue E.w.W (X.X' j) =
      partitionValue E.w.W fun ω => (X.δ j ω, Local2.ModularCascade.divValMap S.P (S.carryModulus j) (X.X' j ω)) := by
    apply partition_element_eq_of_same_fibers E
    intro ω ω'
    beta_reduce
    rw [← X.castMod_XPrime_eq_delta j ω, ← X.castMod_XPrime_eq_delta j ω']
    constructor
    · intro e
      rw [e]
    · intro e
      exact eq_of_mod_and_div_eq (S.N_eq_P_mul_quot j) (Prod.mk.inj e).1 (Prod.mk.inj e).2
  have hLocXPrime : Loc (X.X' j) := by
    refine (X.nondegenerate_prefix_suffix (j + 1) (by omega)).1.of_determined ?_
    intro ω ω' e
    have h := congrArg (fun t => t.1 ⟨j, by omega⟩) e
    simpa using h
  have hLocDeltaPair : Loc fun ω => (X.δ j ω, Local2.ModularCascade.divValMap S.P (S.carryModulus j) (X.X' j ω)) := by
    refine hLocXPrime.of_determined ?_
    intro ω ω' e
    beta_reduce
    rw [← X.castMod_XPrime_eq_delta j ω, ← X.castMod_XPrime_eq_delta j ω', e]
  have hLocPair5 : Loc fun ω => (X.V ω, X.A ω) := by
    refine X.exists_uniform_multiplier_of_lifts.1.of_determined ?_
    intro ω ω' e
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.2.1, e.2.2.1⟩
  have hLocH : Loc (X.H j) := by
    refine (hLocPair5.of_determined X.H_determinedBy_V_A).of_determined ?_
    intro ω ω' e
    exact congrFun e ⟨j, hj⟩
  have hLocDelta : Loc (X.δ j) := by
    refine hLocXPrime.of_determined ?_
    intro ω ω' e
    rw [← X.castMod_XPrime_eq_delta j ω, ← X.castMod_XPrime_eq_delta j ω', e]
  have hLocDeltaH : Loc fun ω => (X.δ j ω, X.H j ω) := hLocDelta.pair2 hLocH
  have hpr : prob (fun ω => (X.δ j ω, Local2.ModularCascade.divValMap S.P (S.carryModulus j) (X.X' j ω)) ≠
      (X.δ j ω, X.H j ω)) ≤ τ := by
    have he : (fun ω => (X.δ j ω, Local2.ModularCascade.divValMap S.P (S.carryModulus j) (X.X' j ω)) ≠
        (X.δ j ω, X.H j ω)) = fun ω => Local2.ModularCascade.divValMap S.P (S.carryModulus j) (X.X' j ω) ≠ X.H j ω := by
      funext ω
      simp only [ne_eq, Prod.mk.injEq, true_and]
    rw [he]
    exact (X.prob_castDiv_XPrime_ne_H_le j hj).trans hτ
  rw [hsplit]
  exact partition_dist_le_of_disagreement E.w.W hLocDeltaPair hLocDeltaH hpr hτ2 hT

end TowerSplitApprox

open TowerSplitApprox in
theorem conditionalEntropy_le_error_bound (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      E.S.b F.B (E.S.nu2 F.profileTower) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu2 (splitProfileTower F)) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := DescentStep2.StepOrthogonality.step_moment_norm_gram_bounds (L := L)
  refine ⟨0, c₀ + 10 * k + 51, ?_⟩
  intro E hE F _
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.betaPos
  have hB : norm2 F.B ≤ E.Z := (hc₀ E (hE.mono (by omega)) F).2.1
  have hHundredLeT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hcR : 1 ≤ E.depth6 := le_trans (by omega) hE.1
  have hTPowLeBeta2 : E.sc.T ^ E.depth6 ≤ E.g.β := E.width_params_exist.1.2.2.2.1
  have hBetaTPowLeLo : (E.g.β * E.sc.T) ^ E.depth6 ≤ E.sc.lo := E.width_params_exist.1.2.2.2.2.1
  have hOneLeBeta : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) hTPowLeBeta2
  have hTLeBetaT : E.sc.T ≤ E.g.β * E.sc.T := by nlinarith
  have hlo : E.Z ^ (c₀ + 10 * k + 51) ≤ E.sc.lo :=
    calc E.Z ^ (c₀ + 10 * k + 51) ≤ E.sc.T := hE.2.1
      _ ≤ E.g.β * E.sc.T := hTLeBetaT
      _ ≤ (E.g.β * E.sc.T) ^ E.depth6 := le_self_pow₀ (by nlinarith) (by omega)
      _ ≤ E.sc.lo := hBetaTPowLeLo
  have hLoSqLeUpsilon : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    unfold ZeroDensityData2.Υ ZeroDensityData2.P
    push_cast
    exact E.hLoLower
  have hZPowLeUpsilonSq : 2 * E.Z * (E.Z ^ (k + 5)) ^ 40 ≤ (E.Υ : ℝ) ^ 2 :=
    calc 2 * E.Z * (E.Z ^ (k + 5)) ^ 40 ≤ E.Z * E.Z * (E.Z ^ (k + 5)) ^ 40 := by
          gcongr; linarith
      _ = E.Z ^ (40 * k + 202) := by ring
      _ ≤ E.Z ^ (4 * (c₀ + 10 * k + 51)) := pow_le_pow_right₀ hOneLeZ (by omega)
      _ = ((E.Z ^ (c₀ + 10 * k + 51)) ^ 2) ^ 2 := by ring
      _ ≤ (E.sc.lo ^ 2) ^ 2 := by gcongr
      _ ≤ (E.Υ : ℝ) ^ 2 := by gcongr
  have hFiveLeP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.primeBound
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    exact le_trans (h2.le.trans h3) E.pow_le
  have hCardMulLogPLeLogZ : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have hLogZLeZ : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos hZPos).trans (by linarith)
  have hLogPNonneg : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by linarith)
  have hHundredLeZPow : (100 : ℝ) ≤ E.Z ^ (k + 5) := hHundredLeZ.trans (le_self_pow₀ hOneLeZ (by omega))
  have hτ2 : ((E.Z ^ (k + 5)) ^ 40)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (hHundredLeZPow.trans (le_self_pow₀ (by linarith) (by norm_num))))
  have hEntropyErrorBound : ZeroEstimates.entropyScale ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) ≤ 2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹ :=
    ZeroEstimates.Field.Quantitative2.WeightEstimates2.conditional_entropy_error_le_inv_pow hHundredLeZPow (by positivity) le_rfl
  have hd : ∀ j : Fin F.S.r, dist (partitionValue E.w.W (F.X.X' j)) (partitionValue E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)) ≤
      2 * ZeroEstimates.entropyScale ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) := by
    intro j
    have hJLtR : (j : ℕ) < F.r := F.r_eq ▸ j.2
    refine dist_partition_split_le_entropy E F.X j.2 ?_ hτ2 ?_
    · have hN : F.S.Ω * E.Υ ^ 2 ≤ F.S.N ((j : ℕ) + 1) := by
        have a3 : F.S.N F.r ≤ F.S.N ((j : ℕ) + 1) := by
          rw [← F.r_eq]
          unfold Local2.ModularCascade.ScaleConditions.N
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne _))
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
        calc F.S.Ω * E.Υ ^ 2 = E.Υ * (E.Υ * F.S.Ω) := by ring
          _ ≤ E.Υ * F.S.sizeBound3 := Nat.mul_le_mul_left _ F.hUpsilonOmegaLe
          _ ≤ F.S.N F.r := F.hUpsilonMulLeN
          _ ≤ F.S.N ((j : ℕ) + 1) := a3
      have hN' : (F.S.Ω : ℝ) * (E.Υ : ℝ) ^ 2 ≤ F.S.N ((j : ℕ) + 1) := by exact_mod_cast hN
      have hNPos : (0 : ℝ) < F.S.N ((j : ℕ) + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hZPowNeZero : ((E.Z ^ (k + 5)) ^ 40) ≠ 0 := by positivity
      rw [div_le_iff₀ hNPos]
      calc 2 * (Fintype.card E.w.D : ℝ) * F.S.Ω ≤ 2 * E.Z * F.S.Ω := by gcongr
        _ = ((E.Z ^ (k + 5)) ^ 40)⁻¹ * (F.S.Ω * (2 * E.Z * (E.Z ^ (k + 5)) ^ 40)) := by
          field_simp
        _ ≤ ((E.Z ^ (k + 5)) ^ 40)⁻¹ * (F.S.Ω * (E.Υ : ℝ) ^ 2) := by gcongr
        _ ≤ ((E.Z ^ (k + 5)) ^ 40)⁻¹ * F.S.N ((j : ℕ) + 1) := by gcongr
    · have hcard : Fintype.card (ResidueVector E.w.D F.S.P × ResidueVector E.w.D (F.S.carryModulus j)) =
          F.S.N j ^ Fintype.card E.w.D := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card,
          F.S.N_eq_P_mul_quot j, mul_pow]
      have hNLeTop : F.S.N j ≤ E.top := by
        rcases (F.side j hJLtR.le).2.2 with h | h
        · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
        · exact h.le
      have hNPos : (0 : ℝ) < F.S.N j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hLogNBound : Real.log (F.S.N j : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
        calc Real.log (F.S.N j : ℝ) ≤ Real.log (E.top : ℝ) :=
              Real.log_le_log hNPos (by exact_mod_cast hNLeTop)
          _ = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
              unfold ZeroDensityData2.top
              push_cast
              rw [Real.log_pow]
      have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      rw [hcard]
      push_cast
      rw [Real.log_pow]
      calc (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j : ℝ)
          ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ)) :=
            mul_le_mul_of_nonneg_left hLogNBound (Nat.cast_nonneg _)
        _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
        _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
            mul_le_mul hceil hCardMulLogPLeLogZ (mul_nonneg (Nat.cast_nonneg _) hLogPNonneg) (by positivity)
        _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul_of_nonneg_left hLogZLeZ (by positivity)
        _ ≤ (E.Z ^ 5 + E.Z ^ 5) * E.Z := by gcongr; exact one_le_pow₀ hOneLeZ
        _ = 2 * E.Z ^ 6 := by ring
        _ ≤ E.Z * E.Z ^ 6 := by gcongr; linarith
        _ = E.Z ^ 7 := by ring
        _ ≤ E.Z ^ ((k + 5) * 20) := pow_le_pow_right₀ hOneLeZ (by omega)
        _ = (E.Z ^ (k + 5)) ^ 20 := pow_mul _ _ _
  have hσ : ∀ j : Fin F.S.r, ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
    intro j
    rw [Real.coe_toNNReal']
    exact max_le (F.sigma_le j) (mul_pos hβ hZPos).le
  have hTwiceErrorNonneg : 0 ≤ 2 * ZeroEstimates.entropyScale ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hD1 : dist F.profileTower (splitProfileTower F) ≤ ∑ j : Fin F.S.r,
      ((F.σ j).toNNReal : ℝ) * (2 * ZeroEstimates.entropyScale ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20)) := by
    unfold DescentStepData.profileTower splitProfileTower
    refine (dist_finsetBoxSum_le_sum _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left (hd j) (NNReal.coe_nonneg _)
  have hWeightedErrorSumBound : ∑ j : Fin F.S.r,
      ((F.σ j).toNNReal : ℝ) * (2 * ZeroEstimates.entropyScale ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20)) ≤
      ∑ _j : Fin F.S.r, E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)) :=
    Finset.sum_le_sum fun j _ => mul_le_mul (hσ j) (by linarith) hTwiceErrorNonneg (mul_pos hβ hZPos).le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hWeightedErrorSumBound
  have hr : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]
    exact le_trans (by exact_mod_cast F.r_le) F.hMPrimeLeZ
  have hx0 : 0 ≤ E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)) := by
    have : 0 ≤ ((E.Z ^ (k + 5)) ^ 10)⁻¹ := by positivity
    have := (mul_pos hβ hZPos).le
    positivity
  have hD : dist F.profileTower (splitProfileTower F) ≤ E.Z * (E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹))) :=
    hD1.trans (hWeightedErrorSumBound.trans (mul_le_mul_of_nonneg_right hr hx0))
  have hNuDiffBound : E.S.b F.B (E.S.nu2 F.profileTower) - E.S.b F.B (E.S.nu2 (splitProfileTower F)) ≤
      dist F.B F.B * norm2 F.profileTower + norm2 F.B * dist F.profileTower (splitProfileTower F) :=
    E.S.stageFactor.busemann_center_sub_le F.B F.B F.profileTower (splitProfileTower F)
  rw [dist_self, zero_mul, zero_add] at hNuDiffBound
  have hInvPowBound : 4 * E.Z ^ 3 * ((E.Z ^ (k + 5)) ^ 10)⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hpos : (0 : ℝ) < (E.Z ^ (k + 5)) ^ 10 := by positivity
    have hZPowPos : (0 : ℝ) < E.Z ^ k := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ hZPowPos]
    calc 4 * E.Z ^ 3 * E.Z ^ k ≤ E.Z * E.Z ^ 3 * E.Z ^ k := by gcongr; linarith
      _ = E.Z ^ (k + 4) := by ring
      _ ≤ E.Z ^ ((k + 5) * 10) := pow_le_pow_right₀ hOneLeZ (by omega)
      _ = (E.Z ^ (k + 5)) ^ 10 := pow_mul _ _ _
  have hNormMulDistBound : norm2 F.B * dist F.profileTower (splitProfileTower F) ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    calc norm2 F.B * dist F.profileTower (splitProfileTower F)
        ≤ E.Z * (E.Z * (E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)))) :=
          mul_le_mul hB hD dist_nonneg hZPos.le
      _ = E.g.β * (4 * E.Z ^ 3 * ((E.Z ^ (k + 5)) ^ 10)⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left hInvPowBound hβ.le
  linarith

end ZetaTheory.ZeroDensityData2.DescentStepComparison

end
