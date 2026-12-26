/- Reading edition
Combines local boundedness, entropy monotonicity and scale estimates to compare a combined
approximant with weighted partitions recording residues, integer quotients and auxiliary
data.
-/

module
public import P.ZeroEstimates.F.FactorizedApproximantNormBounds
public import P.ZeroEstimates.P.PlacePairingRowMixingLowerBound
public import P.ZeroEstimates.D.DeterminationAndPartitionDistance
public import P.ZeroEstimates.N.NondegenerateModularPairProperty
public import P.ZeroEstimates.P.PlaceNuDistanceEqualsCenteredDistance

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ConeTheory

variable {w : Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → RectangleRepresentation g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.VanishingWeights sc (q α) (S α).toBoundedStep} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem exists_uniform_bound_of_loc_nat {C : SampleDomain → ℕ} (h : Loc C) : ∃ M : ℕ, ∀ ω, C ω ≤ M := by
  obtain ⟨M, hM⟩ := h.finite_range2.bddAbove
  exact ⟨M, fun ω => hM ⟨ω, rfl⟩⟩

private theorem conditional_entropy_error_mono {τ τ' L L' : ℝ} (h0 : 0 ≤ τ) (h : τ ≤ τ') (h' : τ' ≤ 1 / 2) (hL : 0 ≤ L)
    (hLLe4 : L ≤ L') : entropyScale τ L ≤ entropyScale τ' L' := by
  unfold entropyScale
  apply Real.sqrt_le_sqrt
  have h1 : Real.binEntropy τ ≤ Real.binEntropy τ' :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ h
  nlinarith [mul_le_mul h hLLe4 hL (by linarith)]

private theorem scale_ratio_sum_le_inv_pow {T P D q Ω h : ℝ} (hT : 100 ≤ T) (hP : 1 ≤ P) (hPLeT2 : P ≤ T) (hh : 1 ≤ h)
    (hq : 0 < q) (hPos22 : T ^ 41 ≤ Ω) (hOmegaLeD : Ω * T ^ 41 ≤ D) (hD : P * h * D * T ^ 41 ≤ q) :
    10 * (P * D / q + Ω / D + P / Ω) ≤ 30 * (T ^ 40)⁻¹ := by
  have hTPos4 : 0 < T := by linarith
  have hT40Pos : 0 < T ^ 40 := pow_pos hTPos4 40
  have hTPow8 : T ^ 41 = T * T ^ 40 := by ring
  have hOmegaPos2 : 0 < Ω := lt_of_lt_of_le (pow_pos hTPos4 41) hPos22
  have hD0 : 0 < D := by nlinarith [pow_pos hTPos4 41]
  have e1 : P * D / q ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hq, inv_mul_eq_div, le_div_iff₀ hT40Pos]
    have : P * D * T ^ 40 ≤ P * h * D * T ^ 41 := by
      rw [hTPow8]
      have hPDTNonneg : 0 ≤ P * D * T ^ 40 := by positivity
      nlinarith [mul_le_mul hh (by linarith : (1 : ℝ) ≤ T) zero_le_one (by linarith : (0 : ℝ) ≤ h)]
    linarith
  have e2 : Ω / D ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ hT40Pos]
    have : Ω * T ^ 40 ≤ Ω * T ^ 41 := by
      rw [hTPow8]; nlinarith [mul_pos hOmegaPos2 hT40Pos]
    linarith
  have hDivLe : P / Ω ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hOmegaPos2, inv_mul_eq_div, le_div_iff₀ hT40Pos]
    rw [hTPow8] at hPos22
    nlinarith
  linarith

theorem local_pairing_partition_sum_bound (ST : FactorizationScaleData w sc g S hi q J P s cS)
    (hImported4 : ∀ α, (S α).ImportedBelow (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hSZeroLe : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T)
    (Ω : σ → ℕ) (hOmegaPos4 : ∀ α, 1 ≤ Ω α) (hPos22 : ∀ α, sc.T ^ 41 ≤ Ω α) (hOmegaLeD : ∀ α, (Ω α : ℝ) * sc.T ^ 41 ≤ ST.D α)
    {v : σ → ℕ} [∀ α, NeZero (v α)] (hWitness : ∀ α, Real.log (v α) ≤ z)
    (X : SampleDomain → ∀ α, ZMod (q α)) (Rx : SampleDomain → ∀ α, Fin (v α)) (G : SampleDomain → ST.Construction3)
    (Y₀ : SampleDomain → ∀ α, ZMod (ST.D α)) (X'' : SampleDomain → ∀ α, ZMod (q α))
    (hU : Uniform2 (pair2 (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G))
    (hX : ∀ ω α, X ω α = X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) :
    (w.A.pl P).b (w.combinedApproximant J fun α ω => X ω α)
        ((w.A.pl P).nu2 (mixRows w.A.toEquivariantModel (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
          realizationPoint ST s₀ G)) -
        Fintype.card σ * s₀ * (200 * Fintype.card σ * ST.scale10.e * sc.T) -
        3 * sc.T * (Fintype.card σ * s₀ * (2 * entropyScale (30 * (sc.T ^ 40)⁻¹) (2 * sc.T))) ≤
      (w.A.pl P).b (w.combinedApproximant J fun α ω => X ω α)
        ((w.A.pl P).nu2 ((coneSum Finset.univ fun α => (s α).toNNReal • partitionValue w.A.toEquivariantModel
          (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) ⊞₂ realizationPoint ST s₀ G)) := by
  classical
  have : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hNondegTriple : Uniform2 fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α) := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair hU
  have hG : Uniform2 G := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_snd_of_pair hU
  have hNondegPair : ∀ α, Uniform2 (pair2 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α =>
    AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair
      (((nondegenerate_family_iff (E := fun α ω => ((X'' ω α, Y₀ ω α), Rx ω α))).mp hNondegTriple).1 α)
  let e : (∀ α, (ZMod (q α) × ZMod (ST.D α)) × Fin (v α)) ≃
      (∀ α, ZMod (q α)) × (∀ α, ZMod (ST.D α) × Fin (v α)) :=
    { toFun := fun f => (fun α => (f α).1.1 - ((P * ((f α).1.2).val : ℕ) : ZMod (q α)),
        fun α => ((f α).1.2, (f α).2))
      invFun := fun g => fun α => ((g.1 α + ((P * ((g.2 α).1).val : ℕ) : ZMod (q α)), (g.2 α).1), (g.2 α).2)
      left_inv := fun f => by funext α; simp
      right_inv := fun g => by ext <;> simp }
  have hNondegX : Uniform2 fun ω α => X ω α := by
    have h2 := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hNondegTriple e
    have h3 : (fun ω => e (fun α => ((X'' ω α, Y₀ ω α), Rx ω α))) =
        pair2 (fun ω α => X ω α) (fun ω α => (Y₀ ω α, Rx ω α)) := by
      funext ω; simp [e, pair2, hX]
    rw [h3] at h2
    exact AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair h2
  have hNondegCoord : ∀ α, Uniform2 fun ω => X ω α := fun α => ((nondegenerate_family_iff (E := fun α ω => X ω α)).mp hNondegX).1 α
  have hSpecAux := fun α => nondegenerate_zmod_pair_property (q := q α) (D := ST.D α) (Ω := Ω α) (P := (P : ℕ)) P.prop.one_lt.le
    (hOmegaPos4 α) (hNondegPair α)
  choose C Y' hCf hOneLeC10 hCSpec16 hDetermined11 hIndep49 cf cg hcf hcg using hSpecAux
  have hLocPair4 : ∀ α, Loc (pair2 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α => (hNondegPair α).1
  have hM : ∀ α, ∃ M : ℕ, ∀ ω, C α ω ≤ M := fun α => exists_uniform_bound_of_loc_nat ((hLocPair4 α).of_determined (hCf α))
  choose M hM using hM
  let cFin : ∀ α, SampleDomain → Fin (M α + 1) := fun α ω => ⟨C α ω, Nat.lt_succ_of_le (hM α ω)⟩
  have hSiteDetC : ∀ α, determinedBy (cFin α) (C α) := fun α ω ω' h => Fin.ext h
  have hCDetSite : ∀ α, determinedBy (C α) (cFin α) := fun α ω ω' h => congrArg Fin.val h
  have hDetPair2 : ∀ α, determinedBy (cFin α) (pair2 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) :=
    fun α ω ω' h => hSiteDetC α ω ω' (hCf α ω ω' h)
  let coordPair : ∀ α, SampleDomain → ZMod (P : ℕ) × Fin (q α) := fun α ω =>
    (((X ω α).val : ZMod (P : ℕ)), ⟨(X ω α).val / Ω α, lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _)⟩)
  have hT40GeOne : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
  have hτ : ∀ α, 10 * (((P : ℕ) : ℝ) * (ST.D α : ℝ) / (q α : ℝ) + (Ω α : ℝ) / (ST.D α : ℝ) +
      ((P : ℕ) : ℝ) / (Ω α : ℝ)) ≤ 30 * (sc.T ^ 40)⁻¹ := fun α =>
    scale_ratio_sum_le_inv_pow hT (by exact_mod_cast P.prop.one_lt.le) hP (hT40GeOne.trans ST.hPowLeH)
      (Nat.cast_pos.mpr (NeZero.pos _)) (hPos22 α) (hOmegaLeD α) (ST.hScaledDLeQ α)
  have hτ2 : 30 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have hqPos : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have hDPos : ∀ α, (0 : ℝ) < ST.D α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have hDLeQ : ∀ α, (ST.D α : ℝ) ≤ q α := by
    intro α
    have h1 := ST.hScaledDLeQ α
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have hHGeOne : (1 : ℝ) ≤ ST.h := hT40GeOne.trans ST.hPowLeH
    have hTPow8 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have : (ST.D α : ℝ) ≤ (P : ℝ) * ST.h * ST.D α * sc.T ^ 41 := by
      have a1 : (1 : ℝ) ≤ (P : ℝ) * ST.h := one_le_mul_of_one_le_of_one_le hP1 hHGeOne
      have a2 : (1 : ℝ) ≤ (P : ℝ) * ST.h * sc.T ^ 41 := one_le_mul_of_one_le_of_one_le a1 hTPow8
      nlinarith [hDPos α]
    linarith
  have hLogSumNonneg : ∀ α, 0 ≤ Real.log (q α) + Real.log (ST.D α) := fun α =>
    add_nonneg (Real.log_nonneg (by exact_mod_cast NeZero.one_le)) (Real.log_nonneg (by exact_mod_cast NeZero.one_le))
  have hLogSumLe : ∀ α, Real.log (q α) + Real.log (ST.D α) ≤ 2 * sc.T := fun α => by
    have a := Real.log_le_log (hDPos α) (hDLeQ α)
    linarith [hq α]
  have hφ : ∀ α, dist (partitionValue w.A.toEquivariantModel (pair2 (fun ω => X'' ω α) (cFin α)))
      (partitionValue w.A.toEquivariantModel (pair2 (coordPair α) (Y' α))) ≤ 2 * entropyScale (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := by
    intro α
    have e1 : partitionValue w.A.toEquivariantModel (pair2 (fun ω => X'' ω α) (cFin α)) =
        partitionValue w.A.toEquivariantModel (pair2 (fun ω => X'' ω α) (C α)) :=
      partitionElement_eq_of_refines (fun ω ω' h => by
          simp only [pair2, Prod.mk.injEq] at h ⊢; exact ⟨h.1, hSiteDetC α ω ω' h.2⟩)
        (fun ω ω' h => by
          simp only [pair2, Prod.mk.injEq] at h ⊢; exact ⟨h.1, hCDetSite α ω ω' h.2⟩)
    have e2 : partitionValue w.A.toEquivariantModel (pair2 (coordPair α) (Y' α)) =
        partitionValue w.A.toEquivariantModel (pair2 (fun ω => ((((X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))).val :
          ZMod (P : ℕ))), (X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))).val / Ω α)) (Y' α)) :=
      partitionElement_eq_of_refines (fun ω ω' h => by
          simp only [pair2, coordPair, Prod.mk.injEq, Fin.mk.injEq, ← hX] at h ⊢; exact h)
        (fun ω ω' h => by
          simp only [pair2, coordPair, Prod.mk.injEq, Fin.mk.injEq, ← hX] at h ⊢; exact h)
    rw [e1, e2]
    have hcd := dist_partitionElement_approx_inv_le w.A.toEquivariantModel (hNondegPair α) (C α) (Y' α) (hCf α) (hCSpec16 α) ((hτ α).trans hτ2)
      (cf α) (cg α) (hcf α) (hcg α)
    refine hcd.trans (mul_le_mul_of_nonneg_left
      (conditional_entropy_error_mono (by positivity) (hτ α) hτ2 (hLogSumNonneg α) (hLogSumLe α)) (by norm_num))
  have hWeightEq : w.combinedApproximant ST.weightFamily (fun α ω => X ω α) = w.combinedApproximant J (fun α ω => X ω α) := by
    simp only [Setup2.combinedApproximant, ST.spec2]
  have hWeightOne : w.weightedVanishingSum J (fun _ => 1) (fun α ω => X ω α) = w.combinedApproximant J (fun α ω => X ω α) := by
    simp only [Setup2.weightedVanishingSum, Setup2.combinedApproximant, one_smul]
  have hy0 : (w.combinedApproximant J (fun α ω => X ω α)).mean2 = 0 := hWeightOne ▸ w.weightedVanishingSum_moment_zero J (fun _ => 1) hNondegX
  have hy : Invariant2 (fun ω α => X ω α) (w.combinedApproximant J (fun α ω => X ω α)) := hWeightOne ▸ w.weightedVanishingSum_fixed J (fun _ => 1) hNondegX
  have hNormLe : norm2 (w.combinedApproximant J (fun α ω => X ω α)) ≤ 3 * sc.T :=
    norm_combinedApproximant_le ST hImported4 hf hP hσ hs hs₀ hSZeroLe hq hz (fun α ω => X ω α) hNondegX
  have hErrNonneg : 0 ≤ 200 * (Fintype.card σ : ℝ) * ST.scale10.e * sc.T := by
    rw [ST.e'']; positivity
  have ho : ∀ α, -(200 * (Fintype.card σ : ℝ) * ST.scale10.e * sc.T) ≤
      pairing2 (w.combinedApproximant J (fun α ω => X ω α)) (partitionValue w.A.toEquivariantModel (cFin α)) := by
    intro α
    have hLocSite : Loc (cFin α) := (hLocPair4 α).of_determined (hDetPair2 α)
    have hH : H (cFin α) ≤ ST.scale10.T := by
      have a1 := entropy_le_of_measurable (hLocPair4 α) (hDetPair2 α)
      have a2 := (hNondegPair α).H
      rw [a2] at a1
      rw [ST.hFieldsEq.2.2.2.2]
      simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul] at a1
      rw [Real.log_mul (hqPos α).ne' (hDPos α).ne'] at a1
      linarith [hLogSumLe α]
    have := w.gram_partition_element_lower_bound ST.weightFamily (fun α ω => X ω α) hNondegCoord (cFin α) hLocSite hH
    rw [hWeightEq, ST.hFieldsEq.2.2.2.2] at this
    linarith
  obtain ⟨hr0, hr⟩ := (realizationPoint_eqv_polar_fixed ST s₀).2 G hG
  have hI : AdaptedPathDistanceIdentity w.A := fun ℓ x x' hx hx' => dist_nu_eq_dist_centered w.exact ℓ hx hx'
  have hXe : ∀ α, (fun ω => X ω α) = fun ω => X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) :=
    fun α => funext fun ω => hX ω α
  have hIndepSite : ∀ α, Indep (cFin α) (fun ω => X'' ω α) := fun α =>
    (hOneLeC10 α).mono (hSiteDetC α) (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self _)
  have hXY : ∀ α, Uniform2 (pair2 (fun ω => X ω α) (Y' α)) := fun α => by rw [hXe α]; exact hIndep49 α
  have hDetPair : ∀ α, determinedBy (pair2 (fun ω => X ω α) (Y' α)) (pair2 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := by
    intro α ω ω' h
    simp only [pair2, Prod.mk.injEq] at h ⊢
    refine ⟨by rw [hX, hX, h.1, h.2], hCSpec16 α ω ω' ?_⟩
    simp only [pair2, Prod.mk.injEq]
    exact ⟨by rw [h.1, h.2], h.2⟩
  have hDetPairRev : ∀ α, determinedBy (pair2 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) (pair2 (fun ω => X ω α) (Y' α)) := by
    intro α ω ω' h
    simp only [pair2, Prod.mk.injEq] at h ⊢
    have hy₀ : Y₀ ω α = Y₀ ω' α := hDetermined11 α ω ω' (by
      simp only [pair2, Prod.mk.injEq]
      exact ⟨by rw [← hX, ← hX, h.1], h.2⟩)
    refine ⟨?_, hy₀⟩
    calc X'' ω α = X ω α + ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) := by rw [hX]; ring
      _ = X ω' α + ((P * (Y₀ ω' α).val : ℕ) : ZMod (q α)) := by rw [h.1, hy₀]
      _ = X'' ω' α := by rw [hX]; ring
  have hDetX : ∀ α, determinedBy (coordPair α) (fun ω => X ω α) := fun α ω ω' h => by
    simp only [coordPair] at h ⊢
    simp only [h]
  have key := lower_bound_local_pairing_mix_rows hI P (fun α ω => X'' ω α) (fun α ω => Y₀ ω α) (fun α ω => X ω α) Y'
    (fun α ω => Rx ω α) cFin coordPair G hU hDetPair2 hIndepSite hXY hDetPair hDetPairRev hDetX hφ hy0 hy hErrNonneg ho hr0 hr
    (fun α => (s α).toNNReal) (fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α))
  have hMeasureEq : mixRows w.A.toEquivariantModel (fun α => pair2 (coordPair α) (fun ω => Rx ω α)) (fun α => (s α).toNNReal) =
      coneSum Finset.univ fun α => (s α).toNNReal • partitionValue w.A.toEquivariantModel
        (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α)) := by
    unfold mixRows
    congr 1; funext α; congr 1
    exact partitionElement_eq_of_refines (fun ω ω' h => by simp only [pair2, coordPair, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; tauto)
      (fun ω ω' h => by simp only [pair2, coordPair, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; tauto)
  rw [hMeasureEq] at key
  have hK : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (2 * entropyScale (30 * (sc.T ^ 40)⁻¹) (2 * sc.T)) := by
    have : 0 ≤ entropyScale (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
    positivity
  have hmul := mul_le_mul_of_nonneg_right hNormLe hK
  linarith

end ZeroEstimates
