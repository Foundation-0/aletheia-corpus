/- Reading edition
Defines the index type omitting two chosen indices, the moduli and profiles obtained by
swapping them, and asserts existence of a certificate relating gathered profiles before
and after the swap.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Analytic.Z.ZerosLibraryPublicUmbrella
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.C.CombinedPointConstruction
public import P.Zeta.T.TransvectionMismatchDensity
public import P.Zeta.L.LocalCoverScaleBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field
open ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.HeightEstimates14 ZeroEstimates.Field.Quantitative2.LowerBound.HeightEstimates14.PairMerging ZetaTheory.LocalCoverBounds2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

abbrev OtherIndices {ι : Type} (x y : ι) : Type := {z : ι // z ≠ x ∧ z ≠ y}

def swapModuli {ι : Type} (q : ι → ℕ) (x y : ι) : OtherIndices x y ⊕ Unit → ℕ := Sum.elim (fun z => q z.1) (fun _ => q y)

instance swapModuli_neZero {ι : Type} (q : ι → ℕ) [∀ z, NeZero (q z)] (x y : ι) (γ : OtherIndices x y ⊕ Unit) :
    NeZero (swapModuli q x y γ) := by
  cases γ <;> simp only [swapModuli, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def swapProfiles {ι : Type} [DecidableEq ι] (a : ι → GaloisWeightFamily L) (x y : ι) : ι → GaloisWeightFamily L :=
  fun z => if z = x then a y else if z = y then a x else a z

open Classical in
theorem exists_swap_certificate (hH : Quantitative2.BandApproximantExists L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m i₀ : ℕ) (F : ℕ → DepthProfile L) (a : ι → GaloisWeightFamily L) (x y : ι)
      (Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)) (τ : L ≃ₐ[ℚ] L) (j₁ : ℕ)
      (C : Type) [Fintype C] [DecidableEq C] (c₀ : C) (ul : C → 𝓞 L) (Fs : Finset (𝓞 L)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → x ≠ y → j₁ < E.index7 →
      F (i₀ + 1) = Function.update (F i₀) τ (Function.update (F i₀ τ) j₁ (F i₀ τ j₁ + 1)) →
      (∀ τ' j, F (i₀ + 1) τ' j ≤ m) → a x = E.weightLevelSet (F (i₀ + 1)) → a y = E.weightLevelSet (F i₀) →
      (∃ e, Q = E.P ^ e) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) → E.AdmissibleModulus m 0 Q →
      (∀ z, E.SizeParams m (a z) (q z)) → E.SizeParams m (a y) (q x) → E.SizeParams m (a x) (q y) → E.jointlyNondegenerate X →
      Fs.card ≤ 2 → ul c₀ = 0 → Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) = Fintype.card C →
      (Fintype.card C : ℝ) ≤ E.sc.T → Function.Injective (fun v => E.p.1.ι (τ • ul v)) →
      (∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) → (∀ v, NumberField.house (ul v : L) ≤ E.sc.T ^ 62) →
      ∃ D : SmallDigitFold.SphereCapData E.w (InfiniteDepthScaling.depth E.sc m) E.g E.depth6 (OtherIndices x y) (∀ z : OtherIndices x y, ResidueVector E.w.D (q z.1))
          (ResidueVector E.w.D (q y)) (q x) (swapModuli q x y) C E.S,
        D.transfer16.X = X x ∧ D.Y = X y ∧ D.transfer16.T₀ = (fun o (z : OtherIndices x y) => X z.1 o) ∧ D.transfer16.T₁ = X y ∧
        D.transfer16.betaScale2 = E.g.β ∧ D.transfer16.τ = τ ∧ D.lo = E.bandScale j₁ ∧ D.hi = E.bandScale j₁ * Real.exp E.bandWidth ∧
        D.c₀ = c₀ ∧ D.ul = ul ∧ D.F = Fs ∧ D.baseWeightMass = totalWeightSum m (E.weightLevelSet (F (i₀ + 1))) ∧
        D.hDigitSumMem = totalWeightSum m (E.weightLevelSet (F i₀)) ∧
        D.baseAndLeftWeightMass = totalWeightSum m (a x) + ∑ z : OtherIndices x y, totalWeightSum m (a z.1) ∧
        (∀ u : 𝓞 L, NumberField.house (u : L) ≤ E.sc.T ^ 62 →
          D.ControlledApprox u (E.combinedOutput a q (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => u * E.w.galoisIntegerLift 1 (X y) o)))) ∧
        D.IsGoodSwappedPoint (E.combinedOutput (swapProfiles a x y) q X) := by
  intro κ
  obtain ⟨c₂, hc₂, hCProperty⟩ := ZetaTheory.SmallDigitFold.exists_threshold_for_cap_data hH
  refine ⟨c₂ + κ + 8, ?_⟩
  intro E hWithin ι _ _ m i₀ F a x y Q q _ X τ j₁ C _ _ c₀ ul Fs hι hm1 hMoment hmn hxy hj hF hFAux hax hay hQPow hEvalQ
    hqz hQGood2 hConstantCase2 hBase6 hfxy hIndexJ hFs mem_stabilizer_of_derivations hCard6 hCAux3 hinj hneg hUl
  obtain ⟨hcR, hZc, -⟩ := hWithin
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := by linarith
  have hZPowLeT : ∀ k, k ≤ c₂ + κ + 8 → E.Z ^ k ≤ E.sc.T := fun k hk =>
    (pow_le_pow_right₀ hOneLeZ hk).trans hZc
  have hZT : E.Z ≤ E.sc.T := by simpa using hZPowLeT 1 (by omega)
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (card_d_le_z E).trans hZT
  have hCardIotaLeT : (Fintype.card ι : ℝ) ≤ E.sc.T := hι.trans (hZPowLeT κ (by omega))
  have hcard : (Fintype.card E.w.D : ℝ) * Fintype.card ι ≤ E.sc.T := by
    calc (Fintype.card E.w.D : ℝ) * Fintype.card ι ≤ E.Z * E.Z ^ κ :=
          mul_le_mul (card_d_le_z E) hι (Nat.cast_nonneg _) (by positivity)
      _ = E.Z ^ (κ + 1) := by ring
      _ ≤ E.sc.T := hZPowLeT _ (by omega)
  have hn' : (InfiniteDepthScaling.depth E.sc m).n = m := InfiniteDepthScaling.depth_n_of_bounds hm1 hmn
  have hWidthParams : E.w.HasBalancedWitness E.depth6 (InfiniteDepthScaling.depth E.sc m) E.g := E.width_params_exist
  have hTwoLeExponent : 2 ≤ E.depth6 := by omega
  have hC2Le : c₂ ≤ E.depth6 := by omega
  have hOneLeBeta : 1 ≤ E.g.β := (one_le_pow₀ hOneLeT).trans E.width_params_exist.1.2.2.2.1
  have hBetaPos : 0 < E.g.β := by linarith
  have hOneLeBetaT : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have hBetaTPowLeLo : (E.g.β * E.sc.T) ^ E.depth6 ≤ E.sc.lo := E.width_params_exist.1.2.2.2.2.1
  have hOneLeLo : 1 ≤ E.sc.lo := (one_le_pow₀ hOneLeBetaT).trans hBetaTPowLeLo
  have hLoLeUpsilon : E.sc.lo ≤ (E.Υ : ℝ) := by
    have h := E.hLoLower
    have hc : (E.Υ : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ E.υ := by
      unfold ZeroDensityData2.Υ ZeroDensityData2.P; push_cast; rfl
    rw [hc]
    nlinarith
  have hOneLeUpsilon : (1 : ℝ) ≤ E.Υ := hOneLeLo.trans hLoLeUpsilon
  have hBetaTPowLeUpsilonSq : (E.g.β * E.sc.T) ^ E.depth6 ≤ (E.Υ : ℝ) ^ 2 := hBetaTPowLeLo.trans (hLoLeUpsilon.trans (by nlinarith))
  have hEnvironmentBound := hYNonneg3 E
  have hScaledYPowLeQ : E.sc.Y ^ m * (E.g.β * E.sc.T) ^ E.depth6 ≤ Q :=
    (mul_le_mul_of_nonneg_left hBetaTPowLeUpsilonSq (pow_nonneg hEnvironmentBound _)).trans hQGood2.1
  have hQLeEachQ : ∀ z, (Q : ℝ) ≤ q z := by
    intro z
    by_cases hz : z = x
    · rw [hz, hEvalQ]; push_cast
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hOneLeUpsilon)
    · rw [hqz z hz]
  have hDepthQBounds : ∀ z, (InfiniteDepthScaling.depth E.sc m).Y ^ (InfiniteDepthScaling.depth E.sc m).n * (E.g.β * (InfiniteDepthScaling.depth E.sc m).T) ^ E.depth6 ≤ q z ∧
      (Fintype.card E.w.D : ℝ) * Real.log (q z) ≤ (InfiniteDepthScaling.depth E.sc m).T := by
    intro z
    rw [hn']
    exact ⟨hScaledYPowLeQ.trans (hQLeEachQ z), (hConstantCase2 z).2.2.2.2.2⟩
  have hTPowLeUpsilonSq : E.sc.T ^ E.depth6 ≤ (E.Υ : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hOneLeBeta) _).trans hBetaTPowLeUpsilonSq
  have hN : (q y : ℝ) * (InfiniteDepthScaling.depth E.sc m).T ^ E.depth6 ≤ q x := by
    rw [hqz y hxy.symm, hEvalQ]; push_cast
    exact mul_le_mul_of_nonneg_left hTPowLeUpsilonSq (Nat.cast_nonneg _)
  have hAOn : ∀ z, GaloisWeightFamily.On2 E.g (InfiniteDepthScaling.depth E.sc m).n (a z) := fun z => by
    rw [hn']; exact (hConstantCase2 z).2.2.2.1
  have hBetaLeAll : ∀ j : ℕ, E.g.β ≤ E.bandScale j := beta_le_levelScale E
  have hint : ∀ k μ, a y τ k μ ≤ a x τ k μ ∧ a x τ (k + 1) μ ≤ a y τ k μ := by
    intro k μ; rw [hax, hay]; exact weightLevel_update_interlace E hj hF k μ
  have hCoeffDiffNeZeroImplies : ∀ k μ, (a x τ k μ : ℝ) - a y τ k μ ≠ 0 →
      E.g.β / (InfiniteDepthScaling.depth E.sc m).T ^ 2 ≤ E.g.β * ((a x τ k μ : ℝ) - a y τ k μ) ∧
        E.g.β * ((a x τ k μ : ℝ) - a y τ k μ) ≤ μ := by
    intro k μ h
    rw [hax, hay] at h ⊢
    obtain ⟨hμ, h1⟩ := weightLevel_update_diff_eq_one E hj hF h
    rw [h1, mul_one]
    exact ⟨div_le_self hBetaPos.le (one_le_pow₀ hOneLeT), (hBetaLeAll j₁).trans (mem_band_bounds E hμ).1⟩
  have heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ' := by
    intro τ' h; rw [hax, hay]; exact weightLevel_update_other E hF h
  have hPairCardLeExpT : (Fintype.card (RemainingCoordinates E.w q x y) : ℝ) ≤ Real.exp (InfiniteDepthScaling.depth E.sc m).T :=
    card_remaining_le_exp E hQGood2 hqz hι (hZPowLeT _ (by omega))
  have hQYCardLeExpT : (Fintype.card (ResidueVector E.w.D (q y)) : ℝ) ≤ Real.exp (InfiniteDepthScaling.depth E.sc m).T :=
    card_copySum_le_exp (hConstantCase2 y).2.2.2.2.2
  let transfer16 := transvectionCertificate E.w (InfiniteDepthScaling.depth E.sc m) E.g E.depth6 q X x y hxy a τ E.g.β hWidthParams hTwoLeExponent hcard hAOn le_rfl
    (le_mul_of_one_le_right hBetaPos.le (one_le_pow₀ hOneLeT)) hint hCoeffDiffNeZeroImplies heq hIndexJ hPairCardLeExpT hQYCardLeExpT hDepthQBounds hN
  have hJWeightPos : 0 < E.bandScale j₁ := by linarith [hBetaLeAll j₁]
  have hJWeightLeScaled : E.bandScale j₁ ≤ E.bandScale j₁ * Real.exp E.bandWidth :=
    le_mul_of_one_le_right hJWeightPos.le (Real.one_le_exp (bandWidth_pos_le E).1.le)
  have hhi : E.bandScale j₁ * Real.exp E.bandWidth ≤ E.g.β * (InfiniteDepthScaling.depth E.sc m).T ^ 2 := upper_scale_le E hj hZT
  have hJWeightRelation : transfer16.UnitIntervalModel (E.bandScale j₁) (E.bandScale j₁ * Real.exp E.bandWidth) := by
    intro k μ h
    change (a x τ k μ : ℝ) - a y τ k μ ≠ 0 at h
    rw [hax, hay] at h
    exact mem_band_bounds E (weightLevel_update_diff_eq_one E hj hF h).1
  have hTwoLeCardC : (2 : ℝ) ≤ Fintype.card C := by
    have hCardCPos : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨c₀⟩
    have : Finite (𝓞 L ⧸ RingHom.ker E.p.1.ι) := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial (𝓞 L ⧸ RingHom.ker E.p.1.ι) := Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top _)
    have h1 := Finite.one_lt_card (α := 𝓞 L ⧸ RingHom.ker E.p.1.ι)
    have h2 : 2 ≤ Fintype.card C := by omega
    exact_mod_cast h2
  have hWeightRatioLe : E.bandScale j₁ * Real.exp E.bandWidth / E.bandScale j₁ ≤
      Fintype.card C * (1 - 1 / (InfiniteDepthScaling.depth E.sc m).T) := by
    rw [mul_div_cancel_left₀ _ hJWeightPos.ne']
    exact exp_width_le_mul E hTwoLeCardC
  have hQStep2 : (q y : ℝ) * (8 * E.sc.T ^ 66 * E.g.β) ≤ q x := by
    have hScaledTPowLeBetaTPow : 8 * E.sc.T ^ 66 * E.g.β ≤ (E.g.β * E.sc.T) ^ E.depth6 := by
      have hTPowPos := pow_pos (by linarith : (0 : ℝ) < E.sc.T) 66
      have hEightTPowLeSuccPow : 8 * E.sc.T ^ 66 ≤ E.sc.T ^ 67 := by rw [pow_succ]; nlinarith
      have hb : E.g.β ≤ E.g.β ^ 67 := le_self_pow₀ hOneLeBeta (by norm_num)
      calc 8 * E.sc.T ^ 66 * E.g.β ≤ E.sc.T ^ 67 * E.g.β ^ 67 :=
            mul_le_mul hEightTPowLeSuccPow hb hBetaPos.le (by positivity)
        _ = (E.g.β * E.sc.T) ^ 67 := by ring
        _ ≤ (E.g.β * E.sc.T) ^ E.depth6 := pow_le_pow_right₀ hOneLeBetaT (by omega)
    rw [hqz y hxy.symm, hEvalQ]; push_cast
    exact mul_le_mul_of_nonneg_left (hScaledTPowLeBetaTPow.trans hBetaTPowLeUpsilonSq) (Nat.cast_nonneg _)
  obtain ⟨D, hDBound, hDF, hLowerD, hUpperD, hDSupport, hDEq⟩ := hCProperty E.depth6 hC2Le E.w (InfiniteDepthScaling.depth E.sc m) E.g hWidthParams
    (OtherIndices2 x y) (RemainingCoordinates E.w q x y) (ResidueVector E.w.D (q y)) (q x) (remainingModuli q x y) transfer16 Fs hFs E.cp E.p E.S
    (E.bandScale j₁) (E.bandScale j₁ * Real.exp E.bandWidth) (hBetaLeAll j₁) hJWeightLeScaled hhi hJWeightRelation C hWeightRatioLe c₀ ul mem_stabilizer_of_derivations hCard6 hCAux3 hinj
    hneg hUl
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_, hLowerD, hUpperD, hDSupport, hDEq, hDF, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hDBound]; rfl
  · show D.transfer16.U (.inr ()) = X y
    rw [hDBound]; rfl
  · rw [hDBound]; rfl
  · rw [hDBound]; rfl
  · rw [hDBound]; rfl
  · rw [hDBound]; rfl
  · unfold SmallDigitFold.SphereCapData.baseWeightMass
    rw [hDBound, hn', ← hax]
    rfl
  · unfold SmallDigitFold.SphereCapData.hDigitSumMem
    rw [hDBound, hn', ← hay]
    rfl
  · unfold SmallDigitFold.SphereCapData.baseAndLeftWeightMass SmallDigitFold.SphereCapData.baseWeightMass
    rw [hDBound, hn']
    rfl
  · intro u hu
    have hU := nondegenerate_update_transvection E hIndexJ hxy u
    have hUx := hU x
    rw [Function.update_self] at hUx
    refine ⟨E.w.galoisIntegerLift 1 (E.w.shiftByIntegralVector 1 (X x) fun o => u * E.w.galoisIntegerLift 1 (X y) o), hUx.1.comp (lift2 (E.w.galoisConjugateBasis 1)), ?_, ?_⟩
    · rw [hDBound]
      exact transvection_mismatch_density_le E hIndexJ hxy u hu hd hQStep2
    · have h1 := combined_point_of_layers E a q _ hCardIotaLeT hConstantCase2 hU
      have h2 := combined_point_tag_swap E hm1 hmn hxy a (fun z => (hConstantCase2 z).2.2.2.1) h1
      have hV : (fun α : Option (OtherIndices2 x y ⊕ Unit) =>
          α.elim (E.w.galoisIntegerLift 1 (E.w.shiftByIntegralVector 1 (X x) fun o => u * E.w.galoisIntegerLift 1 (X y) o)) fun γ => E.w.galoisIntegerLift 1 (transfer16.U γ)) =
          fun β => E.w.galoisIntegerLift 1 (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => u * E.w.galoisIntegerLift 1 (X y) o)
            (optionOtherIndicesEquiv x y hxy β)) := by
        funext α
        rcases α with _ | (γ | u')
        · simp [optionOtherIndicesEquiv]
        · simp [optionOtherIndicesEquiv, transfer16, transvectionCertificate, mergedFamily, Function.update_of_ne γ.2.1]
        · cases u'; simp [optionOtherIndicesEquiv, transfer16, transvectionCertificate, mergedFamily, Function.update_of_ne hxy.symm]
      rw [hDBound]
      convert h2 using 2
      all_goals first | rfl | exact congrFun hV _
  · unfold SmallDigitFold.SphereCapData.IsGoodSwappedPoint
    rw [hDBound]
    have hPairQProperty : ∀ z, E.SizeParams m (swapProfiles a x y z) (q z) := by
      intro z
      unfold swapProfiles
      split_ifs with hzx hzy
      · rw [hzx]; exact hBase6
      · rw [hzy]; exact hfxy
      · exact hConstantCase2 z
    have hXProperty : ∀ z, Uniform2 (X z) := fun z => ShiftedModelComparison.Gluing2.nondegenerate_component4 E.w X hIndexJ z
    have h1 := combined_point_of_layers E (swapProfiles a x y) q X hCardIotaLeT hPairQProperty hXProperty
    have h2 := combined_point_tag_swap E hm1 hmn hxy (swapProfiles a x y) (fun z => (hPairQProperty z).2.2.2.1) h1
    have ha : transfer16.a ∘ @Equiv.swap _ (Classical.decEq _) (none, transfer16.τ) (some (.inr ()), transfer16.τ) =
        fun i => swapProfiles a x y (optionOtherIndicesEquiv x y hxy i.1) i.2 := by
      funext p
      exact profile_swap_eval a hxy τ heq p
    have hV : transfer16.V = fun β => E.w.galoisIntegerLift 1 (X (optionOtherIndicesEquiv x y hxy β)) := by
      funext α
      rcases α with _ | (γ | u')
      · rfl
      · rfl
      · cases u'; rfl
    rw [ha]
    convert h2 using 2
    all_goals first | rfl | exact congrFun hV _

end ZetaTheory.ZeroDensityData2

end
