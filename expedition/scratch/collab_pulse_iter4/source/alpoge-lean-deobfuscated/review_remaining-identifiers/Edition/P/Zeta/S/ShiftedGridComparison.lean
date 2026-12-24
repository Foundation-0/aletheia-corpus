/- Reading edition
Under a band approximant hypothesis, proves the existence of constants giving a comparison
relation for window families indexed by an injective grid lift with bounded coordinates
and admissible moduli.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.P.PointwiseWeightOrdering
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.B.BalancedPullbackActionBounds
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.S.ShiftStabilityOfApproximants
public import P.Zeta.O.OverflowCountAndExpFloor

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.ShiftComparison2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Pair

theorem exists_shift_comparison (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    (∀ (α : CoordIndex2 κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.VanishingWeights sc Q₂ (windowIndicatorSum g i₀ kl logTwoSteps α))) →
    ∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc N₁ (windowIndicatorSum g i₀ kl logTwoSteps α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      Le (fun (p : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) (D : CoordIndex2 κ m → ZMod N₁) => (p.1, residualShiftAct p.2 D))
        (TransferCertificate.reweight 1 Prod.fst (TransferCertificate.comap2 (fun p : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N => shiftModVector 1 p.1 p.2) shiftModVector_balanced
          (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)))
        (StructuralData.stack fun α => (ζ α).toStructuralData) (PrimePowerApproximation.lowDigitSum sc 5) := by
  refine ⟨0, 4000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hMemRange hMemAux Q _ hQ hQAux J N₁ _ hN₁ hN₁' hsup ζ hζ
  rcases 𝓔.eq_empty_or_nonempty with hEmpty | hEmpty
  · have hEmptyType : IsEmpty (weightedSimplex 𝓔 N) := ⟨fun x => by have h := x.1.2; simp [hEmpty] at h⟩
    refine ⟨fun D => ⟨fun a => isEmptyElim a, fun a => isEmptyElim a⟩, fun A X _ => ?_⟩
    exact isEmptyElim (A (Classical.arbitrary _))
  have hTOne : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hΘ : (100 : ℝ) ≤ Θ := hS.theta_ge_hundred
  have hTheta4Le : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hS.baseLe2 (show (0 : ℝ) ≤ 1 / 1000 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
    have hCastEq : ((4000 : ℕ) : ℝ) * (1 / 1000) = ((4 : ℕ) : ℝ) := by norm_num
    rw [hCastEq, Real.rpow_natCast] at h
    exact h
  have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ Θ ^ 4 := by
    have hc : Fintype.card (CoordIndex2 κ m) = κ * (m + 1) := by simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
    rw [hc]; push_cast
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.mLeR) hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.kappaLe
    have hKappaNonneg : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have h1 := mul_le_mul hk (show (m : ℝ) + 1 ≤ Θ + 1 by linarith) (by positivity) (by linarith)
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 4 := by
      have : Θ + 1 ≤ Θ ^ 3 := by nlinarith [sq_nonneg Θ]
      calc Θ * (Θ + 1) ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_left this (by linarith)
        _ = Θ ^ 4 := by ring
    linarith
  have hRpowLeT10 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 10 := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hTOne (by norm_num)
  have hQBound : ∀ i, (N₁ : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    obtain ⟨e, he⟩ := hEmpty
    have hKappaPos : 0 < κ := by rw [hS.hKeyEq]; exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    have hMem := hMemRange (⟨e, he⟩, fun _ => 0) (⟨0, hKappaPos⟩, 0)
    have r1 := hMemRange (⟨e, he⟩, fun _ => ((N - 1 : ℕ) : ZMod N)) (⟨0, hKappaPos⟩, 0)
    simp only [gridLiftInt, ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt hN1 one_pos)] at hMem r1
    push_cast [Nat.cast_sub hN1] at hMem r1
    have hR : (N : ℝ) - 1 ≤ 2 * radius9 := by
      rw [abs_le] at hMem r1; linarith [hMem.1, hMem.2, r1.1, r1.2]
    have hNonneg : 0 ≤ radius9 := le_trans (abs_nonneg _) hMem
    have hOneLeNOne : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
    have hTPow10 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ hTOne (by norm_num)
    have hTLePow : sc.T ≤ sc.T ^ 4000 := le_self_pow₀ hTOne (by norm_num)
    have hT10Le : sc.T ^ 10 ≤ N₁ * sc.T ^ 10 := le_mul_of_one_le_left (by positivity) hOneLeNOne
    have hMulLe : radius9 * 4 ≤ radius9 * sc.T ^ 4000 := mul_le_mul_of_nonneg_left (by linarith [sc.hundred_le_T]) hNonneg
    linarith [hQ i, sc.hundred_le_T]
  have hLogQ2 : ∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) := fun i =>
    (hQAux i).trans (by have := Real.rpow_nonneg (show (0 : ℝ) ≤ sc.T by linarith [sc.hundred_le_T]) (1 / 1000 : ℝ); linarith)
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hBigLe : (10 : ℝ) ^ 8 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]) hTheta4Le
  have hTPow10 : sc.T ^ 10 = (sc.T ^ (1 / 1000 : ℝ)) ^ 10000 := by
    rw [← Real.rpow_natCast (sc.T ^ (1 / 1000 : ℝ)), ← Real.rpow_mul hTPos.le, ← Real.rpow_natCast]
    norm_num
  have hSqrtEq : sc.T ^ (1 / 2000 : ℝ) = √(sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTPos.le]; norm_num
  have h1 : ∀ α : CoordIndex2 κ m, Le (PrimePowerApproximation.addLiftedResidue (Q α.2) N₁) (J α).toRationalApproximantFamily.toStructuralData (ζ α).toStructuralData (PrimePowerApproximation.lowDigitSum sc 1) := by
    intro α
    have hq : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    obtain ⟨hA, hB, hC, hD⟩ := floor_exp_bounds hBigLe hq (hQAux α.2)
    have : NeZero ⌊Real.exp (sc.T ^ (1 / 1000 : ℝ))⌋₊ := ⟨by omega⟩
    obtain ⟨J₂⟩ := hsup α ⌊Real.exp (sc.T ^ (1 / 1000 : ℝ))⌋₊ (by rw [hSqrtEq]; exact hC) hB
    exact ZetaTheory.PrimePowerApproximation.le_regular_of_le (fun _ _ => le_rfl) (J α) (J α) (by rw [hTPow10]; exact hA) hB J₂ (hζ α)
      (hQBound α.2) (hLogQ2 α.2) hE.prime_power_scale_of_bounds
  have h2 := ZetaTheory.TransferCertificate.le_stack h1
  have hApplied := shiftModVector_balanced (κ := κ) (m := m) (N := N) (𝓔 := 𝓔) (Q := Q)
  set F : StructuralData w (ResidueBox (κ := κ) Q) := StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData with hF
  set f : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N → ResidueBox (κ := κ) Q := fun p => shiftModVector 1 p.1 p.2 with hf
  let wrap : weightedSimplex 𝓔 N → (CoordIndex2 κ m → ZMod N₁) → CoordIndex2 κ m → ℕ := fun x D α =>
    if N ≤ (x.2 α).val + (D α).val then N else 0
  let shiftMap2 : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N → (CoordIndex2 κ m → ZMod N₁) → ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N := fun p D =>
    (fun α => p.1 α + ((wrap p.2 D α : ℕ) : ZMod (Q α.2)), residualShiftAct p.2 D)
  have hN1LeN : N₁ ≤ N := by
    have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hTOne
    have : (N₁ : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeTPowTen) hN₁
    exact_mod_cast this
  have hShiftPairBijective : ∀ D, Function.Bijective fun p => shiftMap2 p D := by
    intro D
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have e2 : residualShiftAct p.2 D = residualShiftAct q.2 D := congrArg Prod.snd h
      have e1 := congrArg Prod.fst h
      have hx : p.2 = q.2 := by
        simp only [residualShiftAct, Prod.mk.injEq] at e2
        refine Prod.ext e2.1 (funext fun α => ?_)
        have := congrFun e2.2 α
        simp only [liftAdd] at this
        exact add_right_cancel this
      refine Prod.ext (funext fun α => ?_) hx
      have := congrFun e1 α
      simp only [shiftMap2, hx] at this
      exact add_right_cancel this
    · set x : weightedSimplex 𝓔 N := (q.2.1, fun α => q.2.2 α - ((D α).val : ZMod N)) with hxDef
      have hsx : residualShiftAct x D = q.2 := by
        refine Prod.ext rfl (funext fun α => ?_)
        simp [x, residualShiftAct, liftAdd]
      refine ⟨(fun α => q.1 α - ((wrap x D α : ℕ) : ZMod (Q α.2)), x), ?_⟩
      refine Prod.ext (funext fun α => ?_) hsx
      simp [shiftMap2]
  have hValAdd : ∀ (ξ : ZMod N) (d : ZMod N₁),
      (ξ + ((d.val : ℕ) : ZMod N)).val + (if N ≤ ξ.val + d.val then N else 0) = ξ.val + d.val := by
    intro ξ d
    have hξ : ξ.val < N := ZMod.val_lt ξ
    have hd : d.val < N := lt_of_lt_of_le (ZMod.val_lt d) hN1LeN
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hd]
    split_ifs with h
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp
  have hcomm : ∀ p D, f (shiftMap2 p D) = (fun α => PrimePowerApproximation.addLiftedResidue (Q α.2) N₁ (f p α) (D α)) := by
    intro p D
    funext α
    have hk := congrArg (fun n : ℕ => (n : ZMod (Q α.2))) (hValAdd (p.2.2 α) (D α))
    push_cast at hk
    simp only [f, shiftMap2, wrap, shiftModVector, residualShiftAct, liftAdd, gridLiftInt, PrimePowerApproximation.addLiftedResidue, one_mul]
    push_cast
    linear_combination hk
  have h3 := ZetaTheory.TransferCertificate.BalancedActionPullback.le_comap_of_equivariant h2 hApplied hShiftPairBijective hcomm
  let shiftMap : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N → (CoordIndex2 κ m → ZMod N₁) → ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N := fun p D =>
    (p.1, residualShiftAct p.2 D)
  have hshift : ∀ D : CoordIndex2 κ m → ZMod N₁, Function.Bijective fun x : weightedSimplex 𝓔 N => residualShiftAct x D := by
    intro D
    refine ⟨fun x y h => ?_, fun y => ⟨(y.1, fun α => y.2 α - ((D α).val : ZMod N)), ?_⟩⟩
    · simp only [residualShiftAct, Prod.mk.injEq] at h
      refine Prod.ext h.1 (funext fun α => ?_)
      have := congrFun h.2 α
      simp only [liftAdd] at this
      exact add_right_cancel this
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [residualShiftAct, liftAdd]
  have hBijective : ∀ D, Function.Bijective fun p => shiftMap p D := by
    intro D
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have e1 := congrArg Prod.fst h
      have e2 := congrArg Prod.snd h
      exact Prod.ext e1 ((hshift D).1 e2)
    obtain ⟨x, hx⟩ := (hshift D).2 q.2
    exact ⟨(q.1, x), Prod.ext rfl hx⟩
  set τ : ℝ := (Fintype.card (CoordIndex2 κ m) : ℝ) * N₁ / N with hTauDef2
  have hTauNonneg : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := by
    have hNPos7 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [hTauDef2, div_le_one hNPos7]
    calc (Fintype.card (CoordIndex2 κ m) : ℝ) * N₁ ≤ sc.T ^ 10 * N₁ :=
          mul_le_mul_of_nonneg_right (hcard.trans (hTheta4Le.trans hRpowLeT10)) (Nat.cast_nonneg _)
      _ ≤ N := by linarith [hN₁]
  have hτ : (((Finset.univ.filter fun p : (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) × (CoordIndex2 κ m → ZMod N₁) =>
      shiftMap p.1 p.2 ≠ shiftMap2 p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) * Fintype.card (CoordIndex2 κ m → ZMod N₁))) := by
    classical
    have hNPos7 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hα : ∀ α : CoordIndex2 κ m, ((Finset.univ.filter fun q : (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) × (CoordIndex2 κ m → ZMod N₁) =>
        N ≤ (q.1.2.2 α).val + (q.2 α).val).card : ℝ) ≤
        N₁ * (Fintype.card (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) * Fintype.card (CoordIndex2 κ m → ZMod N₁)) / N := by
      intro α
      have h := overflow_count_le_of_shift_invariant N N₁ (fun q : (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) × (CoordIndex2 κ m → ZMod N₁) => q.1.2.2 α)
        (fun q => (q.2 α).val) (fun q => (ZMod.val_lt _).le)
        (fun t q => ((q.1.1, (q.1.2.1, q.1.2.2 + Pi.single α t)), q.2)) ?_ ?_ (fun _ _ => rfl)
      · rw [Fintype.card_prod] at h
        rw [le_div_iff₀ hNPos7]
        have h' := (Nat.cast_le (α := ℝ)).mpr h
        push_cast at h'
        linarith
      · intro t
        refine ⟨fun a b h => ?_, fun b => ⟨((b.1.1, (b.1.2.1, b.1.2.2 - Pi.single α t)), b.2), ?_⟩⟩
        · simp only [Prod.mk.injEq, add_left_inj] at h
          exact Prod.ext (Prod.ext h.1.1 (Prod.ext h.1.2.1 h.1.2.2)) h.2
        · simp
      · intro t q; simp
    have hsub : (Finset.univ.filter fun p : (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) × (CoordIndex2 κ m → ZMod N₁) =>
        shiftMap p.1 p.2 ≠ shiftMap2 p.1 p.2) ⊆ Finset.univ.biUnion fun α : CoordIndex2 κ m =>
        Finset.univ.filter fun q : (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) × (CoordIndex2 κ m → ZMod N₁) =>
          N ≤ (q.1.2.2 α).val + (q.2 α).val := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hq ⊢
      refine Classical.byContradiction fun hc => hq (Prod.ext (funext fun α => ?_) rfl)
      simp [shiftMap, shiftMap2, wrap, show ¬ N ≤ (q.1.2.2 α).val + (q.2 α).val from fun h => hc ⟨α, h⟩]
    have h1 : ((Finset.univ.filter fun p : (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) × (CoordIndex2 κ m → ZMod N₁) =>
        shiftMap p.1 p.2 ≠ shiftMap2 p.1 p.2).card : ℝ) ≤ ∑ α : CoordIndex2 κ m,
        ((Finset.univ.filter fun q : (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) × (CoordIndex2 κ m → ZMod N₁) =>
          N ≤ (q.1.2.2 α).val + (q.2 α).val).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine (h1.trans (Finset.sum_le_sum fun α _ => hα α)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hTauDef2]
    ring
  have hCardLe : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hcard.trans hTheta4Le
  have hTransfer := ZetaTheory.PrimePowerApproximation.asympMonotone_stack hE.prime_power_scale_of_bounds hCardLe (fun α => hLogQ2 α.2) J le_rfl
  have hM := ZetaTheory.TransferCertificate.asympMonotone_comap hApplied hTransfer
  have h4 := ZetaTheory.TransferCertificate.le_of_action_mostly_eq h3 hBijective hTauNonneg hτ1 (by convert hτ) hM
  have h5 := ZetaTheory.TransferCertificate.BalancedActionPullback.le_reweight_top_of_invariant (w := w) (Δ := CoordIndex2 κ m → ZMod N₁) hBijective 1
    (Prod.fst : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N → ResidueBox (κ := κ) Q) (fun _ _ => rfl)
  have hTransfer2 := ZetaTheory.TransferCertificate.add_le_two_pow h4 h5
  have hn1 : TransferCertificate.ControlledApprox (TransferCertificate.add (TransferCertificate.comap2 f hApplied F) (TransferCertificate.reweight 1 Prod.fst TransferCertificate.topPath))
      (TransferCertificate.reweight 1 Prod.fst (TransferCertificate.comap2 f hApplied F)) 0 := by
    intro X _
    simp [TransferCertificate.add, StructuralData.addFamily, TransferCertificate.reweight, TransferCertificate.topPath, zero_box]
  have hn2 : TransferCertificate.ControlledApprox (TransferCertificate.add (StructuralData.stack fun α => (ζ α).toStructuralData) TransferCertificate.topPath) (StructuralData.stack fun α => (ζ α).toStructuralData) 0 := by
    intro X _
    simp [TransferCertificate.add, StructuralData.addFamily, TransferCertificate.topPath, box_zero]
  have h7 := ZetaTheory.TransferCertificate.le_of_close_right (ZetaTheory.TransferCertificate.le_of_close_left hTransfer2 hn1) hn2
  refine ⟨h7.1, fun A X hAX => (h7.2 A X hAX).trans ?_⟩
  have he1 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 1 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  have hsum : √(∑ _α : CoordIndex2 κ m, PrimePowerApproximation.lowDigitSum sc 1 ^ 2) = PrimePowerApproximation.lowDigitSum sc 1 * √(Fintype.card (CoordIndex2 κ m) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he1, mul_comm]
  have hTPos2 : (0 : ℝ) < sc.T := by linarith
  have hu : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hTOne (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hTauLe : τ ≤ sc.T ^ (-9 : ℝ) := by
    have hNPos7 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hPowMul : sc.T ^ (-9 : ℝ) * sc.T ^ 10 = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hTPos2]; norm_num
    rw [hTauDef2, div_le_iff₀ hNPos7]
    have hN1Nonneg : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    have hp : 0 ≤ sc.T ^ (-9 : ℝ) := Real.rpow_nonneg hTPos2.le _
    calc (Fintype.card (CoordIndex2 κ m) : ℝ) * N₁ ≤ sc.T * N₁ :=
          mul_le_mul_of_nonneg_right (hCardLe.trans hu) hN1Nonneg
      _ = sc.T ^ (-9 : ℝ) * (N₁ * sc.T ^ 10) := by
          rw [show sc.T ^ (-9 : ℝ) * (N₁ * sc.T ^ 10) = (sc.T ^ (-9 : ℝ) * sc.T ^ 10) * N₁ by ring, hPowMul]
      _ ≤ sc.T ^ (-9 : ℝ) * N := mul_le_mul_of_nonneg_left hN₁ hp
  have hS : ∑ α : CoordIndex2 κ m, Real.log (Q α.2) ≤ sc.T := by
    calc ∑ α : CoordIndex2 κ m, Real.log (Q α.2) ≤ ∑ _α : CoordIndex2 κ m, sc.T ^ (1 / 1000 : ℝ) :=
          Finset.sum_le_sum fun α _ => hLogQ2 α.2
      _ = (Fintype.card (CoordIndex2 κ m) : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hCardLe (Real.rpow_nonneg hTPos2.le _)
      _ = sc.T ^ (2 / 1000 : ℝ) := by rw [← Real.rpow_add hTPos2]; norm_num
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hTOne (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hfin := pair_error_le_low_digit_sum hE.prime_power_scale_of_bounds hCardLe hTauNonneg hTauLe hS
  rw [hsum]
  linarith

end ZetaTheory.Filter.ShiftComparison2
