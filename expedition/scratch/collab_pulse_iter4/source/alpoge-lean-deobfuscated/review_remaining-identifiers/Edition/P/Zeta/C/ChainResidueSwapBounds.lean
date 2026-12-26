/- Reading edition
Exchanges the distinguished residue with an auxiliary residue, preserves the chain
hypotheses, and derives β/T distance bounds for comparisons of good combined points.
-/

module

public import P.Zeta.C.ChainGatheringInterpolation
public import P.Zeta.P.ProfileAndRectanglePerturbationBounds
public import P.Zeta.C.ChainModulusAndCardinalityBounds
public import P.Zeta.R.ResidueApproximationsForChainSteps
public import P.ZeroEstimates.C.ChainLevelPerturbationBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold.RenamingApprox
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.SmallDigitFold ZeroEstimates.Field.ChainGluingData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def swapAuxResidue {w : Setup2 L} (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (j : ℕ) (hj : j < G.N) : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet :=
  { G with
    R := G.modulus5 j
    modulus5 := fun i => if i = j then G.R else G.modulus5 i
    exists_uniform_multiplier_of_lifts := by
      let J : Fin G.N := ⟨j, hj⟩
      have h := Locality.nondegenerate_comp_equiv G.exists_uniform_multiplier_of_lifts
        { toFun := fun t => (t.1, t.2.1, (t.2.2.2 J).1,
            fun i => (if i = J then t.2.2.1 else (t.2.2.2 i).1, (t.2.2.2 i).2))
          invFun := fun t => (t.1, t.2.1, (t.2.2.2 J).1,
            fun i => (if i = J then t.2.2.1 else (t.2.2.2 i).1, (t.2.2.2 i).2))
          left_inv := fun t => by
            rcases t with ⟨x, z, r, hFixedPair⟩
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp) (funext fun i => ?_)))
            by_cases hi : i = J
            · subst hi; simp
            · simp [hi]
          right_inv := fun t => by
            rcases t with ⟨x, z, r, hFixedPair⟩
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp) (funext fun i => ?_)))
            by_cases hi : i = J
            · subst hi; simp
            · simp [hi] }
      convert h using 1
      funext ω
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_)))
      by_cases hi : (i : ℕ) = j
      · have hIdxEq3 : i = J := Fin.ext hi
        simp [hi, hIdxEq3]
        rw [if_pos (show (J : ℕ) = j from rfl)]
      · have hIdxEq3 : i ≠ J := fun h => hi (congrArg Fin.val h)
        simp [hi, hIdxEq3] }

theorem chain_conditions_swap_aux_residue {w : Setup2 L} {G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet} {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {p₀ : Place2 L}
    {component2 : ℕ → (L ≃ₐ[ℚ] L)} (hF : GluingChainConditions w G c sc g p₀ component2) (j : ℕ) (hj : j < G.N) :
    GluingChainConditions w (swapAuxResidue G j hj) c sc g p₀ component2 :=
  ⟨hF.width_params_exist, hF.q_eq, hF.hBound28, hF.hLogQBound5, hF.card_le, hF.hPowerLower5, hF.hShareLe, hF.exists_nondegenerate_residue_approx, hF.hScaleLeModulusPow, hF.size_le⟩

theorem dist_le_of_distinguished_residue {c₀ : ℕ} {w : Setup2 L} {cp : PermutingSymmetry w.toExt} {p₀ : Place2 L} {S : ImportedHeightTransferSite w.toLocalExpansionData cp p₀}
    (hR : RectanglePerturbationBound c₀ w S) {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {component2 : ℕ → (L ≃ₐ[ℚ] L)} {G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet} {m : ℕ}
    {C : RectangleRefinementChain g m G.n component2 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))} (hF : GluingChainConditions w G c₀ sc g p₀ component2) (hm : m ≤ sc.n)
    {k : ℕ} (hk : k < G.n) :
    (∀ x x' : w.W.M.F, w.IsGoodCombinedPoint sc (splitWeightProfile G C k) (G.replaceFamily G.largeRecursionAtLevel k (w.galoisIntegerLift 1 (G.X k))) x →
        w.IsGoodCombinedPoint sc (splitWeightProfile G C k) (G.replaceFamily G.largeRecursionAtLevel k (G.largeRecursionAtLevel k)) x' →
        dist (S.nu2 (g.β.toNNReal • x')) (S.nu2 (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
      ∀ c' : ℤ, (c' = 0 ∨ c' = 1) → ∀ x x' : w.W.M.F,
        w.IsGoodCombinedPoint sc (splitWeightProfile G C k) (G.replaceFamily (scaledResidueLiftFamily w G c' G.R) k (w.galoisIntegerLift 1 (G.X k))) x →
        w.IsGoodCombinedPoint sc (splitWeightProfile G C k) (G.replaceFamily (scaledResidueLiftFamily w G c' G.R) k ((scaledResidueLiftFamily w G c' G.R) k)) x' →
        dist (S.nu2 (g.β.toNNReal • x')) (S.nu2 (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨zeroIdx, hj0⟩ : ∃ j : Fin (G.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hr : G.n - 1 - k < G.n := by omega
  have hNoneIndexDiff : G.n - G.insertIndex k none = G.n - 1 - k + 1 := by simp only [ChainGluingData.insertIndex]; omega
  have hSomeInrIndexDiff : G.n - G.insertIndex k (some (.inr zeroIdx)) = G.n - 1 - k := by simp only [ChainGluingData.insertIndex, hj0]; omega
  have hP : ((p₀.1.P : ℕ) : ℝ) = ((G.q₀ : ℕ) : ℝ) := by rw [hF.q_eq]
  have hPLeT : ((p₀.1.P : ℕ) : ℝ) ≤ sc.T := by rw [hP]; exact hF.hLogQBound5
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (Fin k ⊕ Fin (G.n - k))) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (G.n - k) + 1 = G.n + 1 by omega]
    have h := hF.card_le
    have hd : (0 : ℝ) ≤ Fintype.card w.D := by positivity
    push_cast
    nlinarith
  have hw1 : ∀ i, C.l (G.n - 1 - k) ≤ i → i < C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) →
      (C.S (G.n - G.insertIndex k none) (component2 (G.n - 1 - k))).f i =
        (C.S (G.n - G.insertIndex k (some (.inr zeroIdx))) (component2 (G.n - 1 - k))).f i + 1 := by
    intro i h1 h2
    rw [hNoneIndexDiff, hSomeInrIndexDiff, C.hStepCondition2 _ hr i, if_pos ⟨h1, h2⟩]
  have hOutside : ∀ i, (i < C.l (G.n - 1 - k) ∨ C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) ≤ i) →
      (C.S (G.n - G.insertIndex k none) (component2 (G.n - 1 - k))).f i =
        (C.S (G.n - G.insertIndex k (some (.inr zeroIdx))) (component2 (G.n - 1 - k))).f i := by
    intro i h
    rw [hNoneIndexDiff, hSomeInrIndexDiff, C.hStepCondition2 _ hr i, if_neg (by omega), add_zero]
  have hExpLe : Real.exp ((C.Lw (G.n - 1 - k) : ℝ) * g.η) ≤ ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [hP]; exact C.parameter_bounds _ hr
  have hOtherShift : ∀ τ', τ' ≠ component2 (G.n - 1 - k) → ∀ i,
      (C.S (G.n - G.insertIndex k none) τ').f i = (C.S (G.n - G.insertIndex k (some (.inr zeroIdx))) τ').f i := by
    intro τ' hτ' i
    rw [hNoneIndexDiff, hSomeInrIndexDiff, C.hStepControl _ hr τ' hτ']
  have hf : ∀ (α : Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L)) i,
      (C.S (G.n - G.insertIndex k α.1) α.2).f i ≤ sc.n := fun _ _ => (C.stage_identity _ _ _).trans hm
  have hMapShiftZero : p₀.1.ι (component2 (G.n - 1 - k) • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have hDistBound2 : ∀ Y : SampleDomain → 𝓞 L, prob (fun o => w.galoisIntegerLift 1 (G.X k) o ≠ w.galoisIntegerLift 1 (G.X k) o + (0 : 𝓞 L) * Y o) ≤
      sc.τ / 4 := by
    intro Y
    rw [Locality.prob_eq_zero fun o h => h (by simp)]
    linarith [sc.tauPos]
  have hLoc : Loc (w.galoisIntegerLift 1 (G.X k)) :=
    (LiftCoords.nondegenerate_triple_low_high G hk).1.comp (fun t => lift2 (w.galoisConjugateBasis 1) t.1)
  have hShiftAux := LiftCoords.nondegenerate_triple_low_high G hk
  have hMapShiftSZero : p₀.1.ι (component2 (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L)) = 0 := by
    have h1 : component2 (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L) = ((G.s : ℕ) : 𝓞 L) :=
      map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (component2 (G.n - 1 - k))) G.s
    rw [h1, map_natCast, CharP.cast_eq_zero_iff (algClosureZMod p₀.1.P) (p₀.1.P : ℕ), hF.q_eq]
    exact dvd_pow_self _ (by have := G.hECondition3; omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have hVectorElimEq : ∀ v : SampleDomain → 𝓞 L,
        G.replaceFamily G.largeRecursionAtLevel k v = fun α => α.elim v fun γ => w.galoisIntegerLift 1 (LiftCoords.encodedDigit G k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (LiftCoords.integerLift_encodedDigit_eq G hk (.inl a)).symm
      · exact (LiftCoords.integerLift_encodedDigit_eq G hk (.inr j)).symm
    have hLoc2 : Loc (G.largeRecursionAtLevel k) := by
      rw [← G.integerLift_reduce_level hk.le]
      exact (G.reduce_level_nondegenerate hk.le).1.comp (lift2 (w.galoisConjugateBasis 1))
    have hDistBound : prob (fun o => G.largeRecursionAtLevel k o ≠ w.galoisIntegerLift 1 (G.X k) o +
        ((G.s : ℕ) : 𝓞 L) * w.galoisIntegerLift 1 (LiftCoords.encodedDigit G k (.inr zeroIdx)) o) ≤ sc.τ / 4 := by
      have e : w.galoisIntegerLift 1 (LiftCoords.encodedDigit G k (.inr zeroIdx)) = G.largeRecursionAtLevel (k + 1) := by
        show (fun ω => lift2 (w.galoisConjugateBasis 1) (LiftCoords.encodedDigit G k (.inr zeroIdx) ω)) = _
        rw [LiftCoords.integerLift_encodedDigit_eq G hk]
        simp only [LiftCoords.stepIndex, Sum.elim_inr, hj0, add_zero, ChainGluingData.digitPrefix]
        rw [if_neg (by omega)]
      rw [e]
      exact (G.digit_recurrence_prob_le hk).trans (ChainPerturbation.card_div_u_le_tau_div_four hF)
    rw [hVectorElimEq] at hx hx'
    rw [dist_comm]
    exact hR sc g hF.width_params_exist hPLeT (Fin k) (Fin (G.n - k)) zeroIdx hcard (component2 (G.n - 1 - k))
      (fun i => C.S (G.n - G.insertIndex k i.1) i.2) (fun _ _ => C.hPointwiseEq3 _ _ _) hf
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 hOutside hExpLe hOtherShift
      (G.stepModulus k) (LiftCoords.PrefixSpace G k) (LiftCoords.TailSpace G k) (G.X k) (LiftCoords.low G k) (LiftCoords.high G k)
      (ChainPerturbation.card_step_space_le_exp hF k) (ChainPerturbation.card_auxiliary_space_le_exp hF k) hShiftAux
      (LiftCoords.familyModulus G k) (LiftCoords.encodedDigit G k) (LiftCoords.nondegenerate_splitValues G hk) (LiftCoords.splitValues_inl_determinedBy_low G hk)
      (LiftCoords.splitValues_inr_determinedBy_high G hk) (fun γ => ⟨ChainPerturbation.pow_mul_pow_le_auxiliary_bound hF hk γ, ChainPerturbation.card_mul_log_auxiliary_bound_le hF hk γ⟩)
      (fun P hP => ChainPerturbation.exists_step_conjugates_near_residues hF hk hP) (ChainPerturbation.auxiliary_bound_inr_zero_mul_pow_le_iterated hF hk zeroIdx hj0) (ChainPerturbation.card_mul_log_iterated_bound_le hF k)
      0 ((G.s : ℕ) : 𝓞 L) hMapShiftZero hMapShiftSZero (ChainPerturbation.log_one_add_house_zero_le hF) (ChainPerturbation.log_one_add_house_s_le hF hk)
      (w.galoisIntegerLift 1 (G.X k)) (G.largeRecursionAtLevel k) hLoc hLoc2 (hDistBound2 _) hDistBound x x' hx hx'
  · have vS : ∀ v : SampleDomain → 𝓞 L, G.replaceFamily (scaledResidueLiftFamily w G c' G.R) k v =
        fun α => α.elim v fun γ => w.galoisIntegerLift 1 (LiftCoords.encodedSmall G c' k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (LiftCoords.integerLift_encodedSmall_eq G hc' hk (.inl a)).symm
      · exact (LiftCoords.integerLift_encodedSmall_eq G hc' hk (.inr j)).symm
    have hEntryEq3 : scaledResidueLiftFamily w G c' G.R k = G.small (G.scaledTop c') k := by
      simp only [scaledResidueLiftFamily, if_neg (show k ≠ G.n by omega)]
      rfl
    have hSmallLoc : Loc (G.small (G.scaledTop c') k) := by
      rw [← G.integerLift_coordReduce_small hc' hk]
      exact (G.nondegenerate_coordReduce_small hc' hk).1.comp (lift2 (w.galoisConjugateBasis 1))
    have hMapShiftPiZero : p₀.1.ι (component2 (G.n - 1 - k) •
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L))) = 0 := by
      split_ifs
      · exact hF.hBound28 k hk
      · rw [smul_mul', map_mul, hF.hBound28 k hk, zero_mul]
    have hSmallDist : prob (fun o => G.small (G.scaledTop c') k o ≠ w.galoisIntegerLift 1 (G.X k) o +
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) * w.galoisIntegerLift 1 (LiftCoords.encodedSmall G c' k (.inr zeroIdx)) o) ≤
        sc.τ / 4 := by
      have e : w.galoisIntegerLift 1 (LiftCoords.encodedSmall G c' k (.inr zeroIdx)) = G.smallWithTop c' k (k + 1) := by
        show (fun ω => lift2 (w.galoisConjugateBasis 1) (LiftCoords.encodedSmall G c' k (.inr zeroIdx) ω)) = _
        rw [LiftCoords.integerLift_encodedSmall_eq G hc' hk]
        simp only [LiftCoords.stepIndex, Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (FiniteProbability.prob_mono fun o h => ?_) ((G.small_recurrence_prob_le hc' hk).trans (ChainPerturbation.one_div_u_le_tau_div_four hF))
      by_cases h1 : k + 1 < G.n
      · simp only [ChainGluingData.smallWithTop, if_neg (show ¬ k + 1 < k by omega), if_neg (show k + 1 ≠ G.n by omega),
          if_pos h1] at h
        exact h
      · have h2 : k + 1 = G.n := by omega
        simp only [ChainGluingData.smallWithTop,  if_neg (show ¬ k + 1 < k by omega), if_pos h2, if_neg h1] at h
        have e2 : G.small (G.scaledTop c') (k + 1) o = (c' : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (G.R o) := by
          simp only [ChainGluingData.small, show G.n - (k + 1) = 0 by omega, ChainGluingData.descendFromTop, ChainGluingData.scaledTop]
        rw [e2]
        intro h'
        apply h
        rw [h']
        ring
    rw [hEntryEq3] at hx'
    rw [vS] at hx hx'
    rw [dist_comm]
    exact hR sc g hF.width_params_exist hPLeT (Fin k) (Fin (G.n - k)) zeroIdx hcard (component2 (G.n - 1 - k))
      (fun i => C.S (G.n - G.insertIndex k i.1) i.2) (fun _ _ => C.hPointwiseEq3 _ _ _) hf
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 hOutside hExpLe hOtherShift
      (G.stepModulus k) (LiftCoords.PrefixSpace G k) (LiftCoords.TailSpace G k) (G.X k) (LiftCoords.low G k) (LiftCoords.high G k)
      (ChainPerturbation.card_step_space_le_exp hF k) (ChainPerturbation.card_auxiliary_space_le_exp hF k) hShiftAux
      (LiftCoords.familyModulusWithTop G k) (LiftCoords.encodedSmall G c' k) (LiftCoords.nondegenerate_cutValues G hc' hk)
      (LiftCoords.cutValues_inl_determinedBy_low G c' hk) (LiftCoords.cutValues_inr_determinedBy_high G c' hk)
      (fun γ => ⟨ChainPerturbation.pow_mul_pow_le_step_bound hF hk γ, ChainPerturbation.card_mul_log_step_bound_le hF hk γ⟩)
      (fun P hP => ChainPerturbation.exists_near_residues_of_zero_or_one hF hc' hk hP) (ChainPerturbation.step_bound_inr_zero_mul_pow_le_iterated hF hk zeroIdx hj0) (ChainPerturbation.card_mul_log_iterated_bound_le hF k)
      0 (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) hMapShiftZero hMapShiftPiZero (ChainPerturbation.log_one_add_house_zero_le hF)
      (ChainPerturbation.log_one_add_house_conditional_pi_le hF hk hc')
      (w.galoisIntegerLift 1 (G.X k)) (G.small (G.scaledTop c') k) hLoc hSmallLoc (hDistBound2 _) hSmallDist x x' hx hx'

theorem exists_uniform_residue_step_bound (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : Setup2 L) (cp : PermutingSymmetry w.toExt) (p₀ : Place2 L)
    (S : ImportedHeightTransferSite w.toLocalExpansionData cp p₀) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (component2 : ℕ → (L ≃ₐ[ℚ] L)) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (m : ℕ)
    (C : RectangleRefinementChain g m G.n component2 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (depth6 : ℕ) (B : ℝ) (ℛ : RealizationSystem w sc depth6 B),
    1 ≤ m → m ≤ sc.n → RectanglePerturbationBound c₀ w S → GluingChainConditions w G c (InfiniteDepthScaling.depth sc m) g p₀ component2 →
    (∀ r ≤ G.n, ShiftChainCondition w sc depth6 B m (C.weight3 r)) →
    (∀ k < G.n, IsAdmissibleExtension w sc m (G.stepModulus k) ∧ IsAdmissibleExtension w sc m (G.M k)) → ∀ k < G.n,
      (∀ x x' : w.W.M.F, w.IsGoodCombinedPoint (InfiniteDepthScaling.depth sc m) (splitWeightProfile G C k) (G.replaceFamily G.largeRecursionAtLevel k (w.galoisIntegerLift 1 (G.X k))) x →
        w.IsGoodCombinedPoint (InfiniteDepthScaling.depth sc m) (splitWeightProfile G C k) (G.replaceFamily G.largeRecursionAtLevel k (G.largeRecursionAtLevel k)) x' →
        dist (S.nu2 (g.β.toNNReal • x')) (S.nu2 (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
      ∀ residueVector : SampleDomain → ResidueVector w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (residueVector = G.R ∨ ∃ j < G.N, residueVector = G.modulus5 j) →
      ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
        ∀ x x' : w.W.M.F, w.IsGoodCombinedPoint (InfiniteDepthScaling.depth sc m) (splitWeightProfile G C k) (G.replaceFamily (scaledResidueLiftFamily w G c' residueVector) k (w.galoisIntegerLift 1 (G.X k))) x →
        w.IsGoodCombinedPoint (InfiniteDepthScaling.depth sc m) (splitWeightProfile G C k) (G.replaceFamily (scaledResidueLiftFamily w G c' residueVector) k ((scaledResidueLiftFamily w G c' residueVector) k)) x' →
        dist (S.nu2 (g.β.toNNReal • x')) (S.nu2 (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  refine ⟨c₀, fun w cp p₀ S sc g component2 G m C depth6 B ℛ hm1 hmn hR hF _ _ k hk => ?_⟩
  have hdn : m ≤ (InfiniteDepthScaling.depth sc m).n := by
    show m ≤ max 1 (min m sc.n)
    omega
  refine ⟨(dist_le_of_distinguished_residue hR (sc := InfiniteDepthScaling.depth sc m) (C := C) hF hdn hk).1, fun residueVector hParameter c' hc' x x' hx hx' => ?_⟩
  rcases hParameter with rfl | ⟨j, hj, rfl⟩
  · exact (dist_le_of_distinguished_residue hR (sc := InfiniteDepthScaling.depth sc m) (C := C) hF hdn hk).2 c' hc' x x' hx hx'
  · have hIndexUnchanged : ∀ α, (swapAuxResidue G j hj).insertIndex k α = G.insertIndex k α := by
      intro α; rcases α with _ | a | b <;> rfl
    have e1 : splitWeightProfile (swapAuxResidue G j hj) C k = splitWeightProfile G C k := by
      funext i
      obtain ⟨α, τ⟩ := i
      first
        | (rcases α with _ | a | b <;> rfl)
        | (show C.weight3 ((swapAuxResidue G j hj).n - (swapAuxResidue G j hj).insertIndex k α) τ = C.weight3 (G.n - G.insertIndex k α) τ
           rw [hIndexUnchanged]; rfl)
    have hEntryEq3 : ∀ t i, (swapAuxResidue G j hj).descendFromTop t i = G.descendFromTop t i := by
      intro t i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [ChainGluingData.descendFromTop, ChainGluingData.descendFromTop, ih]; rfl
    have e2 : scaledResidueLiftFamily w (swapAuxResidue G j hj) c' (swapAuxResidue G j hj).R = scaledResidueLiftFamily w G c' (G.modulus5 j) := by
      funext i
      show (if i = G.n then w.galoisIntegerLift 1 (G.modulus5 j) else (swapAuxResidue G j hj).descendFromTop (intMulGaloisIntegerLift w c' (G.modulus5 j)) (G.n - i)) =
        (if i = G.n then w.galoisIntegerLift 1 (G.modulus5 j) else G.descendFromTop (intMulGaloisIntegerLift w c' (G.modulus5 j)) (G.n - i))
      rw [hEntryEq3]
    have hXUnchanged : (swapAuxResidue G j hj).X k = G.X k := rfl
    have hVectorMapUnchanged : ∀ v x, (swapAuxResidue G j hj).replaceFamily v k x = G.replaceFamily v k x := by
      intro v x; funext α; rcases α with _ | a | b <;> rfl
    have h := (dist_le_of_distinguished_residue hR (sc := InfiniteDepthScaling.depth sc m) (G := swapAuxResidue G j hj) (C := C) (chain_conditions_swap_aux_residue hF j hj) hdn hk).2 c' hc'
    rw [← e2, ← hXUnchanged, ← hVectorMapUnchanged, ← e1] at hx
    rw [← e2, ← hVectorMapUnchanged, ← e1] at hx'
    exact h x x' hx hx'

end ZetaTheory.SmallDigitFold.RenamingApprox
