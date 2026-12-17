/- Reading edition
Establishes box-sum distance inequalities, balanced shift-addition maps, and modular tail
probability bounds to prove controlled approximation for reweighted shift-added stacked
graded families.
-/

module

public import P.Zeta.D.DominatedValuationPredicate
public import P.Analytic.N.NineModulePublicReexport
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.A.ActionTransferLemmas
public import P.Zeta.S.ShiftStabilityOfApproximants
public import P.Zeta.N.NestedModulusComparison
public import P.ZeroEstimates.C.CombinedApproximantStabilityAndGramBounds
public import P.ZeroEstimates.E.EntropyBoundsForPartitionPerturbations
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.Auxiliary.U.UniformCoordinateCouplings
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.V.VanishingWeightShiftStability
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
public import P.ZeroEstimates.C.ConeDistanceAndToleranceTransfer

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFamilyApprox.ProfileLayerDecomposition

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable (w : ZeroEstimates.Setup2)

private theorem dist_partition_sums_le_entropy_error {sc : InfiniteDepthScaling} {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc q a) (J' : w.VanishingWeights sc q' a) {Δ : Type} [Fintype Δ] {c : SampleDomain → Δ} (hc : Loc c)
    (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T) {X' : SampleDomain → ZMod q'} (hX' : Uniform2 X')
    (hIndepXPrimeC : Indep X' c) (κ : Δ → ℤ) {X : SampleDomain → ZMod q} (hX : Uniform2 X) {τ₀ : ℝ} (hSmallTermBound : τ₀ + sc.τ ≤ 1 / 2)
    (hpr : prob (fun o => lift2 X o ≠ κ (c o) + lift2 X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ partitionValue w.A.toEquivariantModel c) (J'.Y X' ⊞₂ partitionValue w.A.toEquivariantModel c) ≤
      50 * sc.e + 4 * entropyScale (τ₀ + sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.tauPos
  have hqPrimePos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hDistEventually : sc.ω.ForMostGoodPrimes (1 / 2) fun P =>
      dist (w.A.restrictValue P (J.Y X) ⊞₂ w.A.restrictValue P (partitionValue w.A.toEquivariantModel c))
        (w.A.restrictValue P (J'.Y X') ⊞₂ w.A.restrictValue P (partitionValue w.A.toEquivariantModel c)) ≤ 2 * sc.e + 4 * entropyScale (τ₀ + sc.τ) sc.T := by
    have n₁ : sc.ω.ForMostGoodPrimes sc.e _ := J.names X hX
    have n₂ : sc.ω.ForMostGoodPrimes sc.e _ := J'.names X' hX'
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω n₁ n₂)
      (by linarith [le_trans sc.power_bound (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_T)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hnLogPLeT : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 hPLeY) (Nat.cast_nonneg _)).trans sc.depthBound2
    obtain ⟨E', hShiftNondeg, hIndep, hEPos, -⟩ := exists_indep_approximate_shift_reduction hX' hIndepXPrimeC (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    have hRatioLe : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hqPrimePos]
      push_cast
      have hPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeY _
      linarith only [hPowLeYPow, J'.hat]
    obtain ⟨E, hESpec⟩ : ∃ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have hIndepShift := Indep.shearMatrix hShiftNondeg hIndep (fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
    have hENondeg : Uniform2 E := by rw [hESpec]; exact hIndepShift.1
    have hApprox : IsApproximateReduction (sc.τ / 10) E (fun o => κ (c o) + lift2 X' o) := by
      refine ⟨hENondeg, ?_⟩
      refine le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono (A := fun ω => E ω ≠ project2 ((P : ℕ) ^ sc.n) (fun o => κ (c o) + lift2 X' o) ω)
        (B := fun ω => E' ω ≠ project2 ((P : ℕ) ^ sc.n) (lift2 X') ω) fun ω hA hB => hA ?_) (by linarith)
      simp only [project2] at hB ⊢
      rw [hESpec]
      beta_reduce
      rw [hB]
      push_cast
      ring
    obtain ⟨E₀, hE0Approx⟩ := J.exists_nondegenerate_approx2 w hX P hP
    have hE0ApproxShift : IsApproximateReduction (sc.τ / 10 + τ₀) E₀ (fun o => κ (c o) + lift2 X' o) := IsApproximateReduction.mono_of_prob_ne hE0Approx hpr
    have hMismatchBound : prob (fun ω => E₀ ω ≠ E ω) ≤ τ₀ + sc.τ := (IsApproximateReduction.disagreement_le_add2 hE0ApproxShift hApprox).trans (by linarith)
    have hcf := w.dist_cone_le_of_prob_ne P J.toBoundedStep J.le_one (IsApproximateReduction.exists_uniform_multiplier_of_lifts hE0Approx) hENondeg hMismatchBound hSmallTermBound hnLogPLeT
    have hApproxPrime : IsApproximateReduction sc.τ E' (lift2 X') := ⟨hShiftNondeg, by linarith⟩
    have d₁ := h₁ E₀ (IsApproximateReduction.mono hE0Approx (by linarith))
    have d₂ := h₂ E' hApproxPrime
    have hcone : w.cone2 P sc.n a E ⊞₂ partitionValue (w.A.res P) c = w.cone2 P sc.n a E' ⊞₂ partitionValue (w.A.res P) c := by
      simp only [Setup2.cone2, h7, ↓reduceDIte]
      rw [← (w.core P).pushforward_partitionElement hc, ← (w.core P).pushforward_add, ← (w.core P).pushforward_add]
      congr 1
      have hs := ZeroEstimates.Cone.layeredDigitSum_shift_absorbed (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.toBoundedStep
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) hShiftNondeg hIndep
      simp only [one_smul] at hs
      rw [hESpec]
      exact hs
    rw [reduce_partitionElement P hc]
    calc dist (w.A.restrictValue P (J.Y X) ⊞₂ partitionValue (w.A.res P) c) (w.A.restrictValue P (J'.Y X') ⊞₂ partitionValue (w.A.res P) c)
        ≤ dist (w.A.restrictValue P (J.Y X) ⊞₂ partitionValue (w.A.res P) c) (w.cone2 P sc.n a E₀ ⊞₂ partitionValue (w.A.res P) c) +
          dist (w.cone2 P sc.n a E₀ ⊞₂ partitionValue (w.A.res P) c) (w.cone2 P sc.n a E ⊞₂ partitionValue (w.A.res P) c) +
          dist (w.cone2 P sc.n a E ⊞₂ partitionValue (w.A.res P) c) (w.A.restrictValue P (J'.Y X') ⊞₂ partitionValue (w.A.res P) c) :=
          dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * entropyScale (τ₀ + sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
            rw [dist_self]; exact add_le_add d₁ le_rfl
          · refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
            rw [dist_self]; exact add_le_add hcf le_rfl
          · rw [hcone]
            refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * entropyScale (τ₀ + sc.τ) sc.T := by ring
  have hH : H c ≤ sc.G := by
    have h1 := entropy_le_log_card hc
    have h2 : Real.log (Fintype.card Δ) ≤ sc.T := by
      rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith [sc.hundred_le_T]
      · calc Real.log (Fintype.card Δ) ≤ Real.log (Real.exp sc.T) :=
              Real.log_le_log (by exact_mod_cast h0) hcard
          _ = sc.T := Real.log_exp _
    linarith [sc.threshold_le_half]
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_T sc.threshold_le_half
  have he : 0 < sc.e := sc.tPowInvPos
  have he1 : sc.e ≤ 1 := le_trans sc.power_bound (by rw [div_le_one (by linarith [sc.hundred_le_T])]; linarith [sc.hundred_le_T])
  have hF0 : (partitionValue w.A.toEquivariantModel c).mean2 = 0 := (w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSqrtSq : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := pathApprox_partitionElement w hc hsq he he1 (by rw [hSqrtSq]; exact hH)
  rw [hSqrtSq] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.dist_boxAdd_le_of_most_reductions sc (J.approx X hX) (J'.approx X' hX') hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) hDistEventually
  linarith


end ZetaTheory.GradedFamilyApprox.ProfileLayerDecomposition

namespace ZetaTheory.GradedFamilyApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem dist_foldr_box_add_le_sum_dist {A : ArithmeticModel} {ι : Type} (l : List ι) (u v : ι → A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

private theorem dist_finset_box_sum_le_sum_dist17 {A : ArithmeticModel} {ι : Type} (s : Finset ι) (u v : ι → A.M.F) :
    dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  exact dist_foldr_box_add_le_sum_dist _ _ _

theorem isBalancedMap_coord_add_val {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] :
    isBalancedMap (fun z : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) => liftAdd z.1 z.2) := by
  intro c
  have e : {z : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) // liftAdd z.1 z.2 = c} ≃ (∀ α, ZMod (Q α)) :=
    { toFun := fun z => z.1.2
      invFun := fun b => ⟨(fun α => c α - ((b α).val : ZMod (Q₀ α)), b), by
        funext α; simp [liftAdd]⟩
      left_inv := by
        rintro ⟨⟨W, b⟩, h⟩
        subst h
        ext α <;> simp [liftAdd]
      right_inv := fun b => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private theorem is_balanced_map_add_cast_val (M m : ℕ) [NeZero M] [NeZero m] :
    isBalancedMap (fun z : ZMod M × ZMod m => z.1 + ((z.2.val : ℕ) : ZMod M)) := by
  intro c
  have e : {z : ZMod M × ZMod m // z.1 + ((z.2.val : ℕ) : ZMod M) = c} ≃ ZMod m :=
    { toFun := fun z => z.1.2
      invFun := fun d => ⟨(c - ((d.val : ℕ) : ZMod M), d), by simp⟩
      left_inv := by
        rintro ⟨⟨x, d⟩, h⟩
        subst h
        simp
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private def piProdZModEquiv (Q₀ Q : σ → ℕ) : (∀ α, ZMod (Q₀ α) × ZMod (Q α)) ≃ (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) where
  toFun f := (fun α => (f α).1, fun α => (f α).2)
  invFun p := fun α => (p.1 α, p.2 α)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem upper_tail_le_div_of_nondegenerate {M m : ℕ} [NeZero M] (hmM : m ≤ M) {W : SampleDomain → ZMod M} (hW : Uniform2 W) :
    prob (fun o => M - m ≤ (W o).val) ≤ (m : ℝ) / M := by
  classical
  have h := AuxiliaryTheory.GrowthScaleModels.UniformCoordinates.prob_mem_le_card_ratio hW (Finset.univ.filter fun c : ZMod M => M - m ≤ c.val)
  have hc : (Finset.univ.filter fun c : ZMod M => M - m ≤ c.val).card ≤ m := by
    have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun c : ZMod M => M - m ≤ c.val)
      (t := Finset.Ico (M - m) M) ZMod.val (fun c hc => by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
        simp only [Finset.coe_Ico, Set.mem_Ico]
        exact ⟨hc, ZMod.val_lt c⟩) (ZMod.val_injective M).injOn
    simpa [Nat.card_Ico, Nat.sub_sub_self hmM] using this
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.card] at h
  refine h.trans ?_
  gcongr

theorem controlledApprox_modulus_change (_hT : isAdmissible2 sc) (hCardSigmaLe : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q₀ Q : σ → ℕ}
    [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (hLogBaseQLe : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J₀ : ∀ α, w.VanishingWeights sc (Q₀ α) (a α))
    (J : ∀ α, w.VanishingWeights sc (Q α) (a α)) :
    ControlledApprox (reweight 1 Prod.fst (comap2 _ (isBalancedMap_coord_add_val (Q₀ := Q₀) (Q := Q)) (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData)))
      (reweight 1 Prod.fst (comap2 Prod.snd snd_isBalanced (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)))
      (Fintype.card σ * (50 * sc.e + 4 * entropyScale (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T)) := by
  intro Z hZ
  have one : ∀ x : w.A.M.F, (1 : ℝ≥0) • x = x := fun x => by simp
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTFourPos : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hU : Uniform2 fun ω α => ((Z ω).1 α, (Z ω).2 α) :=
    Uniform2.comp hZ (PrimeCoordinates.uniform_fibers_equiv (piProdZModEquiv Q₀ Q).symm)
  obtain ⟨hV1, hVRest⟩ := nondegenerate_family_iff.1 hU
  have hFstNondeg : ∀ α, Uniform2 fun ω => (Z ω).1 α := fun α => (nondegenerate_pair_iff.1 (hV1 α)).1
  have hbu : ∀ α, Uniform2 fun ω => (Z ω).2 α := fun α => (nondegenerate_pair_iff.1 (hV1 α)).2.1
  have hIndepComp : ∀ α, Indep (fun ω => (Z ω).1 α) (fun ω => (Z ω).2 α) := fun α => (nondegenerate_pair_iff.1 (hV1 α)).2.2
  have hSumNondeg : ∀ α, Uniform2 fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)) := fun α =>
    Uniform2.comp (hV1 α) (is_balanced_map_add_cast_val (Q₀ α) (Q α))
  have hQLeQZero : ∀ α, Q α ≤ Q₀ α := fun α => by
    have h1 : (Q α : ℝ) ≤ Q α * sc.T ^ 4 := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by linarith))
    exact_mod_cast h1.trans (hQ α)
  have hDistBound : ∀ α, dist ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) ⊞₂
        partitionValue w.A.toEquivariantModel (fun ω => (Z ω).1 α))
      ((J α).Y (fun ω => (Z ω).2 α) ⊞₂ partitionValue w.A.toEquivariantModel (fun ω => (Z ω).1 α)) ≤
      50 * sc.e + 4 * entropyScale (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := fun α => by
    have hcard : (Fintype.card (ZMod (Q₀ α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]
      have hQPos9 : (0 : ℝ) < Q₀ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      rw [← Real.exp_log hQPos9]
      refine Real.exp_le_exp.2 ((hLogBaseQLe α).trans ?_)
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _
    have hSmallTermBound : 2 * (sc.T ^ 4)⁻¹ + sc.τ ≤ 1 / 2 := by
      have he := sc.tPowInvPos
      have he1 := sc.e_le_one_hundredth
      have hτ := sc.tauBound2
      have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have h2 : (sc.e / sc.T) ^ 4 ≤ 1 / 100 := by
        have h3 : sc.e / sc.T ≤ 1 / 100 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        calc (sc.e / sc.T) ^ 4 ≤ (sc.e / sc.T) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) h1 (by norm_num)
          _ ≤ 1 / 100 := by rw [pow_one]; exact h3
      have h4 : (sc.T ^ 4)⁻¹ ≤ 1 / 100 := by
        rw [inv_le_comm₀ hTFourPos (by norm_num)]
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hHundredLeT 4]
      linarith
    have hpr : prob (fun o => lift2 (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) o ≠
        (fun c : ZMod (Q₀ α) => (c.val : ℤ)) ((Z o).1 α) + lift2 (fun ω => (Z ω).2 α) o) ≤ 2 * (sc.T ^ 4)⁻¹ := by
      refine (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono (B := fun o => Q₀ α - Q α ≤ ((Z o).1 α).val) fun o h => ?_).trans
        ((upper_tail_le_div_of_nondegenerate (hQLeQZero α) (hFstNondeg α)).trans ?_)
      · by_contra hlt
        push Not at hlt
        apply h
        have hb : (((Z o).2 α).val : ℕ) < Q α := ZMod.val_lt _
        have hb' : ((((((Z o).2 α).val : ℕ) : ZMod (Q₀ α))).val) = ((Z o).2 α).val :=
          ZMod.val_cast_of_lt (lt_of_lt_of_le hb (hQLeQZero α))
        simp only [lift2]
        rw [ZMod.val_add_of_lt (by rw [hb']; omega), hb']
        push_cast
        ring
      · have hQPos9 : (0 : ℝ) < Q₀ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        rw [div_le_iff₀ hQPos9]
        have h5 : (Q α : ℝ) ≤ (sc.T ^ 4)⁻¹   * Q₀ α := by
          rw [inv_mul_eq_div, le_div_iff₀    hTFourPos]; exact hQ α
        nlinarith [inv_nonneg.2 hTFourPos.le]
    exact ProfileLayerDecomposition.dist_partition_sums_le_entropy_error w (J₀ α) (J α) (hFstNondeg α).1 hcard (hbu α) (hIndepComp α).symm
      (fun c : ZMod (Q₀ α) => (c.val : ℤ)) (hSumNondeg α) hSmallTermBound hpr
  have hFstFamily : mutuallyIndep fun α ω => (Z ω).1 α := mutuallyIndep_comp hVRest fun α => Prod.fst
  have hPartitionEq : partitionValue w.A.toEquivariantModel (fun ω => (Z ω).1) =
      coneSum Finset.univ fun α => partitionValue w.A.toEquivariantModel (fun ω => (Z ω).1 α) := by
    have h := partition_subfamily_eq_mixRows w.A.toEquivariantModel ⟨(2 : ℚ), by norm_num, by norm_num⟩ hFstFamily (fun α => (hFstNondeg α).1)
      (e := id) Function.injective_id
    refine h.trans ?_
    unfold ZeroEstimates.mixRows
    refine finsetBoxSum_congr fun α _ => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  have hF : ∀ α, (partitionValue w.A.toEquivariantModel (fun ω => (Z ω).1 α)).mean2 = 0 ∧
      Invariant2 (fun ω => ((Z ω).1 α, (Z ω).2 α)) (partitionValue w.A.toEquivariantModel (fun ω => (Z ω).1 α)) := fun α =>
    ⟨firstMoment_partitionElement _ (hFstNondeg α).1, (partitionElement_fixedByStabilizer (hFstNondeg α).1).mono fun ω ω' h => congrArg Prod.fst h⟩
  have hJ₀ : ∀ α, ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))).mean2 = 0 ∧
      Invariant2 (fun ω => ((Z ω).1 α, (Z ω).2 α))
        ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))) := fun α =>
    ⟨(J₀ α).toRationalApproximantFamily.mean _ (hSumNondeg α), ((J₀ α).toRationalApproximantFamily.fix _ (hSumNondeg α)).mono fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]⟩
  have hSndMoment : ∀ α, ((J α).Y (fun ω => (Z ω).2 α)).mean2 = 0 ∧
      Invariant2 (fun ω => ((Z ω).1 α, (Z ω).2 α)) ((J α).Y (fun ω => (Z ω).2 α)) := fun α =>
    ⟨(J α).toRationalApproximantFamily.mean _ (hbu α), ((J α).toRationalApproximantFamily.fix _ (hbu α)).mono fun ω ω' h => congrArg Prod.snd h⟩
  have hSplitJZero := splitPowerCoordinates hVRest hJ₀ hF
  have r1 := splitPowerCoordinates hVRest hSndMoment hF
  change dist (coneSum Finset.univ (fun α => (J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))) ⊞₂
      (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun ω => (Z ω).1))
    (coneSum Finset.univ (fun α => (J α).Y (fun ω => (Z ω).2 α)) ⊞₂
      (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun ω => (Z ω).1)) ≤ _
  rw [one, hPartitionEq, hSplitJZero.1, r1.1]
  refine (dist_finset_box_sum_le_sum_dist17 _ _ _).trans ?_
  calc ∑ α ∈ Finset.univ, dist ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) ⊞₂
          partitionValue w.A.toEquivariantModel (fun ω => (Z ω).1 α))
        ((J α).Y (fun ω => (Z ω).2 α) ⊞₂ partitionValue w.A.toEquivariantModel (fun ω => (Z ω).1 α))
      ≤ ∑ _α : σ, (50 * sc.e + 4 * entropyScale (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) :=
        Finset.sum_le_sum fun α _ => hDistBound α
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ZetaTheory.GradedFamilyApprox
