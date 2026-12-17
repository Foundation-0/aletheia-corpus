/- Reading edition
Bounds the Gram pairing of a saturated transfer certificate with a partition element by a
sum of pair-restricted pairings plus an inverse scale power and logarithmic square-root
error term.
-/

module
public import P.Zeta.P.PairRestrictionAndBandProfile
public import P.Zeta.P.PairedBoxSplittingAndShears
public import P.Zeta.S.SplitPartitionPairingsAndErrors
public import P.Zeta.C.ChartFiberAverageEstimates
public import P.Zeta.B.BalancedStackFilteredShift
public import P.Zeta.S.ShiftedCellGramSmallness
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.GradedFamilyTransfer

theorem saturated_gram_le_sum_pairs (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, TransferCertificate.admissiblePoint ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) →
      pairing2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y
               (fun o => liftAdd (B' o) (Z o))) (partitionValue w.A.toEquivariantModel B') ≤
        ∑ π, pairing2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v =>
              shearedFamily singlePairEquiv (fun i => (J (pairCoord3 e π i)).toRationalApproximantFamily.toStructuralData) (ν v)).Y
              (fun o => liftAdd (fun i => B' o (pairCoord3 e π i)) (fun i => Z o (pairCoord3 e π i))))
            (partitionValue w.A.toEquivariantModel fun o i => B' o (pairCoord3 e π i)) +
          (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ' := by
  classical
  obtain ⟨cf, hcf⟩ := ZetaTheory.SelectedCoordinatePairs.gram_shifted_cell_partition_small hS (c₁ + 2)
  refine ⟨max cf (c₁ + 10), ?_⟩
  intro c hc w sc g hBalance hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hLoLe J k ν hν hKCube hkLeT
    hNuAbsLe2 σ' hσ' hSigmaAux7 hHiLe4 hΛ R hR1 hSqrtLe12 s hCoeffBound15 hs B' Z hNondegPair11
  have hCfLe2 : cf ≤ c := le_trans (le_max_left _ _) hc
  have hCOneAddLe : c₁ + 10 ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  set J' : ∀ α, StructuralData w (ZMod (Q α)) := fun α => (J α).toRationalApproximantFamily.toStructuralData with hJ'
  set X : SampleDomain → Box Q := fun o => liftAdd (B' o) (Z o) with hXDef5
  have hX : Uniform2 X := TransferCertificate.nondegenerate_comp_balanced shiftAdd_isBalanced (pair2 B' Z) hNondegPair11
  set splitFamily := fun o => split e Q (X o) with hSplitEq
  have hXs : Uniform2 splitFamily := nondegenerate_split_family e Q hX
  obtain ⟨hSplitFst, hSplitIndep⟩ := (nondegenerate_family_iff (E := fun x o => splitFamily o x)).mp hXs

  set t : ℝ≥0 := σ' with htDef2
  have ht : 0 < t := lt_of_lt_of_le one_pos hσ'
  have hOneLeSmallT : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hσ'
  have hCardSplit : Fintype.card σ = 2 * Fintype.card Pl + Fintype.card Rest := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hn : Fintype.card (Pl ⊕ Rest) = Fintype.card Pl + Fintype.card Rest := Fintype.card_sum
  have hCardLe : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := hC.card_le
  have hTOneHundredthLeT : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hSumCardLe : (Fintype.card (Pl ⊕ Rest) : ℝ) ≤ Fintype.card σ := by
    rw [hn, hCardSplit]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)]
  have hSumCardLeT : (Fintype.card (Pl ⊕ Rest) : ℝ) ≤ sc.T := le_trans hSumCardLe (le_trans hCardLe hTOneHundredthLeT)
  set R' := R / Fintype.card (Pl ⊕ Rest) with hRPrimeDef2
  have hMulLe : Fintype.card (Pl ⊕ Rest) * R' ≤ R := Nat.mul_div_le R _
  have hRLe : R' ≤ R := Nat.div_le_self R _
  have hTransfer : ∀ v x, TransferCertificate.HasUniformBoundedApproximation (rounding_balance_identity e J' (ν v) x) (R' / t) (2 * sc.e) := by
    intro v x
    have hn1 : 1 ≤ Fintype.card (Pl ⊕ Rest) := Fintype.card_pos_iff.mpr ⟨x⟩
    exact split_family_witt_filtered_shifted e J (ν v) x ht (twice_scale_le_nat_div hT sc.threshold_le_half hOneLeSmallT hn1 hSumCardLeT hR1)
  have hKPos : 0 < k := by omega
  have hpi := TransferCertificate.averaged_stack_close hν hCoeffBound15 hKPos ht hMulLe (fun v => rounding_balance_identity e J' (ν v)) hTransfer splitFamily hXs
  set cc : Pl ⊕ Rest → w.A.M.F := fun x =>
    (TransferCertificate.averagedStructuralData hν (s, 1) t R' fun v => rounding_balance_identity e J' (ν v) x).Y fun o => splitFamily o x with hcc
  set pointMap : Pl ⊕ Rest → w.A.M.F := Sum.elim
      (fun π => (TransferCertificate.averagedStructuralData hν (s, 1) t R fun v => rounding_balance_identity e J' (ν v) (Sum.inl π)).Y fun o => splitFamily o (Sum.inl π))
      (fun i => (J' (e (Sum.inr i))).Y fun o => splitFamily o (Sum.inr i)) with hDegreeLe
  have hcd : ∀ x, dist (cc x) (pointMap x) ≤
      Sum.elim (fun _ => 4 * (2 * sc.e) + 4 / (t : ℝ)) (fun _ => 2 * (2 * sc.e) + 22 / (t : ℝ)) x := by
    rintro (π | i)
    · exact TransferCertificate.averaged_close_of_radius_le hν hCoeffBound15 hKPos ht hRLe (fun v => rounding_balance_identity e J' (ν v) (Sum.inl π))
        (fun v => hTransfer v _) _ (hSplitFst (Sum.inl π))
    · exact TransferCertificate.averaged_const_close hν hCoeffBound15 hKPos ht (J' (e (Sum.inr i))) (hTransfer ⟨0, hKPos⟩ (Sum.inr i)) _
        (hSplitFst (Sum.inr i))
  have hCcSpec : ∀ x, Invariant2 (fun o => splitFamily o x) (cc x) ∧ (cc x).mean2 = 0 := fun x =>
    ⟨(TransferCertificate.averagedStructuralData hν (s, 1) t R' fun v => rounding_balance_identity e J' (ν v) x).fix _ (hSplitFst x),
      (TransferCertificate.averagedStructuralData hν (s, 1) t R' fun v => rounding_balance_identity e J' (ν v) x).mean _ (hSplitFst x)⟩
  have hFixedCentered : ∀ x, Invariant2 (fun o => splitFamily o x) (pointMap x) ∧ (pointMap x).mean2 = 0 := by
    rintro (π | i)
    · exact ⟨(TransferCertificate.averagedStructuralData hν (s, 1) t R fun v => rounding_balance_identity e J' (ν v) (Sum.inl π)).fix _ (hSplitFst _),
        (TransferCertificate.averagedStructuralData hν (s, 1) t R fun v => rounding_balance_identity e J' (ν v) (Sum.inl π)).mean _ (hSplitFst _)⟩
    · exact ⟨(J' (e (Sum.inr i))).fix _ (hSplitFst (Sum.inr i)), (J' (e (Sum.inr i))).mean _ (hSplitFst (Sum.inr i))⟩
  have hFixedSpec := dist_finset_box_sum_le_sum_dist12 hSplitIndep hCcSpec hFixedCentered
  have hLiftSpec := gram_boxSum_partition_eq_split_sum e B' Z hNondegPair11 pointMap hFixedCentered
  have hβ : (1 : ℝ) ≤ g.β * sc.T := by
    have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hOneLeT
    have h2 : sc.T ^ c ≤ g.β := hBalance.2.2.2.1
    nlinarith
  have hBetaTPowLeG4 : (g.β * sc.T) ^ cf ≤ sc.G := le_trans (pow_le_pow_right₀ hβ hCfLe2) hG
  have hGramLe : ∀ i : Rest, pairing2 (pointMap (Sum.inr i)) (partitionValue w.A.toEquivariantModel fun o => split e Q (B' o) (Sum.inr i)) ≤
      (sc.T ^ (c₁ + 2))⁻¹ := by
    intro i
    have hRestNondeg : Uniform2 (pair2 (fun o => B' o (e (Sum.inr i))) (fun o => Z o (e (Sum.inr i)))) := by
      let f : Box Q × Box N →+ ZMod (Q (e (Sum.inr i))) × ZMod (N (e (Sum.inr i))) :=
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e (Sum.inr i))).prodMap
          (Pi.evalAddMonoidHom (fun β => ZMod (N β)) (e (Sum.inr i)))
      have hf : isBalancedMap f := uniform_fibers_surjective_add_hom f (by
        rintro ⟨y₁, y₂⟩
        exact ⟨(Function.update 0 (e (Sum.inr i)) y₁, Function.update 0 (e (Sum.inr i)) y₂), by simp [f]⟩)
      exact TransferCertificate.nondegenerate_comp_balanced hf _ hNondegPair11
    have hN' : (q₀ : ℝ) ^ m * sc.T ^ cf ≤ N (e (Sum.inr i)) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT hCfLe2) (by positivity)) (hC.alphaSizeBound _)
    have hQ' : (N (e (Sum.inr i)) : ℝ) * sc.T ^ 10 ≤ Q (e (Sum.inr i)) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by omega)) (by positivity)) (hC.alphaProductBound _)
    have hLogQLe : Real.log (Q (e (Sum.inr i))) ≤ sc.T / 2 := by linarith [hC.hLogQLe6 (e (Sum.inr i))]
    have key := hcf w sc g (ZeroEstimates.ScaleConditions2.mono hCfLe2 hBalance) hBetaTPowLeG4 q₀ hC.prime hC.baseLeT l L hC.parameter_bounds hC.expLeScaledBase
      (st (e (Sum.inr i))) m hC.depth (hC.toBoundedStep _) (hC.le_one _) (hC.tiles _) (hC.supp _) (N (e (Sum.inr i))) hN'
      (Q (e (Sum.inr i))) hQ' hLogQLe (J (e (Sum.inr i))) _ _ hRestNondeg
    have hCoordEq : shift2 (fun o => B' o (e (Sum.inr i))) (lift2 fun o => Z o (e (Sum.inr i))) = fun o => splitFamily o (Sum.inr i) := by
      funext o
      simp [shift2, lift2, splitFamily, X, split, liftAdd]
    rw [hCoordEq] at key
    exact key

  have hB' : Uniform2 B' := (nondegenerate_pair_iff.mp hNondegPair11).1
  have hBSpec := norm_partition_box_eq_sqrt_log_sum (w := w) B' hB'
  have hLHS := saturated_shear_eq_split_stack e hν (s, 1) t R J' X hX
  have hdist : dist ((TransferCertificate.averagedStructuralData hν (s, 1) t R fun v => StructuralData.stack (rounding_balance_identity e J' (ν v))).Y splitFamily) (coneSum Finset.univ pointMap) ≤
      (2 * (2 * sc.e) + 22 / (t : ℝ)) * Fintype.card (Pl ⊕ Rest) + ∑ x, dist (cc x) (pointMap x) :=
    le_trans (dist_triangle _ (coneSum Finset.univ cc) _) (add_le_add hpi hFixedSpec)
  have hsum : ∑ x, dist (cc x) (pointMap x) ≤ Fintype.card Pl * (4 * (2 * sc.e) + 4 / (t : ℝ)) +
      Fintype.card Rest * (2 * (2 * sc.e) + 22 / (t : ℝ)) := by
    calc ∑ x, dist (cc x) (pointMap x) ≤ ∑ x, Sum.elim (fun _ : Pl => 4 * (2 * sc.e) + 4 / (t : ℝ))
          (fun _ : Rest => 2 * (2 * sc.e) + 22 / (t : ℝ)) x := Finset.sum_le_sum fun x _ => hcd x
      _ = _ := by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hRestSumLe : ∑ i : Rest, pairing2 (pointMap (Sum.inr i)) (partitionValue w.A.toEquivariantModel fun o => split e Q (B' o) (Sum.inr i)) ≤
      Fintype.card Rest * (sc.T ^ (c₁ + 2))⁻¹ := by
    calc _ ≤ ∑ _i : Rest, (sc.T ^ (c₁ + 2))⁻¹ := Finset.sum_le_sum fun i _ => hGramLe i
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hip := abs_inner_sub_le_norm_mul_dist (partitionValue w.A.toEquivariantModel B')
    ((TransferCertificate.averagedStructuralData hν (s, 1) t R fun v => StructuralData.stack (rounding_balance_identity e J' (ν v))).Y splitFamily) (coneSum Finset.univ pointMap)
  rw [hBSpec] at hip
  have hS0 : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α)))
  have hSqrtSqLe : √(∑ α, Real.log (Q α)) ^ 2 ≤ (Fintype.card σ : ℕ) * sc.T := by
    rw [Real.sq_sqrt hS0]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.hLogQLe6 α
      _ = Fintype.card σ * (sc.T / 100) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by nlinarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have hErrLe : 2 * sc.e ≤ 2 * (sc.T ^ c)⁻¹ := by linarith [hBalance.1.1]
  have he0 : 0 ≤ 2 * sc.e := by linarith [sc.tPowInvPos]
  have hMainBound := graded_piece_map_le (p := Fintype.card Pl) (i := Fintype.card Rest) hT hOneLeSmallT he0 hErrLe hCOneAddLe hCardSplit hCardLe
    (Real.sqrt_nonneg _) hSqrtSqLe
  have hSqrtNonneg := Real.sqrt_nonneg (∑ α, Real.log (Q α))
  have hCardSumCast : (Fintype.card (Pl ⊕ Rest) : ℝ) = Fintype.card Pl + Fintype.card Rest := by
    rw [hn]; push_cast; ring
  rw [hCardSumCast] at hdist
  have hGramSumEq : pairing2 (coneSum Finset.univ pointMap) (partitionValue w.A.toEquivariantModel B') =
      ∑ π, pairing2 ((TransferCertificate.averagedStructuralData hν (s, 1) t R fun v =>
                   shearedFamily singlePairEquiv (fun i => (J (pairCoord3 e π i)).toRationalApproximantFamily.toStructuralData) (ν v)).Y
                   (fun o => liftAdd (fun i => B' o (pairCoord3 e π i)) (fun i => Z o (pairCoord3 e π i))))
            (partitionValue w.A.toEquivariantModel fun o i => B' o (pairCoord3 e π i)) +
        ∑ i : Rest, pairing2 (pointMap (Sum.inr i)) (partitionValue w.A.toEquivariantModel fun o => split e Q (B' o) (Sum.inr i)) := by
    rw [hLiftSpec, Fintype.sum_sum_type]
    rfl
  rw [hLHS, inner_comm]
  rw [inner_comm] at hGramSumEq
  have hDistNonneg : 0 ≤ dist ((TransferCertificate.averagedStructuralData hν (s, 1) t R fun v => StructuralData.stack (rounding_balance_identity e J' (ν v))).Y splitFamily) (coneSum Finset.univ pointMap) :=
    dist_nonneg
  have hmul : √(∑ α, Real.log (Q α)) * dist ((TransferCertificate.averagedStructuralData hν (s, 1) t R fun v => StructuralData.stack (rounding_balance_identity e J' (ν v))).Y splitFamily)
      (coneSum Finset.univ pointMap) ≤ √(∑ α, Real.log (Q α)) * ((2 * (2 * sc.e) + 22 / (t : ℝ)) *
        (Fintype.card Pl + Fintype.card Rest) + (Fintype.card Pl * (4 * (2 * sc.e) + 4 / (t : ℝ)) +
          Fintype.card Rest * (2 * (2 * sc.e) + 22 / (t : ℝ)))) :=
    mul_le_mul_of_nonneg_left (by linarith) hSqrtNonneg
  have hab := le_abs_self (pairing2 (partitionValue w.A.toEquivariantModel B')
    ((TransferCertificate.averagedStructuralData hν (s, 1) t R fun v => StructuralData.stack (rounding_balance_identity e J' (ν v))).Y splitFamily) -
      pairing2 (partitionValue w.A.toEquivariantModel B') (coneSum Finset.univ pointMap))
  linarith

end ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound
