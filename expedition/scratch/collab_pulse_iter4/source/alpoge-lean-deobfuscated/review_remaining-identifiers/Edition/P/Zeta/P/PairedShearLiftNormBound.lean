/- Reading edition
Splits sums and energies over paired and rest coordinates, proves elementary squared error
inequalities, and combines them to bound the squared norm of sheared saturated lifts.
-/

module
public import P.Zeta.O.OppositeCellStability
public import P.Zeta.B.BalancedPairProjection
public import P.Zeta.P.ProfileEnergyBounds
public import P.Zeta.S.SingleFamilyNormEnergyBound
public import P.Zeta.S.SinglePairSaturatedEstimate
public import P.Zeta.S.ShearLiftBlockwiseBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ShearBlockAnalysis

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound

variable {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ]

theorem sum_split_pairs_rest (e : PairDecomposition Pl Rest σ) (f : σ → ℝ) :
    ∑ α, f α = ∑ π, ∑ i : Fin 2, f (pairCoord3 e π i) + ∑ i, f (e (Sum.inr i)) := by
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

theorem energy_split_pairs_rest (e : PairDecomposition Pl Rest σ) (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) :
    totalSelfEnergy n st = ∑ π, totalSelfEnergy n (fun i => st (pairCoord3 e π i)) + ∑ i, crossEnergy n (st (e (Sum.inr i))) (st (e (Sum.inr i))) := by
  unfold totalSelfEnergy
  exact sum_split_pairs_rest e _

theorem pairDrift_split (e : PairDecomposition Pl Rest σ) (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) :
    levelMassDrop e n st = ∑ π, levelMassDrop singlePairEquiv n (fun i => st (pairCoord3 e π i)) := by
  unfold levelMassDrop
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [Fintype.sum_unique]
  rfl

theorem sq_le_of_le_add_small {x h P K ε : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hK : 1 ≤ K) (hε : 0 ≤ ε) (hkAux4 : ε ≤ 21)
    (hxh : x ≤ h + ε) (hP : h ^ 2 ≤ P) (h3 : h ^ 2 ≤ 3 * K) : x ^ 2 ≤ P + 30 * K * ε := by
  have h1 : h ≤ 4 * K := by nlinarith
  have h2 : x ^ 2 ≤ (h + ε) ^ 2 := pow_le_pow_left₀ hx hxh 2
  nlinarith

theorem sq_le_combined_error {x aggregate2 S δ u M K T c : ℝ} (hT : 100 ≤ T) (hDeltaLower3 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hSizeNonneg3 : 0 ≤ M) (hMLeSq : M ≤ M ^ 2) (hMLeT3 : M ≤ T) (hK1 : 1 ≤ K) (hMSizeLe : M * K ≤ 2 * T ^ 2)
    (hc : 100000 ≤ c) (hx0 : 0 ≤ x) (hNormNonneg5 : 0 ≤ aggregate2) (hx : x ≤ √aggregate2 + δ + 60 * M * u)
    (hA : aggregate2 ≤ S + 30 * M * K * (δ + 20 * u) + M * δ) (hS : S ≤ 2 * M * K) :
    x ^ 2 ≤ S + T ^ 10 * δ + c * (M ^ 2 * K + 1) * u := by
  have hK0 : 0 ≤ K := by linarith
  have hP0 : 0 ≤ M * K := mul_nonneg hSizeNonneg3 hK0
  have hMLeSqK : M ≤ M ^ 2 * K := le_trans hMLeSq (le_mul_of_one_le_right (sq_nonneg M) hK1)
  have hPK : M * K ≤ M ^ 2 * K := mul_le_mul_of_nonneg_right hMLeSq hK0
  have hMLeMK : M ≤ M * K := le_mul_of_one_le_right hSizeNonneg3 hK1
  have hMKuLeMK : M * K * u ≤ M * K := mul_le_of_le_one_right hP0 hu1
  have hMDeltaLeM : M * δ ≤ M := mul_le_of_le_one_right hSizeNonneg3 hδ1
  have hMKDeltaLeMK : M * K * δ ≤ M * K := mul_le_of_le_one_right hP0 hδ1
  have hA' : aggregate2 ≤ S + 30 * (M * K * δ) + 600 * (M * K * u) + M * δ := by
    have : 30 * M * K * (δ + 20 * u) = 30 * (M * K * δ) + 600 * (M * K * u) := by ring
    linarith
  have hA1 : aggregate2 ≤ 700 * (M * K) := by linarith
  have hsq : √aggregate2 ≤ 700 * (M * K) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hs0 : 0 ≤ √aggregate2 := Real.sqrt_nonneg _
  have hx2 : x ^ 2 ≤ (√aggregate2 + (δ + 60 * M * u)) ^ 2 := pow_le_pow_left₀ hx0 (by linarith) 2
  have hSquareExpansion : (√aggregate2 + (δ + 60 * M * u)) ^ 2 =
      aggregate2 + 2 * (δ * √aggregate2) + 120 * (M * u * √aggregate2) + (δ + 60 * M * u) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hNormNonneg5]; ring
  have hc1 : δ * √aggregate2 ≤ 700 * (M * K * δ) + δ := by
    have := mul_le_mul_of_nonneg_left hsq hDeltaLower3
    linarith [show δ * (700 * (M * K) + 1) = 700 * (M * K * δ) + δ by ring]
  have hMuNonneg : 0 ≤ M * u := mul_nonneg hSizeNonneg3 hu0
  have hMuSqrtUpper : M * u * √aggregate2 ≤ 700 * (M ^ 2 * K * u) + M * u := by
    have := mul_le_mul_of_nonneg_left hsq hMuNonneg
    linarith [show M * u * (700 * (M * K) + 1) = 700 * (M ^ 2 * K * u) + M * u by ring]
  have hMuLeMSqKu : M * u ≤ M ^ 2 * K * u := mul_le_mul_of_nonneg_right hMLeSqK hu0
  have hMKuLeMSqKu : M * K * u ≤ M ^ 2 * K * u := mul_le_mul_of_nonneg_right hPK hu0
  have hE : (δ + 60 * M * u) ^ 2 ≤ δ + 120 * (M * δ) + 3600 * (M ^ 2 * K * u) := by
    have h1 : δ ^ 2 ≤ δ := by nlinarith
    have h2 : δ * (M * u) ≤ M * δ := by
      have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hSizeNonneg3 hu1) hDeltaLower3
      linarith [show δ * M = M * δ by ring]
    have h3 : M ^ 2 * u ^ 2 ≤ M ^ 2 * K * u := by
      have hu2 : u ^ 2 ≤ u := by nlinarith
      have := mul_le_mul_of_nonneg_left hu2 (sq_nonneg M)
      have h4 : M ^ 2 * u ≤ M ^ 2 * K * u :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg M) hK1) hu0
      linarith
    have : (δ + 60 * M * u) ^ 2 = δ ^ 2 + 120 * (δ * (M * u)) + 3600 * (M ^ 2 * u ^ 2) := by ring
    linarith
  have hFourThousandTSqLeTPowTen : 4000 * T ^ 2 ≤ T ^ 10 := by
    have : T ^ 10 = T ^ 2 * T ^ 8 := by ring
    have hFourThousandLeTPowEight : (4000 : ℝ) ≤ T ^ 8 := by
      calc (4000 : ℝ) ≤ 100 ^ 8 := by norm_num
        _ ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
    rw [this]; nlinarith [sq_nonneg T]
  have hMLeTSq : M ≤ T ^ 2 := by nlinarith
  have hDeltaSumBound : 1430 * (M * K * δ) + 121 * (M * δ) + 3 * δ ≤ T ^ 10 * δ := by
    have h1 : 1430 * (M * K) + 121 * M + 3 ≤ T ^ 10 := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 hDeltaLower3
    linarith [show (1430 * (M * K) + 121 * M + 3) * δ = 1430 * (M * K * δ) + 121 * (M * δ) + 3 * δ by ring]
  have hMSqKuNonneg : 0 ≤ M ^ 2 * K * u := by positivity
  have hcu : 100000 * (M ^ 2 * K * u) ≤ c * (M ^ 2 * K + 1) * u := by
    have h1 : c * (M ^ 2 * K + 1) * u = c * (M ^ 2 * K * u) + c * u := by ring
    have h2 := mul_le_mul_of_nonneg_right hc hMSqKuNonneg
    have h3 : 0 ≤ c * u := mul_nonneg (by linarith) hu0
    linarith
  linarith

theorem log_two_term_le {m hi t : ℝ} (hm : 0 ≤ m) (hhi : 0 < hi) (h4 : 4 * hi ≤ t) :
    2 * m * hi ^ 2 * Real.log 2 / t ^ 2 ≤ m := by
  have ht : 0 < t := by linarith
  have hl : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have hSixteenHiSqLeTSq : 16 * hi ^ 2 ≤ t ^ 2 := by nlinarith
  nlinarith [mul_nonneg hm (sq_nonneg hi), mul_nonneg (mul_nonneg hm (sq_nonneg hi)) hLogTwoPos.le]

theorem nondegenerate_coord3 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (X : SampleDomain → Box Q) (hX : Uniform2 X) (α : σ) :
    Uniform2 fun o => X o α := by
  let φ : Box Q →+ ZMod (Q α) := Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α
  have hφ : Function.Surjective φ := fun y => ⟨Pi.single α y, by simp [φ]⟩
  exact TransferCertificate.nondegenerate_comp_balanced (isBalancedMap_of_surjective_hom φ hφ) X hX

theorem nondegenerate_pair_coords (e : PairDecomposition Pl Rest σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (X : SampleDomain → Box Q) (hX : Uniform2 X)
    (π : Pl) : Uniform2 fun o (i : Fin 2) => X o (pairCoord3 e π i) := by
  let φ : Box Q →+ ∀ i : Fin 2, ZMod (Q (pairCoord3 e π i)) :=
    { toFun := fun x i => x (pairCoord3 e π i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact TransferCertificate.nondegenerate_comp_balanced (isBalancedMap_of_surjective_hom φ (surjective_box_pairCoord e π)) X hX

end ZetaTheory.ShearBlockAnalysis

namespace ZetaTheory.IsAdmissibleZeta.EnergyBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta
open ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound ZetaTheory.ShearBlockAnalysis

theorem shear_lift_norm_sq_bound (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, TransferCertificate.admissiblePoint ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) →
      norm2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y
              (fun o => liftAdd (B' o) (Z o))) ^ 2 ≤
        totalSelfEnergy sc.n st - 2 * levelMassDrop e sc.n st / (k * σ') +
          2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 + (sc.T ^ c₁)⁻¹ +
          c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' ∧
      norm2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y
              (fun o => liftAdd (B' o) (Z o))) ^ 2 ≤ totalSelfEnergy sc.n st + Fintype.card Pl * m + (sc.T ^ c₁)⁻¹ +
              c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' := by
  obtain ⟨constantA, hA⟩ := single_pair_saturated_bound hS (c₁ + 10)
  obtain ⟨relationDegreeBound, hB⟩ := shear_lift_norm_sq_le_blocks hS (c₁ + 10)
  obtain ⟨constantC, hC⟩ := norm_sq_le_diagonal_energy_add (c₁ + 10)
  refine ⟨max (max constantA relationDegreeBound) (max constantC 100000), ?_⟩
  intro c hc w sc g hR hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hs hhi hlh J k ν hν hThreeLeK hkAux hNuAux
    σ' hOneAddSigmaLe hSigmaLeLo hHiLe4 hΛ R hR1 hSqrtLe12 s hs' hSLe5 B' Z hNondegPair11
  have hConstantALeC : constantA ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hRelationDegreeBoundLeC : relationDegreeBound ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hConstantCLeC : constantC ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc0 : 100000 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  set X : SampleDomain → Box Q := fun o => liftAdd (B' o) (Z o) with hXDef6
  have hX : Uniform2 X := TransferCertificate.nondegenerate_comp_balanced shiftAdd_isBalanced (pair2 B' Z) hNondegPair11
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hσ1 : (1 : ℝ) ≤ σ' := by exact_mod_cast hOneAddSigmaLe
  have hOneLeLo : 1 ≤ lo := le_trans hσ1 hSigmaLeLo
  have hHiPos : 0 < hi := by linarith
  have hThreeLeKReal : (3 : ℝ) ≤ k := by exact_mod_cast hThreeLeK
  have hKSigmaPos : (0 : ℝ) < k * σ' := by positivity
  obtain ⟨hScaleEstimate, hHiEstimate, hqBounds, hLogQ⟩ := level_data_energy_bounds (by omega : 1 ≤ c) hCS hs hOneLeLo hhi
  have hPointwiseBounds : ∀ π, totalSelfEnergy sc.n (fun i => st (pairCoord3 e π i)) ≤ 2 * m ∧
      0 ≤ levelMassDrop singlePairEquiv sc.n (fun i => st (pairCoord3 e π i)) := fun π => by
    obtain ⟨h1, h2, -, -⟩ := level_data_energy_bounds (by omega : 1 ≤ c) (modelParams_restrict_pair e hCS π)
      (fun i j μ h => hs _ j μ h) hOneLeLo hhi
    refine ⟨?_, h2⟩
    simpa using h1
  set δ : ℝ := (sc.T ^ (c₁ + 10))⁻¹ with hDeltaDiv
  have hDeltaLower3 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)
  have hu0 : (0 : ℝ) ≤ 1 / (σ' : ℝ) := by positivity
  have hu1 : 1 / (σ' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hσ1
  have hLogTermLeM : 2 * (m : ℝ) * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ m := log_two_term_le (by positivity) hHiPos hHiLe4
  have hTransferNormBound : ∀ π, norm2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v =>
        shearedFamily singlePairEquiv (fun i => (J (pairCoord3 e π i)).toRationalApproximantFamily.toStructuralData) (ν v)).Y (fun o i => X o (pairCoord3 e π i))) ^ 2 ≤
      (totalSelfEnergy sc.n (fun i => st (pairCoord3 e π i)) - 2 * levelMassDrop singlePairEquiv sc.n (fun i => st (pairCoord3 e π i)) / (k * σ') +
        2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) + 30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) := fun π => by
    obtain ⟨h, h0, hP, hx⟩ := hA c hConstantALeC w sc g hR hG singlePairEquiv (fun i => st (pairCoord3 e π i)) m l L q₀ (fun i => N (pairCoord3 e π i))
      (fun i => Q (pairCoord3 e π i)) H (modelParams_restrict_pair e hCS π) lo hi (fun i j μ h => hs _ j μ h) hhi hlh
      (fun i => J (pairCoord3 e π i)) ν hν hThreeLeK hkAux hNuAux σ' hOneAddSigmaLe hSigmaLeLo hHiLe4 hΛ R hR1 hSqrtLe12 s hs' hSLe5 _ (nondegenerate_pair_coords e X hX π)
    obtain ⟨hp1, hp2⟩ := hPointwiseBounds π
    have hQuotientNonneg : 0 ≤ 2 * levelMassDrop singlePairEquiv sc.n (fun i => st (pairCoord3 e π i)) / (k * σ') := by positivity
    refine sq_le_of_le_add_small (MetricCone.normOf_nonneg _) h0 (by linarith) (by positivity) ?_ ?_ hP ?_
    · have : 20 * (1 / (σ' : ℝ)) ≤ 20 := by linarith
      linarith
    · have : (20 : ℝ) / σ' = 20 * (1 / σ') := by ring
      linarith
    · linarith
  have hyi : ∀ i, norm2 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 ≤
      crossEnergy sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) + δ := fun i =>
    hC c hConstantCLeC w sc g hR (J _) _ (nondegenerate_coord3 X hX _)
  have hsplit := hB c hRelationDegreeBoundLeC w sc g hR hG e st m l L q₀ N Q H hCS lo hi hs hhi hlh J ν hν hThreeLeK hkAux hNuAux σ' hOneAddSigmaLe hSigmaLeLo
    hHiLe4 hΛ R hR1 hSqrtLe12 s hs' hSLe5 X hX
  have hCardRestLe : (Fintype.card Rest : ℝ) ≤ Fintype.card σ := by
    have hinj : Function.Injective fun i : Rest => e (Sum.inr i) := fun a b h => by
      simpa using e.injective h
    exact_mod_cast Fintype.card_le_of_injective _ hinj
  set M : ℝ := (Fintype.card σ : ℝ) with hMDef5
  have hSizeNonneg3 : 0 ≤ M := by positivity
  have hK1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hε0 : 0 ≤ δ + 20 * (1 / (σ' : ℝ)) := by positivity
  have hSumBound := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => hTransferNormBound π
  have hSumYLe := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hyi i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hSumBound hSumYLe
  have hSumDifferenceBound : (∑ π, (totalSelfEnergy sc.n (fun i => st (pairCoord3 e π i)) -
        2 * levelMassDrop singlePairEquiv sc.n (fun i => st (pairCoord3 e π i)) / (k * σ') +
        2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2)) +
      ∑ i, crossEnergy sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) =
      totalSelfEnergy sc.n st - 2 * levelMassDrop e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 := by
    rw [energy_split_pairs_rest e, pairDrift_split e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have hMLeT3 : M ≤ sc.T := by
    have h1 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
        _ = sc.T := Real.rpow_one _
    exact le_trans hCS.card_le h1
  have hMSizeLe : M * ((m : ℝ) + 1) ≤ 2 * sc.T ^ 2 := by
    rcases isEmpty_or_nonempty σ with hSigmaEmpty | ⟨⟨α⟩⟩
    · have : M = 0 := by rw [hMDef5, Fintype.card_eq_zero]; simp
      rw [this, zero_mul]; positivity
    · have h1 := hLogQ α
      have h2 := hCS.hLogQLe6 α
      have hl : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h3 : (m : ℝ) * 0.69 ≤ m * Real.log 2 := mul_le_mul_of_nonneg_left hl.le hm0
      have hMAddOneLeTwoT : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
      calc M * ((m : ℝ) + 1) ≤ sc.T * (2 * sc.T) := mul_le_mul hMLeT3 hMAddOneLeTwoT (by positivity) (by positivity)
        _ = 2 * sc.T ^ 2 := by ring
  have hMLeSq : M ≤ M ^ 2 := by
    have := Nat.le_self_pow (two_ne_zero) (Fintype.card σ)
    rw [hMDef5]; exact_mod_cast this
  have hCardPlNonneg : (0 : ℝ) ≤ Fintype.card Pl := by positivity
  have hLogTermLeMm : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ M * m := by
    have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 =
        (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) := by ring
    rw [h1]
    calc (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) ≤ (Fintype.card Pl : ℝ) * m :=
          mul_le_mul_of_nonneg_left hLogTermLeM hCardPlNonneg
      _ ≤ M * m := mul_le_mul_of_nonneg_right hqBounds (by positivity)
  have hRatioNonneg5 : 0 ≤ 2 * levelMassDrop e sc.n st / (k * σ') := by positivity
  have hS2 : totalSelfEnergy sc.n st - 2 * levelMassDrop e sc.n st / (k * σ') +
      2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ 2 * M * ((m : ℝ) + 1) := by
    nlinarith
  have hTransferNormSumBound : (∑ π, norm2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v =>
        shearedFamily singlePairEquiv (fun i => (J (pairCoord3 e π i)).toRationalApproximantFamily.toStructuralData) (ν v)).Y (fun o i => X o (pairCoord3 e π i))) ^ 2 +
      ∑ i, norm2 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) ≤
      (totalSelfEnergy sc.n st - 2 * levelMassDrop e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) +
        30 * M * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) + M * δ := by
    have h1 : (Fintype.card Pl : ℝ) * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) ≤
        M * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) :=
      mul_le_mul_of_nonneg_right hqBounds (by positivity)
    have h2 : (Fintype.card Rest : ℝ) * δ ≤ M * δ := mul_le_mul_of_nonneg_right hCardRestLe hDeltaLower3
    have h3 : M * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) =
        30 * M * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) := by ring
    linarith
  have hNormNonneg5 : (0 : ℝ) ≤ ∑ π, norm2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v =>
        shearedFamily singlePairEquiv (fun i => (J (pairCoord3 e π i)).toRationalApproximantFamily.toStructuralData) (ν v)).Y (fun o i => X o (pairCoord3 e π i))) ^ 2 +
      ∑ i, norm2 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 := by positivity
  have hx' : norm2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y X) ≤
      √(∑ π, norm2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v =>
        shearedFamily singlePairEquiv (fun i => (J (pairCoord3 e π i)).toRationalApproximantFamily.toStructuralData) (ν v)).Y (fun o i => X o (pairCoord3 e π i))) ^ 2 +
      ∑ i, norm2 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) + δ + 60 * M * (1 / (σ' : ℝ)) := by
    have : 60 * M * (1 / (σ' : ℝ)) = 60 * (Fintype.card σ : ℝ) / σ' := by rw [hMDef5]; ring
    rw [this]; exact hsplit
  have key := sq_le_combined_error hT hDeltaLower3 hδ1 hu0 hu1 hSizeNonneg3 hMLeSq hMLeT3 hK1 hMSizeLe (c := (c : ℝ)) (by exact_mod_cast hc0)
    (MetricCone.normOf_nonneg _) hNormNonneg5 hx' hTransferNormSumBound hS2
  have hTPowMulDelta : sc.T ^ 10 * δ = (sc.T ^ c₁)⁻¹ := by
    rw [hDeltaDiv, pow_add]
    have : sc.T ^ 10 ≠ 0 := by positivity
    field_simp
  have hcu : (c : ℝ) * (M ^ 2 * ((m : ℝ) + 1) + 1) * (1 / (σ' : ℝ)) =
      c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' := by rw [hMDef5]; ring
  rw [hTPowMulDelta, hcu] at key
  refine ⟨key, ?_⟩
  have h3 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ Fintype.card Pl * m := by
    have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 =
        (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) := by ring
    rw [h1]; exact mul_le_mul_of_nonneg_left hLogTermLeM hCardPlNonneg
  linarith


end ZetaTheory.IsAdmissibleZeta.EnergyBounds
