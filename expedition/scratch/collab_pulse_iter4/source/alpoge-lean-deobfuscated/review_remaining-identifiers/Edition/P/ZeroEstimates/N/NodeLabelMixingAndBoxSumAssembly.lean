/- Reading edition
Builds reduced node labels from residues, proves their mutual independence and that the
mixed rows form an equivariant polar family in the model's range, then combines these to
assemble the main box estimate.
-/

module

public import P.ZeroEstimates.I.InfiniteDepthRectangleRepresentationBound
public import P.ZeroEstimates.S.ShearMatrixConstantBound
public import P.ZeroEstimates.R.RoundedAverageExistence
public import P.ZeroEstimates.C.CombinedApproximantErrorEstimates
public import P.ZeroEstimates.B.BoxSumsOverFlatSubcones
public import P.ZeroEstimates.P.PlaceNuDistanceEqualsCenteredDistance
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas
public import P.ZeroEstimates.B.BalancedMapsAndIndependence
public import P.ZeroEstimates.C.CenteredPartitionsAndIndependentGramPairs
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence
public import P.ZeroEstimates.S.SupportedVectorsBasicClosure
public import P.ZeroEstimates.I.IndependentRowMixturesAndDistanceBounds
public import P.Auxiliary.V.ValuationPairingPrimeSums

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

private theorem pl_isometry_of_exact (w : Setup2) : AdaptedPathDistanceIdentity w.A :=
  fun ℓ _ _ hx hx' => dist_nu_eq_dist_centered w.exact ℓ hx hx'

private def piProdEquiv {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

private def residueQuotientAndIndex {σ : Type} {q v : σ → ℕ} (Ω : σ → ℕ) (P : ℕ) (α : σ)
    (p : (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) : ZMod P × ℕ × Fin (v α) :=
  (((p.1 α).val : ZMod P), (p.1 α).val / Ω α, p.2 α)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q v : σ → ℕ} [∀ α, NeZero (q α)]

private theorem node_labels_mutually_indep (Ω : σ → ℕ) (P : ℕ) {E : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))}
    (hE : Uniform2 E) : mutuallyIndep fun α ω => residueQuotientAndIndex Ω P α (E ω) := by
  have h1 : Uniform2 fun ω α => ((E ω).1 α, (E ω).2 α) := Locality.nondegenerate_comp_equiv hE (piProdEquiv _ _)
  have h2 : mutuallyIndep fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((nondegenerate_family_iff (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact mutuallyIndep_comp h2 fun α (p : ZMod (q α) × Fin (v α)) => (((p.1).val : ZMod P), p.1.val / Ω α, p.2)

private theorem mixRows_equivariant_family (A : ArithmeticModel) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0) :
    EquivariantPolarFamily (fun E : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, Fin (v α)) =>
      mixRows A.toEquivariantModel (fun α ω => residueQuotientAndIndex Ω P α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => residueQuotientAndIndex Ω P α (E ω) := fun α => hE.1.comp (residueQuotientAndIndex Ω P α)
    unfold mixRows
    rw [smul_finset_box_sum]
    congr 1
    funext α
    rw [smul_comm g (s α), smul_partitionElement g (hL α)]
    rfl
  · exact polar_of_mean_zero_of_dimensionProduct A.prod (firstMoment_mixRows (fun α => hE.1.comp (residueQuotientAndIndex Ω P α)) s)

private theorem mixRows_mem_range (A : ArithmeticModel) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0)
    {E : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))} (hE : Uniform2 E) :
    InAdaptedPathRange A (mixRows A.toEquivariantModel (fun α ω => residueQuotientAndIndex Ω P α (E ω)) s) :=
  MixedRowRealization.mixRows_mem_adapted_path_range _ (node_labels_mutually_indep Ω P hE) s

private theorem boxSum_prod_split_of_indep (w : Setup2) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : σ × ι → Type}
    {Z : ∀ k, SampleDomain → Γ k} (hDataZ : mutuallyIndep Z) (u : σ × ι → w.A.M.F) (hu : ∀ k, (u k).mean2 = 0 ∧ Invariant2 (Z k) (u k)) :
    coneSum Finset.univ u = coneSum Finset.univ fun i => coneSum Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hDataZ (x := u) fun k => ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod (hu k).1, (hu k).2⟩
  exact boxSum_prod hK u hmem

theorem combined_box_estimate (h : BandApproximantExists) : CombinedHeightEstimate := by
  obtain ⟨c₀, hExponentSpec⟩ := exists_harmonic_decomposition_norm_bounds h (shearMatrix h)
  refine ⟨max c₀ 12, ?_⟩
  intro w sc g hApply σ _ _ hCardSigma S hFinite hi hVSub q _ z hq hqz hZBound J R D ε hFamilyEstimate hR1 hRG hGEq hε0 hEpsilonLeOne Ω hOneLeOmega hTPowLeOmega3 hOmegaAux
    Ps hPrimes2 s radius7 hs hSqrtM hSNonneg3 N hNLeT hNBeta v _ hDBound21 X Rx hU ν hνs hNuEq7
  have hc0 : c₀ ≤ max c₀ 12 := le_max_left _ _
  have hTwelveLeMax : 12 ≤ max c₀ 12 := le_max_right _ _
  have hHundredLeT : 100 ≤ sc.T := sc.hundred_le_T
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hOneLeTPow : 1 ≤ sc.T ^ max c₀ 12 := one_le_pow₀ hOneLeT
  have hTPowLeBeta : sc.T ^ max c₀ 12 ≤ g.β := hApply.2.2.2.1
  have hOneLeBeta : 1 ≤ g.β := le_trans hOneLeTPow hTPowLeBeta
  have hOneLeBetaT : 1 ≤ g.β * sc.T := by nlinarith
  have hN1 : (1 : ℝ) ≤ N := le_trans hOneLeTPow hNLeT
  have hOneLeN : 1 ≤ N := by exact_mod_cast hN1
  have hBalance : ScaleConditions2 c₀ sc g := ScaleConditions2.mono hc0 hApply
  have hTPowLeMaxPow : sc.T ^ c₀ ≤ sc.T ^ max c₀ 12 := pow_le_pow_right₀ hOneLeT hc0
  have hBetaTPowLeMaxPow : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ hOneLeBetaT hc0
  have hProductLeQ : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left hBetaTPowLeMaxPow hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by positivity)
      exact le_trans h0 (Nat.cast_nonneg _)
  have hTPowLeOmega : ∀ α, sc.T ^ c₀ ≤ Ω α := fun α => le_trans hTPowLeMaxPow (hTPowLeOmega3 α)
  have hOmegaTPowLeQ : ∀ α, (Ω α : ℝ) * sc.T ^ c₀ ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left hTPowLeMaxPow (Nat.cast_nonneg _)) (hOmegaAux α)
  have hOneLeNRT : 1 ≤ (N : ℝ) * R * sc.T := by
    have h1 : 1 ≤ (N : ℝ) * R := one_le_mul_of_one_le_of_one_le hN1 hR1
    exact one_le_mul_of_one_le_of_one_le h1 hOneLeT
  have hExpOneLeBetaG : Real.exp 1 ≤ g.β * sc.G := by
    have hG : 100 ≤ sc.G := le_trans hHundredLeT sc.threshold_le_half
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith
  have hOneLeLogBetaG : 1 ≤ Real.log (g.β * sc.G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hExpOneLeBetaG)]
    exact hExpOneLeBetaG
  have hOneLeNRTLogBetaG : 1 ≤ (N : ℝ) * R * sc.T * Real.log (g.β * sc.G) := one_le_mul_of_one_le_of_one_le hOneLeNRT hOneLeLogBetaG
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have hD : 0 ≤ D := CombinedApproxBound.nonneg2 w hFamilyEstimate
    refine ⟨0, ?_, ?_, ?_⟩
    · exact (IsRat.topPath w.additionLawsExistIff).mono (pow_nonneg (by linarith) _)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _))
    · have h0 : w.combinedApproximant (fun k : σ × Fin N => J k.1) X = 0 := by
        unfold Setup2.combinedApproximant
        rw [Finset.univ_eq_empty, boxSum_empty]
      rw [h0, dist_self]
      positivity
    · have h0 : w.d.adjustedD ν 0 = 0 := by
        unfold DegreeTheory.adjustedD
        rw [DegreeTheory.D_zero, Finset.sum_eq_zero fun ℓ _ => by rw [IndexSet.busemann_zero_left, mul_zero], sub_zero]
      rw [h0]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _)
  set k : ℝ := (Fintype.card σ : ℝ) with hk
  have hOneLeK : 1 ≤ k := by
    rw [hk]
    exact_mod_cast Fintype.card_pos
  have hZNonneg : 0 ≤ z := by
    obtain ⟨α⟩ := hσ
    have hOneLeQ : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact le_trans (Real.log_nonneg hOneLeQ) (hqz α)
  have hTPowNineLeN : sc.T ^ 9 ≤ N := le_trans (pow_le_pow_right₀ hOneLeT (by omega)) hNLeT
  set sM : Nat.Primes → ℝ := fun P => min (radius7 P) (g.β * sc.T) with hSMDef
  have hSMNonneg : ∀ P, 0 ≤ sM P := fun P => le_min (hSNonneg3 P) (by positivity)
  have hSMLeBetaMulT : ∀ P, sM P ≤ g.β * sc.T := fun P => min_le_right _ _
  have hSLeSM : ∀ α P, s α P ≤ sM P := by
    intro α P
    refine le_min (hSqrtM α P) ?_
    rcases hs α P with h0 | h0
    · rw [h0]; positivity
    · exact h0.2
  let familyValue : (SampleDomain → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w.combinedApproximant J fun α ω => E ω α
  let tt : Nat.Primes → (SampleDomain → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) → w.A.M.F := fun P E =>
    mixRows w.A.toEquivariantModel (fun α ω => residueQuotientAndIndex Ω (P : ℕ) α (E ω)) fun α => (s α P).toNNReal
  let γ : Nat.Primes → ℝ := fun P => ∑ α, ((S α).cappedRectangleSumAboveCutoff (hi α) (s α P) P - g.β / (2 * sc.T))
  let ϱ : Nat.Primes → ℝ := fun P => 10 * sM P * Real.sqrt (k * z)
  have hPerPrime : ∀ P : Nat.Primes, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (SampleDomain → Θ) → w.A.M.F),
      Eqv r ∧ (∀ G, Uniform2 G → (r G).mean2 = 0) ∧ (P ∈ Ps → ∀ (E : SampleDomain → ∀ α, ZMod (q α))
        (E' : SampleDomain → ∀ α, Fin (v α)) (G : SampleDomain → Θ), Uniform2 (pair2 (pair2 E E') G) →
        γ P ≤ (w.A.pl P).b (familyValue E) ((w.A.pl P).nu2 (tt P (pair2 E E') ⊞₂ r G)) ∧
        norm2 (tt P (pair2 E E') ⊞₂ r G) ≤ ϱ P ∧ norm2 (r G) ≤ ϱ P) := by
    intro P
    by_cases hP : P ∈ Ps
    · obtain ⟨Θ, one_le_I_two, alpha_add_three_le_two_pow_I_two, r, hr, hr0, hm⟩ := hExponentSpec w sc g hBalance σ hCardSigma S hFinite hi hVSub q z hProductLeQ hqz hZBound J Ω hOneLeOmega
        hTPowLeOmega hOmegaTPowLeQ P (hPrimes2 P hP) (fun α => s α P) (sM P) (fun α => hs α P) (fun α => hSLeSM α P) (hSMNonneg P)
        (hSMLeBetaMulT P) v hDBound21
      exact ⟨Θ, one_le_I_two, alpha_add_three_le_two_pow_I_two, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · have hP2 : ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℝ) ≤ sc.T := by
        show ((2 : ℕ) : ℝ) ≤ sc.T
        norm_num
        linarith
      obtain ⟨Θ, one_le_I_two, alpha_add_three_le_two_pow_I_two, r, hr, hr0, -⟩ := hExponentSpec w sc g hBalance σ hCardSigma S hFinite hi hVSub q z hProductLeQ hqz hZBound J Ω hOneLeOmega
        hTPowLeOmega hOmegaTPowLeQ ⟨2, Nat.prime_two⟩ hP2 (fun α => s α P) (sM P) (fun α => hs α P) (fun α => hSLeSM α P)
        (hSMNonneg P) (hSMLeBetaMulT P) v hDBound21
      exact ⟨Θ, one_le_I_two, alpha_add_three_le_two_pow_I_two, r, hr, hr0, fun h => absurd h hP⟩
  choose Θ hInt3 iN r hr hr0 hm using hPerPrime
  let _ : ∀ P, Fintype (Θ P) := hInt3
  have _ : ∀ P, Nonempty (Θ P) := iN
  let coordSlice : Fin N → SampleDomain → ∀ α, ZMod (q α) := fun i ω α => X (α, i) ω
  let rxByIndex : Fin N → SampleDomain → ∀ α, Fin (v α) := fun i ω α => Rx (α, i) ω
  let familyReindexEquiv : (∀ k : σ × Fin N, ZMod (q k.1) × Fin (v k.1)) ≃ (Fin N → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) :=
    { toFun := fun f i => (fun α => (f (α, i)).1, fun α => (f (α, i)).2)
      invFun := fun f k => ((f k.2).1 k.1, (f k.2).2 k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUs : Uniform2 fun ω i => (coordSlice i ω, rxByIndex i ω) := Locality.nondegenerate_comp_equiv hU familyReindexEquiv
  have hPairFamilyNondeg := (nondegenerate_family_iff (E := fun k ω => (X k ω, Rx k ω))).mp hU
  have hXNondeg : ∀ k, Uniform2 (X k) := fun k => ((nondegenerate_pair_iff (E := X k) (E' := Rx k)).1 (hPairFamilyNondeg.1 k)).1
  have hNuEq : ∀ P ∈ Ps, ν.n P = (w.A.pl P).nu2 (coneSum Finset.univ fun i => tt P (pair2 (coordSlice i) (rxByIndex i))) := by
    intro P hP
    rw [hNuEq7 P hP]
    congr 1
    refine boxSum_prod_split_of_indep w hPairFamilyNondeg.2 _ fun k => ⟨?_, ?_⟩
    · exact ((partition_element_representable_of_loc (A := w.A) ((hPairFamilyNondeg.1 k).1.comp
        fun p : ZMod (q k.1) × Fin (v k.1) => (((p.1).val : ZMod (P : ℕ)), p.1.val / Ω k.1, p.2))).smul _).first_moment_eq_zero2
    · refine (stabilizer_fixed_closed_subcone _).1.smul _ _ ((partitionElement_fixedByStabilizer ((hPairFamilyNondeg.1 k).1.comp
        fun p : ZMod (q k.1) × Fin (v k.1) => (((p.1).val : ZMod (P : ℕ)), p.1.val / Ω k.1, p.2))).mono ?_)
      intro ω ω' e
      simp only [Function.comp, Prod.mk.injEq] at e ⊢
      rw [e.1, e.2]
      exact ⟨rfl, rfl, rfl⟩
  have hXEqBoxSum : w.combinedApproximant (fun k : σ × Fin N => J k.1) X = coneSum Finset.univ fun i => familyValue (coordSlice i) := by
    refine boxSum_prod_split_of_indep w hPairFamilyNondeg.2 _ fun k => ⟨(J k.1).mean (X k) (hXNondeg k), ?_⟩
    exact ((J k.1).fix (X k) (hXNondeg k)).mono fun ω ω' e => congrArg Prod.fst e
  have hFamilyMapEqv : Eqv familyValue := by
    intro g' E hE
    show g' • coneSum Finset.univ _ = coneSum Finset.univ _
    rw [smul_finset_box_sum]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((nondegenerate_family_iff (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have hFamilyMapMomentZero : ∀ E, Uniform2 E → (familyValue E).mean2 = 0 := fun E hE =>
    w.firstMoment_boxSum_eq_zero Finset.univ _ fun α _ => (J α).mean _ ((nondegenerate_family_iff (E := fun α ω => E ω α)).mp hE |>.1 α)
  have hδ : (0 : ℝ) < 1 / (N * sc.T ^ 5) := by positivity
  have hδ1 : 1 / ((N : ℝ) * sc.T ^ 5) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ hOneLeT
    nlinarith
  obtain ⟨y, hy1, hy2, hRoundedAverage⟩ := exists_rounded_average w (pl_isometry_of_exact w) Θ Ps familyValue hFamilyMapEqv hFamilyMapMomentZero (R := R) (D := D) (ε' := ε * √k)
    (ζ := 2 * √sc.T * k) (δ := 1 / (N * sc.T ^ 5)) hR1 hδ hδ1 (fun E hE => hFamilyEstimate (fun α ω => E ω α) hE)
    (fun E hE => combinedApproximant_norm_le w sc J (fun α ω => E ω α) hE) tt (fun P => mixRows_equivariant_family w.A Ω P _)
    (fun P E hE => mixRows_mem_range w.A Ω P _ hE) r hr hr0 γ ϱ (fun P hP E E' G hG => (hm P hP E E' G hG).1)
    (fun P hP E E' G hG => (hm P hP E E' G hG).2) hOneLeN coordSlice rxByIndex hUs ν hνs hNuEq
  obtain ⟨m1, hFirstBound, hSecondBound, hMul⟩ := parameter_size_bounds (N := N) (R := R) (T := sc.T) (β := g.β) (G := sc.G) (k := k)
    (ε := ε) (δ := 1 / (N * sc.T ^ 5)) hN1 hR1 hHundredLeT hExpOneLeBetaG hOneLeK hε0 rfl
  have hPowTwelveLeMaxPow : ((N : ℝ) * R * sc.T) ^ 12 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ hOneLeNRT hTwelveLeMax
  have hpow2 : ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ 12 ≤
      ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ max c₀ 12 := pow_le_pow_right₀ hOneLeNRTLogBetaG hTwelveLeMax
  have hNRTPowNonneg : 0 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_nonneg (by linarith) _
  have hper : ∀ P ∈ Ps, (N : ℝ) * (Real.log P * ∑ α, ((S α).cappedRectangleSumAboveCutoff (hi α) (s α P) P - g.β / sc.T -
      100 * ε * radius7 P * Real.sqrt z)) ≤ Real.log P * (N * (γ P - ε * √k * ϱ P) -
        (√N * (2 * √sc.T * k + ε * √k) + 16 * N ^ 2 * (1 / (N * sc.T ^ 5))) * ϱ P) := by
    intro P _
    have hLogNonneg : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hnum := combined_error_terms_le (T := sc.T) (N := N) (k := k) (z := z) (ε := ε) (β := g.β)
      (ζ := 2 * √sc.T * k) (radius7 := radius7 P) (δ := 1 / (N * sc.T ^ 5)) hHundredLeT hOneLeK hCardSigma hZNonneg hZBound hε0 hEpsilonLeOne hTPowNineLeN hNBeta
      (by positivity) le_rfl (hSNonneg3 P) rfl
    have e1 : ∑ α, ((S α).cappedRectangleSumAboveCutoff (hi α) (s α P) P - g.β / sc.T - 100 * ε * radius7 P * Real.sqrt z) =
        ∑ α, (S α).cappedRectangleSumAboveCutoff (hi α) (s α P) P - k * (g.β / sc.T) - k * (100 * ε * radius7 P * Real.sqrt z) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have e2 : γ P = ∑ α, (S α).cappedRectangleSumAboveCutoff (hi α) (s α P) P - k * (g.β / (2 * sc.T)) := by
      simp only [γ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have hRhoDef : ϱ P = 10 * min (radius7 P) (g.β * sc.T) * √(k * z) := rfl
    rw [e1, e2, hRhoDef]
    have hScaledSumDifference : (N : ℝ) * (∑ α, (S α).cappedRectangleSumAboveCutoff (hi α) (s α P) P - k * (g.β / sc.T) -
        k * (100 * ε * radius7 P * Real.sqrt z)) ≤ N * (∑ α, (S α).cappedRectangleSumAboveCutoff (hi α) (s α P) P -
          k * (g.β / (2 * sc.T)) - ε * √k * (10 * min (radius7 P) (g.β * sc.T) * √(k * z))) -
        (√N * (2 * √sc.T * k + ε * √k) + 16 * N ^ 2 * (1 / (N * sc.T ^ 5))) *
          (10 * min (radius7 P) (g.β * sc.T) * √(k * z)) := by
      have hHalfBetaTermEq : (N : ℝ) * k * g.β / (2 * sc.T) = N * (k * (g.β / (2 * sc.T))) := by ring
      have hScaledBetaErrorEq : (N : ℝ) * k * (g.β / sc.T + 100 * ε * radius7 P * √z) =
          N * (k * (g.β / sc.T)) + N * (k * (100 * ε * radius7 P * √z)) := by ring
      have hScaledRhoErrorEq : (N : ℝ) * (ε * √k) * (10 * min (radius7 P) (g.β * sc.T) * √(k * z)) =
          N * (ε * √k * (10 * min (radius7 P) (g.β * sc.T) * √(k * z))) := by ring
      linarith
    calc (N : ℝ) * (Real.log P * (∑ α, (S α).cappedRectangleSumAboveCutoff (hi α) (s α P) P - k * (g.β / sc.T) -
          k * (100 * ε * radius7 P * Real.sqrt z)))
        = Real.log P * ((N : ℝ) * (∑ α, (S α).cappedRectangleSumAboveCutoff (hi α) (s α P) P - k * (g.β / sc.T) -
          k * (100 * ε * radius7 P * Real.sqrt z))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hScaledSumDifference hLogNonneg
  have hsum := Finset.sum_le_sum hper
  rw [← Finset.mul_sum] at hsum
  refine ⟨y, hy1.mono (m1.trans hPowTwelveLeMaxPow) (by linarith), ?_, ?_⟩
  · rw [hXEqBoxSum]
    exact hy2.trans hMul
  · linarith

end ZeroEstimates
