/- Reading edition
Combines independence of node labels, equivariance of mixed rows, splitting of box sums
and numerical error estimates to derive the combined height estimate from band
approximants.
-/

module
public import P.ZeroEstimates.Q.QuantitativeMainBoundComponents
public import P.ZeroEstimates.L.LocalBoxEstimatesFromPerturbation
public import P.ZeroEstimates.C.CombinedApproximantErrorBudget
public import P.ZeroEstimates.B.BandApproximationPerturbationTransfer
public import P.ZeroEstimates.B.BalancedMapsAndIndependence
public import P.ZeroEstimates.E.EquivariantRoundedAverages
public import P.ZeroEstimates.A.AdaptedPathDistanceIdentity
public import P.ZeroEstimates.I.IndependentMixedRowDecomposition
public import P.ZeroEstimates.S.ScalingAndApproximationCongruence
public import P.ZeroEstimates.C.CenteredAdjustedHeightAndGridSums
public import P.ZeroEstimates.L.LocalExpansionHeightLemmas
public import P.ZeroEstimates.B.BoxSumsOverFlatSubcones
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

namespace CombinedHeightAssembly

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem fixed_polar_tangent_realization (h : LocalExpansionData L) : IsBoxCone {x : h.W.M.F | InFixedPolar x} where
  zero := by
    have h0 : InFixedPolar (partitionValue h.W (fun _ : SampleDomain => ())) := polar_partitionElement ⟨∅, fun _ _ _ => rfl⟩
    have := (h.toExt.polar_weighted_box).2.2 0 _ h0
    rwa [MetricCone.zero_smul2] at this
  smul c x hx := (h.toExt.polar_weighted_box).2.2 c x hx
  box x hx y hy := (h.toExt.polar_weighted_box).2.1 x y hx hy

def prodPiEquivPiProd2 {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {fiber3 : σ → Type}
  [∀ α, Fintype (fiber3 α)]

def initialNodeLabel (w : Setup2 L) (component2 : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (α : σ)
    (p : (∀ α, ResidueVector w.D (q α)) × (∀ α, fiber3 α)) : (𝓞 L ⧸ 𝔫) × (w.D → ℕ) × fiber3 α :=
  (Ideal.Quotient.mk 𝔫 (lift2 (w.galoisConjugateBasis component2) (p.1 α)), coordinateQuotient2 (Ω α) (p.1 α), p.2 α)

theorem mutually_indep_initial_node_label (w : Setup2 L) (component2 : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ)
    {E : SampleDomain → (∀ α, ResidueVector w.D (q α)) × (∀ α, fiber3 α)} (hE : Uniform2 E) :
    mutuallyIndep fun α ω => initialNodeLabel w component2 𝔫 Ω α (E ω) := by
  have h1 : Uniform2 fun ω α => ((E ω).1 α, (E ω).2 α) := Locality.nondegenerate_comp_equiv hE (prodPiEquivPiProd2 _ _)
  have h2 : mutuallyIndep fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((nondegenerate_family_iff (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact mutuallyIndep_comp h2 fun α (p : ResidueVector w.D (q α) × fiber3 α) =>
    (Ideal.Quotient.mk 𝔫 (lift2 (w.galoisConjugateBasis component2) p.1), coordinateQuotient2 (Ω α) p.1, p.2)

theorem equivariant_polar_family_mix_rows (w : Setup2 L) (component2 : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (s : σ → ℝ≥0) :
    EquivariantPolarFamily (fun E : SampleDomain → (∀ α, ResidueVector w.D (q α)) × (∀ α, fiber3 α) =>
      mixRows w.W (fun α ω => initialNodeLabel w component2 𝔫 Ω α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => initialNodeLabel w component2 𝔫 Ω α (E ω) := fun α => hE.1.comp (initialNodeLabel w component2 𝔫 Ω α)
    unfold mixRows
    rw [smul_finset_box_sum]
    congr 1
    funext α
    rw [smul_comm g (s α), smul_partitionElement g (hL α)]
    rfl
  · exact (fixed_polar_tangent_realization w.toLocalExpansionData).coneSum fun α _ =>
      (fixed_polar_tangent_realization w.toLocalExpansionData).smul _ _ (polar_partitionElement (hE.1.comp (initialNodeLabel w component2 𝔫 Ω α)))

theorem mix_rows_initial_node_label_admissible (w : Setup2 L) (component2 : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (s : σ → ℝ≥0)
    {E : SampleDomain → (∀ α, ResidueVector w.D (q α)) × (∀ α, fiber3 α)} (hE : Uniform2 E) :
    InAdaptedPathRange w.toLocalExpansionData (mixRows w.W (fun α ω => initialNodeLabel w component2 𝔫 Ω α (E ω)) s) :=
  mixRows_mem_adapted_path_range _ (mutually_indep_initial_node_label w component2 𝔫 Ω hE) s

theorem finset_box_sum_prod_swap (w : Setup2 L) {ι : Type} [Fintype ι] [DecidableEq ι]
    {Γ : σ × ι → Type} {Z : ∀ k, SampleDomain → Γ k} (hDataZ : mutuallyIndep Z) (u : σ × ι → w.W.M.F)
    (hu : ∀ k, InFixedPolar (u k) ∧ Invariant2 (Z k) (u k)) :
    coneSum Finset.univ u = coneSum Finset.univ fun i => coneSum Finset.univ fun α => u (α, i) := by
  haveI : w.W.IsDense := w.toExt.isDense
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hDataZ (x := u) hu
  exact boxSum_prod hK u hmem

theorem absorb_combined_height_errors {N k A β T supportedSet ε radius7 z δ ζ ϱ : ℝ}
    (hnum : N * k * β / (2 * T) + N * ((supportedSet + 1) * (ε * √k) + δ) * ϱ +
      (√N * (ζ + ((supportedSet + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * ϱ ≤ N * k * (β / T + 400 * supportedSet * ε * radius7 * √z)) :
    N * (A - k * (β / T) - k * (400 * supportedSet * ε * radius7 * √z)) ≤
      N * (A - k * (β / (2 * T)) - ((supportedSet + 1) * (ε * √k) + δ) * ϱ) -
        (√N * (ζ + ((supportedSet + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * ϱ := by
  linear_combination hnum

end CombinedHeightAssembly

theorem quantitative_estimate_of_height_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : BandApproximantExists L) :
    CombinedHeightEstimate L := by
  obtain ⟨c₀, hBaseEstimate⟩ := local_box_estimate_of_perturbation L hH (profile_perturbation_bound_of_band_approximant hH)
  refine ⟨max c₀ 12, ?_⟩
  intro w sc g hApply component2 σ _ _ hCardSigma S hFinite hi hVSub q _ z hq hqz hZBound J R D ε hFamilyEstimate hR1 hRG hGEq hε0 hLeOne Ω hOneLeOmega
    hMapRel2 Ps hPrimes2 π 𝔫 hπ s radius7 hs hSLe4 hRadiusNonneg3 N hNLeT hNBeta fiber3 _ _ _ hThetaLeRoot2 X Rx hU ν hνs hNuEq8
  have hc0 : c₀ ≤ max c₀ 12 := le_max_left _ _
  have hTwelveLeMax : 12 ≤ max c₀ 12 := le_max_right _ _
  have hHundredLeT : 100 ≤ sc.T := sc.hundred_le_T
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hTNonneg : 0 ≤ sc.T := by linarith
  have hOneLeTPow : 1 ≤ sc.T ^ max c₀ 12 := one_le_pow₀ hOneLeT
  have hTPowLeBeta : sc.T ^ max c₀ 12 ≤ g.β := hApply.1.2.2.2.1
  have hOneLeBeta : 1 ≤ g.β := le_trans hOneLeTPow hTPowLeBeta
  have hOneLeBetaT : 1 ≤ g.β * sc.T := by nlinarith
  have hN1 : (1 : ℝ) ≤ N := le_trans hOneLeTPow hNLeT
  have hOneLeNatN : 1 ≤ N := by exact_mod_cast hN1
  have hApplyBase : w.HasBalancedWitness c₀ sc g := Setup2.HasBalancedWitness.mono w hc0 hApply
  have hOneLeParam : 1 ≤ w.supportedSet := by linarith [w.growthBound4.hundred]
  have hParamLeT : w.supportedSet ≤ sc.T := le_trans (le_self_pow₀ hOneLeParam (by norm_num)) hApply.2.2.2
  have hTPowLeMaxPow : sc.T ^ c₀ ≤ sc.T ^ max c₀ 12 := pow_le_pow_right₀ hOneLeT hc0
  have hBetaTPowLeMaxPow : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ hOneLeBetaT hc0
  have hProductLeQ : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left hBetaTPowLeMaxPow hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      exact le_trans h0 (Nat.cast_nonneg _)
  have hOmegaTPowLeQ : ∀ α, (Ω α : ℝ) * sc.T ^ c₀ ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left hTPowLeMaxPow (Nat.cast_nonneg _)) (hMapRel2 α)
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
    · exact (Ext.IsRat.topPath).mono (pow_nonneg (by linarith) _)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _))
    · have h0 : w.combinedApproximant (fun k : σ × Fin N => J k.1) X = 0 := by
        unfold Setup2.combinedApproximant
        rw [Finset.univ_eq_empty, boxSum_empty]
      rw [h0, dist_self]
      have h4 : 0 ≤ 4 * w.supportedSet * (ε + 1 / sc.T) := by
        have : 0 ≤ 1 / sc.T := by positivity
        have : 0 ≤ ε + 1 / sc.T := by linarith
        positivity
      exact mul_nonneg h4 (Real.sqrt_nonneg _)
    · rw [adjustedD_zero w.toLocalExpansionData ν]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _)
  set k : ℝ := (Fintype.card σ : ℝ) with hk
  have hOneLeK : 1 ≤ k := by
    rw [hk]
    exact_mod_cast Fintype.card_pos
  have hZNonneg : 0 ≤ z := by
    obtain ⟨α⟩ := hσ
    have hOneLeQ : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hOneLeQ)) (hqz α)
  have hTPowNineLeN : sc.T ^ 9 ≤ N := le_trans (pow_le_pow_right₀ hOneLeT (by omega)) hNLeT
  set sM : Place2 L → ℝ := fun p => min (radius7 p) (g.β * sc.T) with hSMDef
  have hSMNonneg : ∀ p, 0 ≤ sM p := fun p => le_min (hRadiusNonneg3 p) (by linarith)
  have hSMLeBetaT : ∀ p, sM p ≤ g.β * sc.T := fun p => min_le_right _ _
  have hSLeSM : ∀ α p, s α p ≤ sM p := by
    intro α p
    refine le_min (hSLe4 α p) ?_
    rcases hs α p with h0 | h0
    · rw [h0]; linarith
    · exact h0.2
  let evalMap : (SampleDomain → ∀ α, ResidueVector w.D (q α)) → w.W.M.F := fun E => w.combinedApproximant J fun α ω => E ω α
  let tt : Place2 L → (SampleDomain → (∀ α, ResidueVector w.D (q α)) × (∀ α, fiber3 α)) → w.W.M.F := fun p E =>
    mixRows w.W (fun α ω => CombinedHeightAssembly.initialNodeLabel w component2 (𝔫 p) Ω α (E ω)) fun α => (s α p).toNNReal
  let γ : Place2 L → ℝ := fun p => ∑ α, ((S α).cappedRectangleSumAboveCutoff (hi α) (s α p) (p.1.P : ℕ) - g.β / (2 * sc.T))
  let ϱ : Place2 L → ℝ := fun p => 10 * sM p * Real.sqrt (k * z)
  have hExistsFiniteModel : ∀ p : Place2 L, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (SampleDomain → Θ) → w.W.M.F),
      Eqv r ∧ (∀ G, Uniform2 G → InFixedPolar (r G)) ∧ (p ∈ Ps → ∀ (E : SampleDomain → ∀ α, ResidueVector w.D (q α))
        (E' : SampleDomain → ∀ α, fiber3 α) (G : SampleDomain → Θ), Uniform2 (pair2 (pair2 E E') G) →
        γ p ≤ (w.stageFactor p).b (evalMap E) ((w.stageFactor p).nu2 (tt p (pair2 E E') ⊞₂ r G)) ∧
        norm2 (tt p (pair2 E E') ⊞₂ r G) ≤ ϱ p ∧ norm2 (r G) ≤ ϱ p) := by
    intro p
    by_cases hp : p ∈ Ps
    · obtain ⟨hι, hPiNeZero, hLower, hAux2, hNe, hCongruence, hnorm⟩ := hπ p hp
      have hA1 : (1 : ℝ) ≤ (Ideal.absNorm (𝔫 p) : ℝ) := by
        have hAbsNormNeZero : Ideal.absNorm (𝔫 p) ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hAbsNormNeZero
      have hrp : (1 : ℝ) ≤ (Ideal.absNorm (𝔫 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) :=
        Real.one_le_rpow hA1 (by positivity)
      have hTPowMulNormRootLeOmega : ∀ α, sc.T ^ c₀ * (Ideal.absNorm (𝔫 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α :=
        fun α => le_trans (mul_le_mul_of_nonneg_right hTPowLeMaxPow (by positivity)) (hnorm α)
      have hTPowLeOmega : ∀ α, sc.T ^ c₀ ≤ Ω α := fun α =>
        le_trans (le_mul_of_one_le_right (pow_nonneg hTNonneg _) hrp) (hTPowMulNormRootLeOmega α)
      obtain ⟨Θ, hThetaFirst, hThetaSecond, r, hr, hr0, hm⟩ := hBaseEstimate w sc g hApplyBase component2 σ hCardSigma S hFinite hi hVSub q z hProductLeQ hqz hZBound J Ω
        hOneLeOmega hTPowLeOmega hOmegaTPowLeQ p (hPrimes2 p hp) (π p) hι hPiNeZero hLower hAux2 (𝔫 p) hNe hCongruence hTPowMulNormRootLeOmega (fun α => s α p) (sM p)
        (fun α => hs α p) (fun α => hSLeSM α p) (hSMNonneg p) (hSMLeBetaT p) fiber3 hThetaLeRoot2
      exact ⟨Θ, hThetaFirst, hThetaSecond, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · exact ⟨PUnit, inferInstance, inferInstance, fun _ => 0, fun g' _ _ => action_zero g',
        fun _ _ => (CombinedHeightAssembly.fixed_polar_tangent_realization w.toLocalExpansionData).zero, fun h => absurd h hp⟩
  choose Θ hInt3 iN r hr hr0 hm using hExistsFiniteModel
  let _ : ∀ p, Fintype (Θ p) := hInt3
  have _ : ∀ p, Nonempty (Θ p) := iN
  let xByIndex : Fin N → SampleDomain → ∀ α, ResidueVector w.D (q α) := fun i ω α => X (α, i) ω
  let rxByIndex : Fin N → SampleDomain → ∀ α, fiber3 α := fun i ω α => Rx (α, i) ω
  let familyReindexEquiv : (∀ k : σ × Fin N, ResidueVector w.D (q k.1) × fiber3 k.1) ≃
      (Fin N → (∀ α, ResidueVector w.D (q α)) × (∀ α, fiber3 α)) :=
    { toFun := fun f i => (fun α => (f (α, i)).1, fun α => (f (α, i)).2)
      invFun := fun f k => ((f k.2).1 k.1, (f k.2).2 k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUs : Uniform2 fun ω i => (xByIndex i ω, rxByIndex i ω) := Locality.nondegenerate_comp_equiv hU familyReindexEquiv
  have hPairFamilyNondeg := (nondegenerate_family_iff (E := fun k ω => (X k ω, Rx k ω))).mp hU
  have hXNondeg : ∀ k, Uniform2 (X k) := fun k => ((nondegenerate_pair_iff (E := X k) (E' := Rx k)).1 (hPairFamilyNondeg.1 k)).1
  have hNuEqBoxSumValue : ∀ p ∈ Ps, ν.n p = (w.stageFactor p).nu2 (coneSum Finset.univ fun i => tt p (pair2 (xByIndex i) (rxByIndex i))) := by
    intro p hp
    rw [hNuEq8 p hp]
    congr 1
    refine CombinedHeightAssembly.finset_box_sum_prod_swap w hPairFamilyNondeg.2 _ fun k => ⟨?_, ?_⟩
    · exact (CombinedHeightAssembly.fixed_polar_tangent_realization w.toLocalExpansionData).smul _ _ (polar_partitionElement ((hPairFamilyNondeg.1 k).1.comp
        fun pr : ResidueVector w.D (q k.1) × fiber3 k.1 =>
          (Ideal.Quotient.mk (𝔫 p) (lift2 (w.galoisConjugateBasis component2) pr.1), coordinateQuotient2 (Ω k.1) pr.1, pr.2)))
    · refine (stabilizer_fixed_closed_subcone _).1.smul _ _ ((partitionElement_fixedByStabilizer ((hPairFamilyNondeg.1 k).1.comp
        fun pr : ResidueVector w.D (q k.1) × fiber3 k.1 =>
          (Ideal.Quotient.mk (𝔫 p) (lift2 (w.galoisConjugateBasis component2) pr.1), coordinateQuotient2 (Ω k.1) pr.1, pr.2))).mono ?_)
      intro ω ω' e
      simp only [Function.comp, Prod.mk.injEq] at e ⊢
      rw [e.1, e.2]
      exact ⟨rfl, rfl, rfl⟩
  have hXEqBoxSum : w.combinedApproximant (fun k : σ × Fin N => J k.1) X = coneSum Finset.univ fun i => evalMap (xByIndex i) := by
    refine CombinedHeightAssembly.finset_box_sum_prod_swap w hPairFamilyNondeg.2 _ fun k => ⟨(J k.1).outputNode (X k) (hXNondeg k), ?_⟩
    exact ((J k.1).fix (X k) (hXNondeg k)).mono fun ω ω' e => congrArg Prod.fst e
  have hFamilyMapEqv : Eqv evalMap := by
    intro g' E hE
    show g' • coneSum Finset.univ _ = coneSum Finset.univ _
    rw [smul_finset_box_sum]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((nondegenerate_family_iff (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have hNondegImpliesProp : ∀ E, Uniform2 E → InFixedPolar (evalMap E) := fun E hE =>
    (CombinedHeightAssembly.fixed_polar_tangent_realization w.toLocalExpansionData).coneSum fun α _ =>
      (J α).outputNode _ ((nondegenerate_family_iff (E := fun α ω => E ω α)).mp hE |>.1 α)
  have hδ : (0 : ℝ) < 1 / (N * sc.T ^ 5) := by
    have : (0 : ℝ) < N * sc.T ^ 5 := mul_pos (by linarith) (pow_pos (by linarith) _)
    positivity
  have hδ1 : 1 / ((N : ℝ) * sc.T ^ 5) ≤ 1 := by
    rw [div_le_one (mul_pos (by linarith) (pow_pos (by linarith) _))]
    have : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ hOneLeT
    nlinarith
  have hTwoSqrtTMulKNonneg : 0 ≤ 2 * √sc.T * k := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
  obtain ⟨y, hy1, hy2, hRoundedAverage⟩ := exists_rounded_average w (adapted_path_distance_identity w.toLocalExpansionData) Θ Ps evalMap hFamilyMapEqv hNondegImpliesProp (R := R) (D := D)
    (ε' := ε * √k) (ζ := 2 * √sc.T * k) (δ := 1 / (N * sc.T ^ 5)) hR1 hδ hδ1
    (fun E hE => hFamilyEstimate (fun α ω => E ω α) hE) (fun E hE => combinedApproximant_norm_le w sc component2 J (fun α ω => E ω α) hE) tt
    (fun p => CombinedHeightAssembly.equivariant_polar_family_mix_rows w component2 (𝔫 p) Ω _) (fun p E hE => CombinedHeightAssembly.mix_rows_initial_node_label_admissible w component2 (𝔫 p) Ω _ hE)
    r hr hr0 γ ϱ (fun p hp E E' G hG => (hm p hp E E' G hG).1) (fun p hp E E' G hG => (hm p hp E E' G hG).2)
    hOneLeNatN xByIndex rxByIndex hUs ν hνs hNuEqBoxSumValue
  obtain ⟨m1, hFirstBound, hSecondBound, hMul⟩ := parameter_size_bounds (N := N) (R := R) (T := sc.T) (β := g.β) (G := sc.G) (k := k)
    (ε := ε) (δ := 1 / (N * sc.T ^ 5)) (supportedSet := w.supportedSet) hN1 hR1 hHundredLeT hOneLeParam hParamLeT hExpOneLeBetaG hOneLeK hε0 rfl
  have hPowTwelveLeMaxPow : ((N : ℝ) * R * sc.T) ^ 12 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ hOneLeNRT hTwelveLeMax
  have hpow2 : ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ 12 ≤
      ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ max c₀ 12 := pow_le_pow_right₀ hOneLeNRTLogBetaG hTwelveLeMax
  have hper : ∀ p ∈ Ps, w.logPrimeWeight p * ((N : ℝ) * ∑ α, ((S α).cappedRectangleSumAboveCutoff (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
      400 * w.supportedSet * ε * radius7 p * Real.sqrt z)) ≤ w.logPrimeWeight p * (N * (γ p - ((w.supportedSet + 1) * (ε * √k) +
        1 / (N * sc.T ^ 5)) * ϱ p) - (√N * (2 * √sc.T * k + ((w.supportedSet + 1) * (ε * √k) + 1 / (N * sc.T ^ 5))) +
          32 * N ^ 2 * (1 / (N * sc.T ^ 5))) * ϱ p) := by
    intro p _
    have hwt : 0 ≤ w.logPrimeWeight p :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
    have hnum := combined_error_terms_le (T := sc.T) (N := N) (k := k) (z := z) (ε := ε) (β := g.β)
      (ζ := 2 * √sc.T * k) (radius7 := radius7 p) (δ := 1 / (N * sc.T ^ 5)) (supportedSet := w.supportedSet) hHundredLeT hOneLeParam hParamLeT hOneLeK hCardSigma
      hZNonneg hZBound hε0 hLeOne hTPowNineLeN hNBeta hTwoSqrtTMulKNonneg le_rfl (hRadiusNonneg3 p) rfl
    have e1 : ∑ α, ((S α).cappedRectangleSumAboveCutoff (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T - 400 * w.supportedSet * ε * radius7 p * Real.sqrt z) =
        ∑ α, (S α).cappedRectangleSumAboveCutoff (hi α) (s α p) (p.1.P : ℕ) - k * (g.β / sc.T) -
          k * (400 * w.supportedSet * ε * radius7 p * Real.sqrt z) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have e2 : γ p = ∑ α, (S α).cappedRectangleSumAboveCutoff (hi α) (s α p) (p.1.P : ℕ) - k * (g.β / (2 * sc.T)) := by
      simp only [γ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have hRhoDef : ϱ p = 10 * min (radius7 p) (g.β * sc.T) * √(k * z) := rfl
    rw [e1, e2, hRhoDef]
    exact mul_le_mul_of_nonneg_left (CombinedHeightAssembly.absorb_combined_height_errors hnum) hwt
  have hsum := Finset.sum_le_sum hper
  refine ⟨y, hy1.mono (m1.trans hPowTwelveLeMaxPow) (by linarith), ?_, ?_⟩
  · rw [hXEqBoxSum]
    exact hy2.trans hMul
  · have hScaledDifference : (N : ℝ) * (D - ∑ p ∈ Ps, w.logPrimeWeight p * ∑ α, ((S α).cappedRectangleSumAboveCutoff (hi α) (s α p) (p.1.P : ℕ) -
        g.β / sc.T - 400 * w.supportedSet * ε * radius7 p * Real.sqrt z)) = N * D - ∑ p ∈ Ps, w.logPrimeWeight p *
          ((N : ℝ) * ∑ α, ((S α).cappedRectangleSumAboveCutoff (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
            400 * w.supportedSet * ε * radius7 p * Real.sqrt z)) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [hScaledDifference]
    linarith

end ZeroEstimates.Field.Quantitative2
