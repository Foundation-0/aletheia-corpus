/- Reading edition
Weakens the exponent in profile perturbation data, transports integer shift witnesses back
to the original data, and proves norm invariance under renaming.
-/

module
public import P.ZeroEstimates.R.RectangleChangesAndResidueMixtures
public import P.ZeroEstimates.P.PrimePowerModulusAdmissibility
public import P.ZeroEstimates.Q.QuantitativeMainBoundComponents
public import P.ZeroEstimates.R.ReindexedProfilePerturbationWitnesses
public import P.ZeroEstimates.D.DyadicWeightTestEstimates
public import P.ZeroEstimates.T.TransvectionRenamingAndLiftBounds
public import P.ZeroEstimates.M.MixedRowDistanceAndEntropyBounds
public import P.ZeroEstimates.F.FreshCoordinateResidueComparison
public import P.ZeroEstimates.A.AdaptedRangeOfMixedResidueRows
public import P.ZeroEstimates.N.NondegenerateCoordinatePairs
public import P.ZeroEstimates.S.ScaleAndQuotientErrorEstimates
public import P.ZeroEstimates.G.GaussianTruncationLocalApproximation
public import P.ZeroEstimates.S.SmallSetIntegerShiftWitness
public import P.ZeroEstimates.L.LocalExpansionHeightLemmas
public import P.ZeroEstimates.S.ScalingAndApproximationCongruence
public import P.PrimeCoordinates.G.GeneratorPencilsAndCoordinateReduction
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.Auxiliary.B.BoundedLevelsAndHeightEstimates
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FiltrationConstruction

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c c' : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)]

def mono (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers) (h : c' ≤ c) (hOneLeBetaT6 : 1 ≤ g.β * sc.T) :
    ProfilePerturbationData w sc g c' σ₀ σ₁ bound12 indexType2 N AlgNumbers :=
  { transfer16 with
    qBounds := fun γ => ⟨by
        have h1 : (g.β * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ hOneLeBetaT6 h
        have h2 := (transfer16.qBounds γ).1
        rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
        · exact (mul_le_mul_of_nonneg_left h1 hY).trans h2
        · nlinarith [Nat.cast_nonneg (α := ℝ) (AlgNumbers γ), pow_nonneg (zero_le_one.trans hOneLeBetaT6) c'], (transfer16.qBounds γ).2⟩
    cardBounds := ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.hundred_le_T]) h)
        (Nat.cast_nonneg _)).trans transfer16.cardBounds.1, transfer16.cardBounds.2⟩ }

def ofMono (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers) (h : c' ≤ c) (hOneLeBetaT6 : 1 ≤ g.β * sc.T)
    {F : Finset (𝓞 L)} (FrobeniusProjectiveFiltration : IntegerShiftWitness (mono transfer16 h hOneLeBetaT6) F) : IntegerShiftWitness transfer16 F :=
  { FrobeniusProjectiveFiltration with }

theorem normOf_smul (W : EquivariantModel L) (g : RenamingGroup) (y : W.M.F) : norm2 (g • y) = norm2 y := by
  have h := EquivariantModel.inner_actOn (A := W) g y y
  rw [MetricCone.inner_self, MetricCone.inner_self, ← EquivariantModel.smul_eq_actOn] at h
  exact (pow_left_inj₀ (MetricCone.normOf_nonneg _) (MetricCone.normOf_nonneg _) two_ne_zero).1 h

theorem band_transfer {g : ExtendedGridPoint} {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {x y : ν} {τ : L ≃ₐ[ℚ] L}
    {lo hi hi' : ℝ} (h : singleRectangleChange (g := g) a x y τ lo hi) (hh : hi ≤ hi') : singleRectangleChange (g := g) a x y τ lo hi' := by
  obtain ⟨A, B, h1, h2, h3, h4, hD⟩ := h
  exact ⟨A, B, h1, h2, h3, h4, fun i => ⟨(hD i).1, (hD i).2.1, (hD i).2.2.1, fun hNonzero =>
    ⟨((hD i).2.2.2 hNonzero).1, ((hD i).2.2.2 hNonzero).2.trans hh⟩⟩⟩

end FiltrationConstruction

set_option maxHeartbeats 800000 in
theorem dropUnit (hH : BandApproximantExists L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2), tolerance2 ≤ (sc.T ^ 5)⁻¹ →
      K.IsAdmissibleProfileFamily AlgNumbers a → (Fintype.card ν : ℝ) ≤ cardBound ^ 4 →
    ∀ X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ), Uniform2 (fun o γ => X γ o) → norm2 (Λ.point2 X) ^ 2 ≤ cardBound ^ 6 →
    ∀ (x y : ν) (lo hi lam : ℝ), x ≠ y → σ ≠ 1 → cardBound ^ 39 ≤ g.β → singleRectangleChange (g := g) a x y σ lo hi → g.β ≤ lo →
      hi ≤ lam → 0 ≤ lam → K.AdmissibleModulus (AlgNumbers y) → (AlgNumbers y : ℝ) * K.Γ ≤ AlgNumbers x → (Fintype.card w.D : ℝ) * Real.log (AlgNumbers x) ≤ cardBound →
    ∀ (pos : κ → ν), Function.Injective pos → ∀ α₀ : κ, pos α₀ = x → y ∉ Set.range pos →
    ∀ s : κ → ℝ≥0, (∀ α, (s α : ℝ) ≤ g.β * cardBound) →
      (w.stageFactor p).b (Λ.point2 X) (stageResidueMixture w p X pos s) ≤
        (w.stageFactor p).b (Λ.point2 X) (stageResidueMixture w p X (Function.update pos α₀ y) s) +
          16 * Real.log (g.β * cardBound ^ 61) * lam + g.β * cardBound ^ (-50 : ℤ) := by

  obtain ⟨cs, hcs⟩ := exists_integerShiftWitness hH
  refine ⟨max 1000 cs, le_max_left _ _, ?_⟩
  intro c hc cF hcF w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ hLambda hK hν X hX hΦ x y lo hi lam hxy hσ hβ hLamBound2
    hlo hhi hLamLowerBound hNValid hQ hLogQBound6 pos hpos α₀ hα₀ hy s hs
  classical
  have hCLarge : 1000 ≤ c := le_trans (le_max_left _ _) hc
  have hCsLeC : cs ≤ c := le_trans (le_max_right _ _) hc
  have width_params_exist := K.width_params_exist
  have hKSpec := K.cardBound_ge_hundred
  have hOneLeCardBound : (1 : ℝ) ≤ cardBound := by linarith
  have hTEq := K.T_eq
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPowLeBeta : sc.T ^ c ≤ g.β := width_params_exist.1.2.2.2.1
  have hInvBetaLeTau : g.β⁻¹ ≤ sc.τ := width_params_exist.1.1.2
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans hTPowLeBeta
  have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hXNondeg : ∀ γ, Uniform2 (X γ) := (nondegenerate_family_iff.1 hX).1
  have hXY : Uniform2 (pair2 (X x) (X y)) := CoordinatePairs.nondegenerate_pair_of_ne3 X hX hxy
  have hOneLeCardD : 1 ≤ Fintype.card w.D := by
    haveI : Nonempty w.D := (w.galoisConjugateBasis 1).index_nonempty
    exact Fintype.card_pos
  have hP2 : 2 ≤ underlyingPrime p := p.1.P.2.two_le
  have hP1 : (1 : ℝ) ≤ underlyingPrime p := by exact_mod_cast (by omega : 1 ≤ underlyingPrime p)
  have hPPowLeBound : (underlyingPrime p : ℝ) ^ Fintype.card w.D ≤ cardBound := K.prime_pow_card_le
  have hPLeBound : (underlyingPrime p : ℝ) ≤ cardBound := (le_self_pow₀ hP1 (by omega)).trans hPPowLeBound
  have hCardLeBound : (Fintype.card w.D : ℝ) ≤ cardBound := by
    have h1 : (Fintype.card w.D : ℝ) ≤ 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2 : (2 : ℝ) ^ Fintype.card w.D ≤ (underlyingPrime p : ℝ) ^ Fintype.card w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
    linarith
  have hBetaCardCubeLeGamma : (g.β * cardBound) ^ 3 ≤ (K.Γ : ℝ) := K.cube_le_gamma
  obtain ⟨hyNeZero, hGammaSqDvd, -, hValidRest⟩ := hNValid
  have hGammaSqLe : (K.Γ : ℝ) ^ 2 ≤ AlgNumbers y := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hyNeZero) hGammaSqDvd
  have hBetaLeGamma : g.β ≤ K.Γ := by
    have h1 : g.β ≤ g.β * cardBound := le_mul_of_one_le_right (by linarith) hOneLeCardBound
    have h2 : g.β * cardBound ≤ (g.β * cardBound) ^ 3 := le_self_pow₀ (by nlinarith) (by norm_num)
    linarith
  have hOneLeGamma : (1 : ℝ) ≤ K.Γ := hOneLeBeta.trans hBetaLeGamma
  have hGammaLeSq : (K.Γ : ℝ) ≤ (K.Γ : ℝ) ^ 2 := le_self_pow₀ hOneLeGamma (by norm_num)
  have hLogBetaLe : Real.log g.β ≤ sc.T := by
    have hy1 : (1 : ℝ) ≤ AlgNumbers y := by linarith
    have h1 : Real.log g.β ≤ Real.log (AlgNumbers y) := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (AlgNumbers y) ≤ (Fintype.card w.D : ℝ) * Real.log (AlgNumbers y) :=
      le_mul_of_one_le_left (Real.log_nonneg hy1) (by exact_mod_cast hOneLeCardD)
    have h3 : cardBound ≤ sc.T := by rw [hTEq]; exact le_self_pow₀ hOneLeCardBound (by norm_num)
    linarith
  have hYMulLeX : (AlgNumbers y : ℝ) * sc.T ^ c ≤ AlgNumbers x := by
    have : (AlgNumbers y : ℝ) * sc.T ^ c ≤ AlgNumbers y * K.Γ := mul_le_mul_of_nonneg_left (hTPowLeBeta.trans hBetaLeGamma) (Nat.cast_nonneg _)
    linarith
  have hPDvdY : underlyingPrime p ∣ AlgNumbers y := by
    obtain ⟨k, hk⟩ := K.gamma_is_prime_power
    have hKNeZero : k ≠ 0 := by
      rintro rfl
      have h1 : (K.Γ : ℝ) = 1 := by rw [hk]; simp
      have h2 : (100 : ℝ) ≤ g.β * cardBound := by nlinarith
      have h3 := pow_le_pow_left₀ (by norm_num) h2 3
      norm_num at h3
      linarith
    exact ((dvd_pow_self _ hKNeZero).trans (hk ▸ dvd_pow_self _ two_ne_zero)).trans hGammaSqDvd
  have hBetaLeMul : g.β ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hOneLeT)
  obtain ⟨transfer16, hDSpec⟩ := HeightEstimates14.exists_merge_witness K hcF (by omega) hK (by linarith) hX hxy hYMulLeX σ le_rfl hBetaLeMul
    (HeightEstimates14.interlace_of_singleRectangleChange hLamBound2) (HeightEstimates14.band_gap_bound_of_window hLamBound2 hOneLeT hlo le_rfl (Or.inr rfl)) (HeightEstimates14.eq_off_of_singleRectangleChange hLamBound2)
  have hSumAux := hDSpec
  obtain ⟨hSStruct, hSAux, hSIdentity, -, -, hSU, -, -⟩ := hSumAux
  let FrobeniusProjectiveFiltration : IntegerShiftWitness transfer16 ∅ := FiltrationConstruction.ofMono transfer16 hCsLeC hOneLeBetaT
    (hcs w sc g (Setup2.HasBalancedWitness.mono w hCsLeC width_params_exist) _ Unit _ _ _ _ (FiltrationConstruction.mono transfer16 hCsLeC hOneLeBetaT) ∅ (by simp)).some
  choose G hLower19 hGSq hGCube using fun u : ℤ => ModelAction.exists_rename_transvection_pair w X hX hxy u
  let sh : ℤ → SampleDomain → ResidueVector w.D (AlgNumbers x) := fun u => w.shiftByIntegralVector 1 (X x) (fun o => (u : 𝓞 L) * w.galoisIntegerLift 1 (X y) o)
  let shiftedFamily : ℤ → ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ) := fun u => Function.update X x (sh u)
  have hGX : ∀ u γ, rename2 (G u) (X γ) = shiftedFamily u γ := by
    intro u γ
    by_cases h : γ = x
    · cases h; simp [shiftedFamily, sh, hLower19 u]
    · simp [shiftedFamily, Function.update_of_ne h, (hGCube u γ h).1]
  have hxs : ∀ u, G u • Λ.point2 X = Λ.point2 (shiftedFamily u) := fun u => ModelAction.smul_point_to_model_of_rename Λ X (shiftedFamily u) hXNondeg (G u) (hGX u)
  let xs : ℕ → w.W.M.F := fun u => Λ.point2 (shiftedFamily u)
  have hModelNormLe : norm2 (Λ.point2 X) ≤ cardBound ^ 3 := by
    have h6 : norm2 (Λ.point2 X) ^ 2 ≤ (cardBound ^ 3) ^ 2 := by rw [← pow_mul]; exact hΦ
    exact (pow_le_pow_iff_left₀ (MetricCone.normOf_nonneg _) (by positivity) two_ne_zero).1 h6
  have hxn : ∀ u, norm2 (xs u) ≤ cardBound ^ 3 := fun u => by
    show norm2 (Λ.point2 (shiftedFamily u)) ≤ _
    rw [← hxs u, FiltrationConstruction.normOf_smul]; exact hModelNormLe
  have hunif : ∀ u, Uniform2 (sh u) := fun u => by show Uniform2 (w.shiftByIntegralVector 1 (X x) _); rw [← hLower19 u]; exact (hXNondeg x).rename2 _
  have hTauFixesInt : ∀ u : ℕ, transfer16.τ • ((u : ℤ) : 𝓞 L) = ((u : ℤ) : 𝓞 L) := fun u =>
    map_intCast (MulSemiringAction.toRingHom _ (𝓞 L) transfer16.τ) (u : ℤ)
  have hSmallU : ∀ u : ℕ, (u : ℝ) ≤ 8 * underlyingPrime p * g.β * sc.T ^ 2 →
      dist (((FrobeniusProjectiveFiltration.k : ℝ≥0))⁻¹ • (FrobeniusProjectiveFiltration.D.supportFiltration.eval2 (((u : 𝓞 L) : L), 1)).center2) (transfer16.betaScale2.toNNReal • xs u) ≤
        g.β / sc.T ^ 9 := by
    intro u hu
    have hoff : ∀ v, transfer16.τ • ((u : ℤ) : 𝓞 L) ≠ ((FrobeniusProjectiveFiltration.cN v : ℤ) : 𝓞 L) := by
      intro v; rw [hTauFixesInt]; intro h
      have h1 := (FrobeniusProjectiveFiltration.cN_bounds v).2
      have h' : (u : ℤ) = FrobeniusProjectiveFiltration.cN v := by exact_mod_cast h
      omega
    have hh : Real.log (1 + NumberField.house ((((u : ℤ) : 𝓞 L)) : L)) ≤ sc.T ^ 2 := by
      have e : ((((u : ℤ) : 𝓞 L)) : L) = ((u : ℤ) : L) := by simp
      rw [e, NumberField.house_intCast]
      simpa using QuantitativeBounds3.log_one_add_le_sq2 hKSpec hTEq hOneLeBeta hLogBetaLe hP1 hPLeBound (Nat.cast_nonneg u) hu
    have hpr : prob (fun o => w.galoisIntegerLift 1 (sh u) o ≠ transfer16.V none o + ((u : ℤ) : 𝓞 L) * transfer16.V (some (.inr transfer16.j)) o) ≤
        sc.τ / 4 := by
      have e : (fun o => w.galoisIntegerLift 1 (sh u) o ≠ transfer16.V none o + ((u : ℤ) : 𝓞 L) * transfer16.V (some (.inr transfer16.j)) o) =
          (fun o => w.galoisIntegerLift 1 (sh u) o ≠ w.galoisIntegerLift 1 (X x) o + ((u : ℤ) : 𝓞 L) * w.galoisIntegerLift 1 (X y) o) := by
        have hVNone : transfer16.V none = w.galoisIntegerLift 1 (X x) := by rw [← hSIdentity]; rfl
        have hVSome : transfer16.V (some (.inr transfer16.j)) = w.galoisIntegerLift 1 (X y) := by rw [← hSU]; rfl
        rw [hVNone, hVSome]
      rw [e]
      refine (ModelAction.prob_lift_transvection_ne_add_le w hXY (u : ℤ)).trans ?_
      have := (QuantitativeBounds3.scaled_quotient_error_bounds hKSpec hTEq hCLarge hTPowLeBeta hInvBetaLeTau (by positivity) hCardLeBound hP1 hPLeBound (Nat.cast_nonneg u) hu hBetaCardCubeLeGamma
        (Nat.cast_nonneg _) hQ).1
      simpa using this
    have h := FrobeniusProjectiveFiltration.projection_of_avoidance ((u : ℤ) : 𝓞 L) hoff hh (w.galoisIntegerLift 1 (sh u)) ((hunif u).1.comp (lift2 (w.galoisConjugateBasis 1))) hpr (xs u)
      (HeightEstimates14.good_combined_point_update K hK hX hDSpec Λ (sh u) (hunif u))
    have e2 : (((transfer16.τ • ((u : ℤ) : 𝓞 L) : 𝓞 L)) : L) = ((u : 𝓞 L) : L) := by rw [hTauFixesInt]; simp
    rw [e2] at h
    exact h
  have hN1 : 1 ≤ underlyingPrime p ^ Fintype.card w.D := Nat.one_le_pow _ _ (by omega)
  have hrange : ∀ f : SampleDomain → algClosureZMod p.1.P, (∀ o, f o ∈ Set.range p.1.ι) →
      (Set.range f).ncard ≤ underlyingPrime p ^ Fintype.card w.D := ModelAction.ncard_range_le_pow_card w p
  have hLogPPowLe : Real.log ((underlyingPrime p ^ Fintype.card w.D : ℕ) : ℝ) ≤ cardBound := by
    have h1 : Real.log ((underlyingPrime p ^ Fintype.card w.D : ℕ) : ℝ) ≤ Real.log cardBound :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < underlyingPrime p ^ Fintype.card w.D)) (by push_cast; exact hPPowLeBound)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < cardBound by linarith)
    linarith
  set z := mixRows w.W (fun α => residueLiftMap p (X (pos α))) s with hzDef2
  have hZProp : InAdaptedPathRange w.toLocalExpansionData z := LocalExpansion3.mixRows_mem_adapted_range w p X hX pos hpos s
  have hZNormLe : norm2 z ≤ g.β * cardBound ^ 3 := by
    have h := ExpansionBounds3.norm_mixRows_le (h := w.toLocalExpansionData) (fun α => residueLiftMap p (X (pos α)))
      (fun α => (hXNondeg _).1.comp (fun v => p.1.ι (lift2 (w.galoisConjugateBasis 1) v))) hN1 (fun α => hrange _ fun o => ⟨_, rfl⟩) s
    have hsq : Real.sqrt (Real.log ((underlyingPrime p ^ Fintype.card w.D : ℕ) : ℝ)) ≤ cardBound := by
      have h1 : Real.log ((underlyingPrime p ^ Fintype.card w.D : ℕ) : ℝ) ≤ cardBound ^ 2 := hLogPPowLe.trans (by nlinarith)
      calc Real.sqrt _ ≤ Real.sqrt (cardBound ^ 2) := Real.sqrt_le_sqrt h1
        _ = cardBound := Real.sqrt_sq (by linarith)
    have hsum : ∑ α, (s α : ℝ) * Real.sqrt (Real.log ((underlyingPrime p ^ Fintype.card w.D : ℕ) : ℝ)) ≤
        ∑ _α : κ, g.β * cardBound * cardBound :=
      Finset.sum_le_sum fun α _ => mul_le_mul (hs α) hsq (Real.sqrt_nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hκ : (Fintype.card κ : ℝ) ≤ cardBound := K.card
    calc norm2 z ≤ _ := h
      _ ≤ _ := hsum
      _ ≤ cardBound * (g.β * cardBound * cardBound) := mul_le_mul_of_nonneg_right hκ (by positivity)
      _ = g.β * cardBound ^ 3 := by ring
  obtain ⟨u₀, u₁, hU0Mod, hU1Mod, hUAux, hu₁, hDegreeBound⟩ :=
    StepComparison.frobeniusScore_step_comparison transfer16 FrobeniusProjectiveFiltration width_params_exist hCLarge cardBound hTEq hKSpec hβ hLogBetaLe p hPLeBound hSAux z hZProp hZNormLe xs hSmallU hxn
  have hBInvariant : ∀ (γ : RenamingGroup) (u t : w.W.M.F),
      (w.stageFactor p).b (γ • u) ((w.stageFactor p).nu2 (γ • t)) = (w.stageFactor p).b u ((w.stageFactor p).nu2 t) := fun γ u t => by
    rw [EquivariantModel.smul_eq_actOn, EquivariantModel.smul_eq_actOn, w.toLocalExpansionData.nu_action p γ t, w.toLocalExpansionData.pairing_action_invariant p γ u]
  have hvol : ∀ t : w.W.M.F, (w.stageFactor p).volume3 ((w.stageFactor p).nu2 t) = 0 := fun t => GaussianTruncationApproximation.volume_stageMap_zero _ t
  have hBLipschitz : ∀ (u t t' : w.W.M.F), norm2 u ≤ cardBound ^ 3 →
      (w.stageFactor p).b u ((w.stageFactor p).nu2 t) ≤ (w.stageFactor p).b u ((w.stageFactor p).nu2 t') + 2 * cardBound ^ 3 * dist t t' := by
    intro u t t' hu
    have h1 := (w.stageFactor p).abs_pairing_sub_le_norm u (hvol t) (hvol t')
    have h2 := GaussianTruncationApproximation.center_dist_le (w.stageFactor p) t t'
    have h3 : 0 ≤ dist ((w.stageFactor p).nu2 t) ((w.stageFactor p).nu2 t') := dist_nonneg
    have h5 : norm2 u * dist ((w.stageFactor p).nu2 t) ((w.stageFactor p).nu2 t') ≤ cardBound ^ 3 * dist t t' :=
      mul_le_mul hu h2 h3 (by positivity)
    have h6 := (abs_le.1 h1).2
    linarith
  let z₀ := mixRows w.W (fun α => residueLiftMap p (rename2 (G u₀) (X (pos α)))) s
  let z₁ := mixRows w.W (fun α => residueLiftMap p (rename2 (G u₁)⁻¹ (X (pos α)))) s
  let z₂ := mixRows w.W (Function.update (fun α => residueLiftMap p (X (pos α))) α₀
    (fun o => residueLiftMap p (X x) o - residueLiftMap p (X y) o)) s
  have hz₀ : G u₀ • z = z₀ := ModelAction.smul_mixRows_residueLiftMap w p (fun α => X (pos α)) (fun α => hXNondeg _) s (G u₀)
  have hz₁ : G u₁ • z₁ = z := by
    rw [ModelAction.smul_mixRows_residueLiftMap w p _ (fun α => (hXNondeg _).rename2 _) s (G u₁)]
    simp only [Locality.rename_rename_inv, z]
  set τ' : ℝ := (cardBound ^ 1000)⁻¹ with hτ'
  set errorSum : ℝ := ∑ α, (s α : ℝ) * (2 * hKBound6 τ' (Real.log ((underlyingPrime p ^ Fintype.card w.D : ℕ) : ℝ))) with hSumDef
  have hTauNonneg : 0 ≤ τ' := by positivity
  have hTauLeOne : τ' ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeCardBound)
  have hSmallIntU : ∀ u : ℤ, (u.natAbs : ℝ) ≤ 8 * underlyingPrime p * g.β * sc.T ^ 2 →
      prob (fun o => w.galoisIntegerLift 1 (w.shiftByIntegralVector 1 (X x) (fun o => (u : 𝓞 L) * w.galoisIntegerLift 1 (X y) o)) o ≠
        w.galoisIntegerLift 1 (X x) o + (u : 𝓞 L) * w.galoisIntegerLift 1 (X y) o) ≤ τ' := fun u hu =>
    (ModelAction.prob_lift_transvection_ne_add_le w hXY u).trans (QuantitativeBounds3.scaled_quotient_error_bounds hKSpec hTEq hCLarge hTPowLeBeta hInvBetaLeTau (by positivity) hCardLeBound hP1 hPLeBound
      (Nat.cast_nonneg _) hu hBetaCardCubeLeGamma (Nat.cast_nonneg _) hQ).2
  have hNonzero : ∀ α, α ≠ α₀ → pos α ≠ x := fun α hα h => hα (hpos (h.trans hα₀.symm))
  have hU0Cast : ((u₀ : ℤ) : algClosureZMod p.1.P) = 0 := by
    rw [Int.cast_natCast]; exact (CharP.cast_eq_zero_iff (algClosureZMod p.1.P) (underlyingPrime p) u₀).2 (Nat.dvd_of_mod_eq_zero hU0Mod)
  have hU1Cast : ((u₁ : ℤ) : algClosureZMod p.1.P) = 1 := by
    rw [Int.cast_natCast, CharP.cast_eq_mod (algClosureZMod p.1.P) (underlyingPrime p) u₁, hU1Mod, Nat.cast_one]
  have hd₀ : dist z₀ z ≤ errorSum := by
    refine ExpansionBounds3.dist_mixRows_le_of_mismatch (h := w.toLocalExpansionData) _ _ (fun α => ((hXNondeg _).rename2 _).1.comp (fun v => p.1.ι (lift2 (w.galoisConjugateBasis 1) v)))
      (fun α => (hXNondeg _).1.comp (fun v => p.1.ι (lift2 (w.galoisConjugateBasis 1) v))) (fun α => hrange _ fun o => ⟨_, rfl⟩)
      (fun α => hrange _ fun o => ⟨_, rfl⟩) hTauNonneg hTauLeOne (fun α => ?_) s
    by_cases hα : α = α₀
    · subst hα
      rw [hα₀, hLower19]
      refine (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono fun o ho heq => ho ?_).trans (hSmallIntU u₀ (by simpa using hUAux))
      show p.1.ι (w.galoisIntegerLift 1 _ o) = p.1.ι (w.galoisIntegerLift 1 (X x) o)
      rw [heq, map_add, map_mul, map_intCast, hU0Cast, zero_mul, add_zero]
    · rw [(hGCube _ _ (hNonzero α hα)).1, AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_eq_zero_of_impossible (fun o h => h rfl)]; exact hTauNonneg
  have hLocDiff : Loc (fun o => residueLiftMap p (X x) o - residueLiftMap p (X y) o) :=
    hXY.1.comp (fun v => p.1.ι (lift2 (w.galoisConjugateBasis 1) v.1) - p.1.ι (lift2 (w.galoisConjugateBasis 1) v.2))
  have hDiffMemRange : ∀ o, residueLiftMap p (X x) o - residueLiftMap p (X y) o ∈ Set.range p.1.ι := fun o => ⟨_, map_sub p.1.ι _ _⟩
  have hZ' : ∀ α, Function.update (fun α => residueLiftMap p (X (pos α))) α₀ (fun o => residueLiftMap p (X x) o - residueLiftMap p (X y) o) α =
      if α = α₀ then (fun o => residueLiftMap p (X x) o - residueLiftMap p (X y) o) else residueLiftMap p (X (pos α)) := fun α => by
    by_cases h : α = α₀
    · subst h; simp
    · simp [Function.update_of_ne h, h]
  have hd₁ : dist z₁ z₂ ≤ errorSum := by
    refine ExpansionBounds3.dist_mixRows_le_of_mismatch (h := w.toLocalExpansionData) _ _ (fun α => ((hXNondeg _).rename2 _).1.comp (fun v => p.1.ι (lift2 (w.galoisConjugateBasis 1) v)))
      (fun α => ?_) (fun α => hrange _ fun o => ⟨_, rfl⟩) (fun α => hrange _ fun o => ?_) hTauNonneg hTauLeOne (fun α => ?_) s
    · rw [hZ']; split_ifs
      · exact hLocDiff
      · exact (hXNondeg _).1.comp (fun v => p.1.ι (lift2 (w.galoisConjugateBasis 1) v))
    · rw [hZ']; split_ifs
      · exact hDiffMemRange o
      · exact ⟨_, rfl⟩
    · by_cases hα : α = α₀
      · subst hα
        rw [hZ', if_pos rfl, hα₀, hGSq, ← Int.cast_neg]
        have hw := hSmallIntU (-(u₁ : ℤ)) (by simpa using hu₁)
        refine le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono ?_) hw
        intro o ho heq
        apply ho
        show p.1.ι (w.galoisIntegerLift 1 _ o) = p.1.ι (w.galoisIntegerLift 1 (X x) o) - p.1.ι (w.galoisIntegerLift 1 (X y) o)
        rw [heq, map_add, map_mul, map_intCast, Int.cast_neg, hU1Cast]
        ring
      · rw [hZ', if_neg hα, (hGCube _ _ (hNonzero α hα)).2, AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_eq_zero_of_impossible (fun o h => h rfl)]; exact hTauNonneg
  have hBZ2Le : (w.stageFactor p).b (Λ.point2 X) ((w.stageFactor p).nu2 z₂) ≤
      (w.stageFactor p).b (Λ.point2 X) (stageResidueMixture w p X (Function.update pos α₀ y) s) :=
    SwapComparison.stagePairing_swap_le w p Λ X hX hxy hPDvdY pos hpos α₀ hα₀ hy s
  have hBPosLe : (w.stageFactor p).b (Λ.point2 X) (stageResidueMixture w p X pos s) ≤
      (w.stageFactor p).b (xs u₀) ((w.stageFactor p).nu2 z) + 2 * cardBound ^ 3 * dist z₀ z := by
    have e : (w.stageFactor p).b (Λ.point2 X) (stageResidueMixture w p X pos s) = (w.stageFactor p).b (xs u₀) ((w.stageFactor p).nu2 z₀) := by
      rw [← hz₀, show xs u₀ = G u₀ • Λ.point2 X from (hxs u₀).symm, hBInvariant]; rfl
    rw [e]; exact hBLipschitz _ _ _ (hxn _)
  have hBXsLe : (w.stageFactor p).b (xs u₁) ((w.stageFactor p).nu2 z) ≤
      (w.stageFactor p).b (Λ.point2 X) ((w.stageFactor p).nu2 z₂) + 2 * cardBound ^ 3 * dist z₁ z₂ := by
    have e : (w.stageFactor p).b (xs u₁) ((w.stageFactor p).nu2 z) = (w.stageFactor p).b (Λ.point2 X) ((w.stageFactor p).nu2 z₁) := by
      rw [← hz₁, show xs u₁ = G u₁ • Λ.point2 X from (hxs u₁).symm, hBInvariant]
    rw [e]; exact hBLipschitz _ _ _ hModelNormLe
  have hBetaNonneg : 0 ≤ g.β := by linarith
  have hCardBoundPos : 0 < cardBound := by linarith
  have hD1DivLe : max transfer16.D₁ 0 / g.β ≤ lam := by
    have hLamAux := FiltrationConstruction.band_transfer hLamBound2 (le_max_left hi 0)
    have h := HeightEstimates14.firstDefect_le_weight_mul_hi hDSpec hLamAux ⟨by linarith, le_max_right _ _⟩
    rw [hSAux] at h
    have hm : max transfer16.D₁ 0 ≤ g.β * max hi 0 := max_le h (mul_nonneg hBetaNonneg (le_max_right _ _))
    have hmax : max hi 0 ≤ lam := max_le hhi hLamLowerBound
    rw [div_le_iff₀ (by linarith)]
    calc max transfer16.D₁ 0 ≤ g.β * max hi 0 := hm
      _ ≤ g.β * lam := mul_le_mul_of_nonneg_left hmax hBetaNonneg
      _ = lam * g.β := mul_comm _ _
  have hSqrtNonneg : 0 ≤ hKBound6 τ' (Real.log ((underlyingPrime p ^ Fintype.card w.D : ℕ) : ℝ)) := Real.sqrt_nonneg _
  have hk := QuantitativeBounds3.error_le_twice_inv_pow hKSpec (Real.log_nonneg (by exact_mod_cast hN1)) hLogPPowLe hTauNonneg le_rfl
  have hDistErrLe : 4 * cardBound ^ 3 * errorSum ≤ g.β * cardBound ^ (-50 : ℤ) / 2 := by
    have hBetaMulNonneg : 0 ≤ g.β * cardBound := mul_nonneg hBetaNonneg hCardBoundPos.le
    have hsum : errorSum ≤ ∑ _α : κ, g.β * cardBound * (2 * (2 * (cardBound ^ 375)⁻¹)) :=
      Finset.sum_le_sum fun α _ => mul_le_mul (hs α) (by linarith) (by linarith) hBetaMulNonneg
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hκ : (Fintype.card κ : ℝ) ≤ cardBound := K.card
    have hpos : 0 ≤ g.β * cardBound * (2 * (2 * (cardBound ^ 375)⁻¹)) := mul_nonneg hBetaMulNonneg (by positivity)
    have h1 : errorSum ≤ cardBound * (g.β * cardBound * (2 * (2 * (cardBound ^ 375)⁻¹))) :=
      hsum.trans (mul_le_mul_of_nonneg_right hκ hpos)
    have key : 32 * cardBound ^ 55 ≤ cardBound ^ 375 := by
      have h32 : (32 : ℝ) ≤ cardBound ^ 320 := le_trans (by norm_num : (32 : ℝ) ≤ 100)
        ((le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 100) (by norm_num : 320 ≠ 0)).trans (pow_le_pow_left₀ (by norm_num) hKSpec 320))
      calc 32 * cardBound ^ 55 ≤ cardBound ^ 320 * cardBound ^ 55 := mul_le_mul_of_nonneg_right h32 (by positivity)
        _ = cardBound ^ 375 := by ring
    have e1 : 4 * cardBound ^ 3 * (cardBound * (g.β * cardBound * (2 * (2 * (cardBound ^ 375)⁻¹)))) =
        16 * g.β * cardBound ^ 5 / cardBound ^ 375 := by field_simp; ring
    have e2 : g.β * cardBound ^ (-50 : ℤ) / 2 = g.β / (2 * cardBound ^ 50) := by
      rw [zpow_neg]; norm_cast; field_simp
    have h2 : 16 * g.β * cardBound ^ 5 / cardBound ^ 375 ≤ g.β / (2 * cardBound ^ 50) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left key hBetaNonneg
      calc 16 * g.β * cardBound ^ 5 * (2 * cardBound ^ 50) = g.β * (32 * cardBound ^ 55) := by ring
        _ ≤ g.β * cardBound ^ 375 := this
    calc 4 * cardBound ^ 3 * errorSum ≤ 4 * cardBound ^ 3 * (cardBound * (g.β * cardBound * (2 * (2 * (cardBound ^ 375)⁻¹)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := e1
      _ ≤ _ := h2
      _ = _ := e2.symm
  have hL := QuantitativeBounds3.log_eight_mul_scale_sq_bounds hKSpec hTEq hOneLeBeta
  have hfin : 6 * Real.log (8 * g.β * sc.T ^ 2) * max transfer16.D₁ 0 / g.β ≤ 16 * Real.log (g.β * cardBound ^ 61) * lam := by
    rw [mul_div_assoc]
    calc 6 * Real.log (8 * g.β * sc.T ^ 2) * (max transfer16.D₁ 0 / g.β) ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) * lam :=
          mul_le_mul_of_nonneg_left hD1DivLe (mul_nonneg (by norm_num) hL.1)
      _ ≤ 16 * Real.log (g.β * cardBound ^ 61) * lam := mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) hL.2 hL.1 (by norm_num)) hLamLowerBound
  have hDist0Le : 2 * cardBound ^ 3 * dist z₀ z ≤ 2 * cardBound ^ 3 * errorSum := mul_le_mul_of_nonneg_left hd₀ (by positivity)
  have hDist12Le : 2 * cardBound ^ 3 * dist z₁ z₂ ≤ 2 * cardBound ^ 3 * errorSum := mul_le_mul_of_nonneg_left hd₁ (by positivity)
  linarith only [hBPosLe, hDegreeBound, hBXsLe, hBZ2Le, hfin, hDistErrLe, hDist0Le, hDist12Le]

end ZeroEstimates.Field.Quantitative2.LowerBound
