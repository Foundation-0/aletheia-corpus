module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.ThetaStatements
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.LogDerivative
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.LogDerivativeTame
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.LogDerivativeWild
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.WildOrthogonalPowerBasis
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.TameUnitDerivationBound
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.Statements
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsScheme.Statements
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFunctionField

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module

theorem localBounds_of_stages (hIn : ThetaInputsOut) (hNZ : ThetaFunctionNonzero)
    (hDM : DensityOfMultiple) (hRDC : RegularDensityConstant)
    (hRFM : RegularFormMultipleOf) (hGE : GaussExtension) (hLNN : LinearNoetherNormalization)
    (hLFB : LogFormBound) (hRes : LogNormSetRestrict) (hFIF : FormInOfForm)
    (hFPB : FinitePlaceBoundOf) (hGe : FinLogNormGeOfValuations) (hArchSq : ArchSqNormGeDensity)
    (hRC : RealizeConstant) (hArch : ArchBoundOfDensity) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ (N : ℕ) (b : ℝ) (N₁ : ℕ), 0 < N ∧ 0 < b ∧
      ThetaPresentationsAt g M hM N₁ ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
        ProportionalTo i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        ThetaRelationsDefinedOver L i τ M →
        ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
          IsThetaCone L i τ M F ρ → ThetaNormalizedFormAt hM ρ y N₁ →
          ∀ m : TopFormModel L (thetaFunctionField hM ρ) g, m.Regular →
            y ≠ 0 ∧ ∃ a : L, a ≠ 0 ∧
              (∀ w : HeightOneSpectrum (𝓞 L),
                ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
                  Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.finLogNorm w) ∧
              ∀ s : L →+* ℂ, ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
                ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm s) := by
  obtain ⟨M₁, hM₁, h₁⟩ := hIn g
  refine ⟨M₁, hM₁, fun M hM hdvd => ?_⟩
  obtain ⟨N₁, δ, b₀, hN₁, hb₀, hPolynomialPresentation, hLow, hConst, hDeg, hSep⟩ := h₁ M hM hdvd
  refine ⟨N₁ * δ.factorial ^ (4 * g), (2 * Real.pi) ^ g * Real.sqrt b₀, N₁,
    Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos δ) _),
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀), hPolynomialPresentation,
    fun τ hτ L _ _ i y hy hζ hdef F _ _ ρ hρ hnorm m hm => ?_⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    obtain ⟨κ₀, hκ₀⟩ := hy
    have h0 : ∀ c, thetaConstant M τ c = 0 := fun c => by
      have := congrFun hκ₀ c
      simpa using this
    have h := hLow τ hτ
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  obtain ⟨m₀, hBI, hs⟩ := hnorm
  have hX0 : ρ (X (zeroCharacteristic hM)) ≠ 0 := by
    intro h0
    have hmem : X (zeroCharacteristic hM) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h0
    rw [show RingHom.ker ρ = thetaRelations L i τ M from hρ] at hmem
    obtain ⟨z, hz⟩ := hNZ g M τ hτ (zeroCharacteristic hM)
    apply hz
    have := congrFun (RingHom.mem_ker.mp hmem) z
    simpa [MvPolynomial.eval₂Hom_X'] using this
  have hκne : ∀ {τ' : Matrix (Fin g) (Fin g) ℂ} {σ : Characteristic g M ≃ Characteristic g M}
      {ε : Characteristic g M → ℂ} {κ : ℂ} {s : L →+* ℂ}, Siegel τ' → (∀ c, ‖ε c‖ = 1) →
      (fun c => ε c * thetaConstant M τ' (σ c)) = κ • (s ∘ y) → κ ≠ 0 := by
    intro τ' σ ε κ s hτ' hε hκ hκ0
    have h0 : ∀ c, thetaConstant M τ' c = 0 := fun c => by
      have h := congrFun hκ (σ.symm c)
      simp only [hκ0, zero_smul, Pi.zero_apply, Equiv.apply_symm_apply] at h
      rcases mul_eq_zero.mp h with h' | h'
      · have := hε (σ.symm c)
        rw [h', norm_zero] at this
        exact absurd this zero_ne_one
      · exact h'
    have h := hLow τ' hτ'
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  have h2πI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  obtain ⟨τ', σ, ε, κ, hτ', hε, hker, hκ, hdens⟩ := hs i
  obtain ⟨a, ha, hform⟩ := hRFM hDM hRDC g M hM L F ρ i τ' σ ε m m₀
    (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) hτ' hε hker
    (hSep τ hτ L i y hy F ρ hρ i τ' σ ε hτ' hε hker)
    (hConst τ hτ L i y hy hζ hdef F ρ hρ i τ' σ ε hτ' hε hker)
    (mul_ne_zero (pow_ne_zero _ (hκne hτ' hε hκ)) (pow_ne_zero _ h2πI)) hdens hm
  refine ⟨hy0, a, ha, fun w => ?_, fun s => ?_⟩
  · have hfp := hFPB hGE hLNN hLFB hRes hFIF g M hM L y F ρ m m₀ a N₁ δ hX0 hy0 ha hN₁ hBI
      (hDeg τ hτ L i y hy F ρ hρ) hform w
    apply hGe g L _ m w
    intro L' _ _ _ K' _ _ _ _ _ _ w' hinj hadj habove
    obtain ⟨O, h1, h2, -, h4⟩ := hfp L' K' w' hinj hadj habove
    exact ⟨O, h1, h2, h4⟩
  · obtain ⟨τ', σ, ε, κ, hτ', hε, hker, hκ, hdens⟩ := hs s
    have h1 := hDM g M hM L F ρ s τ' σ ε m m₀ (algebraMap L _ a) hτ' hε hker hform
    have h2 := hRC g M L F ρ s τ' σ ε hτ' hε hker a
    have hc : ∀ᵐ z, formDensity hM m s τ' σ ε z = s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
      filter_upwards [h1, h2, hdens] with z e1 e2 e3
      rw [e1, e3]
      change thetaRealize s τ' σ ε ρ (algebraMap L F a) z * _ = _
      rw [e2]
      ring
    have hle := hArchSq g M hM L F ρ s τ' σ ε m _ hτ' hε hker
      (hSep τ hτ L i y hy F ρ hρ s τ' σ ε hτ' hε hker) hc
    have hr := hArch g M L s τ' σ ε y a κ b₀ _ ha hb₀ hε hκ (hLow τ' hτ') (hm s).2.ne hle
    rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr hr

theorem logFormBound_of_stages (hHCE : HenselianClosureExists)
    (hHEE : HenselianExtensionExistsOf) (hLDH : LogDerivativeFiniteExtensionOfHenselianOf)
    (hHIS : HenselianIntegralSeparation) (hHVU : HenselianValuationSubringUniqueOf)
    (hFTD : FiniteExtensionTraceDVR) (hFTH : FiniteExtensionTraceHenselianOf)
    (hLDT : LogDerivativeHenselianTowerOf) (hNMI : HenselianNormMemIffOf)
    (hTIP : TameIntegralPresentationOf) (hWGE : WildGeneratorExists)
    (hLFB : LogFormBoundOf) : LogFormBound :=
  have hU : HenselianValuationSubringUnique := hHVU hHIS
  hLFB (logDerivativeFiniteExtensionOf_holds (hLDH (hHEE hHCE))
    (hLDT (henselianFiniteExtensionTrace_of_halves hFTD (hFTH hU)))
    (logDerivativeTameStepOf_holds (hNMI hU)
      (tameUnitDerivationBoundOf_holds (hTIP hU hFTD (hFTH hU)))) (logDerivativeWildStepOf_holds (wildOrthogonalPowerBasisOfGenerator_holds hWGE hU)))

theorem finiteLocalBoundOut_of_stages (hIn : ThetaInputsOut) (hNZ : ThetaFunctionNonzero)
    (hDM : DensityOfMultiple) (hSQ : SquareIntegrableQuotientEntire)
    (hDPQ : DensityPeriodicQuotient) (hRDC : RegularDensityConstantOf)
    (hRFM : RegularFormMultipleOf) (hGE : GaussExtension) (hLNN : LinearNoetherNormalization)
    (hLF : LogFormBound) (hRes : LogNormSetRestrict)
    (hFIF : FormInOfForm) (hFPB : FinitePlaceBoundOf) (hGe : FinLogNormGeOfValuations)
    (hArchSq : ArchSqNormGeDensity) (hRC : RealizeConstant) (hArch : ArchBoundOfDensity) :
    FiniteLocalBoundOut := by
  intro g
  obtain ⟨M₀, hM₀, h⟩ := localBounds_of_stages hIn hNZ hDM (hRDC hSQ hDPQ) hRFM hGE hLNN
    hLF hRes hFIF hFPB hGe hArchSq hRC hArch g
  refine ⟨M₀, hM₀, fun M hM hdvd => ?_⟩
  obtain ⟨N, b, N₁, hN, hb, -, hloc⟩ := h M hM hdvd
  refine ⟨N, b, N₁, hN, hb, fun τ hτ L _ _ i y hy hζ hdef F _ _ ρ hρ hnorm m hm => ?_⟩
  obtain ⟨-, a, ha, hfin, harch⟩ := hloc τ hτ L i y hy hζ hdef F ρ hρ hnorm m hm
  exact ⟨a, ha, hfin, harch⟩

theorem ereal_le_of_mul_le {c r : ℝ} {x : EReal} (hc : 0 < c)
    (h : (c : EReal) * x ≤ ((c * r : ℝ) : EReal)) : x ≤ (r : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | top =>
    rw [EReal.coe_mul_top_of_pos hc] at h
    exact absurd h (not_le.mpr (EReal.coe_lt_top _))
  | coe x =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.mpr (le_of_mul_le_mul_left h hc)

theorem faltingsByTheta_of_stages (hIn : ThetaInputsOut) (hNZ : ThetaFunctionNonzero)
    (hDM : DensityOfMultiple) (hSQ : SquareIntegrableQuotientEntire)
    (hDPQ : DensityPeriodicQuotient) (hRDC : RegularDensityConstantOf)
    (hRFM : RegularFormMultipleOf) (hGE : GaussExtension) (hLNN : LinearNoetherNormalization)
    (hLF : LogFormBound) (hRes : LogNormSetRestrict)
    (hFIF : FormInOfForm) (hFPB : FinitePlaceBoundOf) (hGe : FinLogNormGeOfValuations)
    (hArchSq : ArchSqNormGeDensity) (hRC : RealizeConstant) (hArch : ArchBoundOfDensity)
    (hSum : HeightBoundOfLocal) (hCone : ThetaConeBaseChange) (hLH : LogHeightBaseChange)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), ThetaFieldAlgebraicInL g M hM)
    (hBC : FaltingsHeightBaseChange) : FaltingsByTheta := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := localBounds_of_stages hIn hNZ hDM (hRDC hSQ hDPQ) hRFM hGE hLNN
    hLF hRes hFIF hFPB hGe hArchSq hRC hArch g
  refine ⟨M₁, hM₁, fun M hM hdvd d => ?_⟩
  obtain ⟨N, b, N₁, hN, hb, hPolynomialPresentation, hloc⟩ := h₁ M hM hdvd
  refine ⟨d * (Real.log N - Real.log b), fun τ hτ L _ _ i y hd hy hζ hdef F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, hall⟩ := hPolynomialPresentation τ hτ L i y hy hζ hdef
  have hclosed : ∀ k : thetaFunctionField hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (thetaFunctionField hM ρ)) :=
    hAlg g M hM τ hτ L i y hy hdef hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, hρ₁, hdef₁, hcomp⟩ := hCone g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ hdef hclosed
  obtain ⟨m', hm', hle⟩ := hBC g L L₁ (thetaFunctionField hM ρ) (thetaFunctionField hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : ProportionalTo i₁ (thetaConstant M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, harch⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ hdef₁ F₁ ρ₁ hρ₁ (hall F₁ ρ₁ hρ₁) m' hm'
  have key := hSum g L₁ _ m' (Characteristic g M) _ a N b hy0 ha hN hb hfin harch
  rw [hLH L L₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank L L₁ := Nat.cast_pos.mpr Module.finrank_pos
  have htower : (Module.finrank ℚ L₁ : ℝ) = d * Module.finrank L L₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ L L₁]
    push_cast
    ring
  apply ereal_le_of_mul_le hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [htower]
  ring

end AbcNumberFields.ThetaHeights
