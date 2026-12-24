/- Reading edition
Shows the averaged conductor and discriminant term is nonnegative, relates archimedean
norms and regularity across embedded models, and combines many prior estimates into an
ideal-height bound.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements
public import P.AbelianHeights.F.FrameHeightBoundAssembly

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open Module NumberField IsDedekindDomain Neron2
open scoped NNReal ENNReal

namespace FaltingsHeightAssembly

theorem conductor_term_nonneg (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) :
    0 ≤ (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K := by
  refine div_nonneg (add_nonneg (Finset.sum_nonneg fun w _ => Real.log_nonneg ?_) (Real.log_nonneg ?_))
    (Nat.cast_nonneg _)
  · have : Ideal.absNorm w.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  · have := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast this

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra AlgebraicNumbers3 F]
  {a : L →+* AlgebraicNumbers3} {ψ : K →+* F} {g : ℕ}

theorem archSqNorm_comp (hL : ModelNormCompat) (hB : CompositumDescent) (hψ : IsScalarExtensionCompositum a ψ) (m : ImportedTopFormModel L K g)
    (σ : AlgebraicNumbers3 →+* ℂ) : m.archSqNorm2 (σ.comp a) = archimedeanFormNorm σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have hNonzero : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis hNonzero σ).symm

theorem isRegularDifferentialCoeff_of_regular (hL : ModelNormCompat) (hB : CompositumDescent) (hψ : IsScalarExtensionCompositum a ψ) (m : ImportedTopFormModel L K g)
    (hm : m.Regular2) : HasPositiveFiniteArchNorms (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have hNonzero : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr hNonzero, fun σ => ?_⟩
  rw [← archSqNorm_comp hL hB hψ m σ]
  exact hm _

end FaltingsHeightAssembly

open FaltingsHeightAssembly in
public theorem height_bound_assembly4 : ackBoundStep := by
  intro hNLe hAL hAB hSL hCMul hPhiLemma hMainBound hTLe hN hS2 R C C₀ C₃ M₂ C₂ hFibre hR hT hS0 hC
  intro n K _ A S hS4 m hm
  have hX := conductor_term_nonneg K S
  rcases Nat.eq_zero_or_pos A.dim with h0 | hg
  · refine HeightComparison3.formIdealHeightBound_mono (hS0 n K A ((hS2 K A).1 h0).1 S hS4 m hm) ?_
    have := (hC A.dim n (finrank ℚ K)).2
    have : (C₀ A.dim n (finrank ℚ K) : ℝ) ≤ C₃ A.dim n (finrank ℚ K) := by exact_mod_cast this
    linarith
  obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, hZeta⟩ := hFibre n K A
  obtain ⟨hRBound, hRAux, hSqrtBound⟩ := hR A.dim n
  obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, x', φ₁, x₁, c, hψ, hHomog, hProd, hPairData, hFirstSpec, hc, hloc, hSup⟩ :=
    hN A.dim μ (R A.dim n) hRBound K A (algebraMap K AlgebraicNumbers3) τ u W T hg hμ hRAux hτ hW hu hzar
  have hreg := isRegularDifferentialCoeff_of_regular hAL hAB hψ m hm
  obtain ⟨c₁, hc₁⟩ := (hHomog.2.2 _ _).1 hreg
  have hArchMap : ∀ σ : AlgebraicNumbers3 →+* ℂ, archimedeanFormNorm σ (ψ m.coeff) (fun j => ψ (m.coord j)) =
      (‖σ c₁‖₊ : ℝ≥0∞) ^ 2 * archimedeanFormNorm σ φ₀ x₀ := fun σ => (hHomog.2.2 _ _).2 c₁ hreg.1 hreg.2.1 hc₁ σ
  have hC1Ne : c₁ ≠ 0 := by
    rintro rfl
    have := (hreg.2.2 (algebraMap AlgebraicNumbers3 ℂ)).1
    rw [hArchMap] at this
    simp at this
  have hPlaceScale : ∀ s : FinitePlace5, localFormNorm s (ψ m.coeff) (fun j => ψ (m.coord j)) = s.v c₁ * localFormNorm s φ₀ x₀ := by
    intro s
    rw [← (hNLe F F s A.dim φ₀ x₀).1 c₁ hC1Ne]
    unfold localFormNorm
    rw [hc₁]
  have hKey : formIdealNonzero m :=
    hMainBound K A.functionField2 F (algebraMap K AlgebraicNumbers3) ψ hψ A.dim m (hCMul.1 F F (AlgHom.id AlgebraicNumbers3 F) A.dim φ₀ x₀ _ _ c₁ hHomog.2.1 hc₁)
  classical
  obtain ⟨L, _, _, a', y, F', _, _, ρ, ψ', hZetaL, hζ, hrel, hcone, hψ', hS, -⟩ :=
    hTLe (8 * A.dim) (R A.dim n) hRBound W hRAux hW Ψ x' hProd (by omega) (insert φ₁ (Finset.univ.image x₁))
  obtain ⟨φ₁', hPhiLift⟩ := hS (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  choose x₁' hCoordEq29 using fun i => hS (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₁ (Finset.mem_univ i))))
  have hx₁ : ψ' ∘ x₁' = x₁ := funext hCoordEq29
  have hxOne : IsFiniteTranscendenceBasis2 L x₁' := (hAB L _ Ψ a' ψ' hψ' (8 * A.dim) φ₁' x₁').1.mpr (by rw [hx₁]; exact hPairData.1)
  have hPhiNe2 : φ₁' ≠ 0 := by
    rintro rfl
    exact hPairData.2.1 (by rw [← hPhiLift, map_zero])
  obtain ⟨⟨m', hModelCoeff, hModelCoord⟩, -⟩ := (hAL L _ (8 * A.dim)).2 φ₁' x₁' hxOne hPhiNe2
  have hCoeff : ψ' m'.coeff = φ₁ := by rw [hModelCoeff, hPhiLift]
  have hCoord : (fun j => ψ' (m'.coord j)) = x₁ := funext fun j => by rw [hModelCoord, hCoordEq29]
  have hModelRegular : m'.Regular2 := by
    intro s
    obtain ⟨σ, rfl⟩ := (hSL L a').2.2.1 s
    rw [archSqNorm_comp hAL hAB hψ' m' σ, hCoeff, hCoord]
    exact hPairData.2.2 σ
  have hModelFormIdealNonzero : formIdealNonzero m' := hMainBound L _ Ψ a' ψ' hψ' (8 * A.dim) m' (by rw [hCoeff, hCoord]; exact hFirstSpec)
  have hT2 := (hT (8 * A.dim)).2 (R A.dim n) hRBound hSqrtBound W hW.1 L ((algebraMap AlgebraicNumbers3 ℂ).comp a') y hZetaL hζ hrel F' ρ
    hcone m' hModelRegular hModelFormIdealNonzero
  have hLe := HeightComparison3.formIdealHeightBound_mono hT2 (add_le_add (hZeta S hS4 L _ y hZetaL) le_rfl)
  have hcmp := hPhiLemma K A.functionField2 F (algebraMap K AlgebraicNumbers3) ψ hψ L _ Ψ a' ψ' hψ' A.dim (8 * A.dim) 8 m m'
    (c * c₁ ^ 8) _ (by norm_num) (mul_ne_zero hc (pow_ne_zero _ hC1Ne)) hm hModelRegular hKey (fun s => by
      rw [hCoeff, hCoord, hPlaceScale s, map_mul, map_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow,
        mul_comm (s.v c : ℝ≥0∞), mul_assoc]
      gcongr
      exact hloc s) (fun σ => by
      rw [archSqNorm_comp hAL hAB hψ m σ, archSqNorm_comp hAL hAB hψ' m' σ, hCoeff, hCoord, hArchMap σ, map_mul,
        map_pow, nnnorm_mul, nnnorm_pow, ENNReal.coe_mul, ENNReal.coe_pow]
      calc _ = ((‖σ c₁‖₊ : ℝ≥0∞) ^ 2) ^ 8 * ((‖σ c‖₊ : ℝ≥0∞) ^ 2 * archimedeanFormNorm σ φ₁ x₁) := by ring
        _ ≤ ((‖σ c₁‖₊ : ℝ≥0∞) ^ 2) ^ 8 * archimedeanFormNorm σ φ₀ x₀ ^ 8 := by gcongr; exact hSup σ
        _ = _ := by ring) hLe
  refine HeightComparison3.formIdealHeightBound_mono hcmp ?_
  have h1 := (hC A.dim n (finrank ℚ K)).1
  have h2 : (C A.dim n (finrank ℚ K) : ℝ) + C₂ (8 * A.dim) (R A.dim n) + 1 ≤ C₃ A.dim n (finrank ℚ K) := by
    exact_mod_cast h1
  have h3 : 0 ≤ 1 / (n + 1 : ℝ) * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) /
    finrank ℚ K) := mul_nonneg (by positivity) hX
  have h4 : (0 : ℝ) ≤ C A.dim n (finrank ℚ K) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ C₂ (8 * A.dim) (R A.dim n) := Nat.cast_nonneg _
  nlinarith
