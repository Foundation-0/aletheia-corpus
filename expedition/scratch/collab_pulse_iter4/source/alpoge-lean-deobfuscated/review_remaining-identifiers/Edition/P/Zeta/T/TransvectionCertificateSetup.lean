/- Reading edition
Produces conjugates close to residues for merged families, assembles a transvection
certificate from balanced witness hypotheses, bounds an error budget and evaluates
profiles after a swap.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.ZeroEstimates.P.ProfilePerturbationData
public import P.ZeroEstimates.P.PairMergingAndWitnessConstruction
public import P.ZeroEstimates.G.GaloisConjugateBasisBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.LocalCoverBounds2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.HeightEstimates14
open ZeroEstimates.Field.Quantitative2.LowerBound.HeightEstimates14.PairMerging AuxiliaryTheory.PrimeCoordinates.Locality

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_conjugate_near_residues {w : Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} (hGood11 : w.HasBalancedWitness c sc g) (hc₂ : 2 ≤ c)
    {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)] {X : ∀ z, SampleDomain → ResidueVector w.D (q z)}
    (hX : Uniform2 fun o z => X z o) {x y : ι} (hxy : x ≠ y)
    (hQLarge2 : ∀ z, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q z) :
    ∀ P ∈ sc.ω.S, ∃ E : (OtherIndices2 x y ⊕ Unit) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      w.conjugatesNearResidues P sc.n (sc.τ / 4) E (fun γ => w.galoisIntegerLift 1 (mergedFamily X x y γ)) := by
  have hT := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ hOneLeT5).trans hGood11.1.2.2.2.1
  have hY : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
    exact (Nat.cast_nonneg _).trans (sc.bounded2 P hP).2
  have hUniformLower : ∀ i, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ remainingModuli q x y i := by
    rintro (γ | ⟨⟩)
    · exact hQLarge2 γ.1
    · exact hQLarge2 y
  have hU := nondegenerate_mergedFamily hX hxy
  intro P hP
  have hPs : P ∈ w.SubFamily := hGood11.2.2.1.2.1 (Finset.mem_coe.mpr hP)
  set B : ℝ := g.β * sc.T with hSumEq17
  have hB : 100 ≤ B := by nlinarith
  set M : ℕ := ⌊B ^ 2⌋₊ with hMDef
  have hM1 : B ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
  have hM2 : (M : ℝ) ≤ B ^ 2 := Nat.floor_le (sq_nonneg _)
  have hMCastPos : (0 : ℝ) < M := by nlinarith
  have hMPos2 : 0 < M := by exact_mod_cast hMCastPos
  have hPLeY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hPPowPos : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.2.pos) _
  obtain ⟨E, hE⟩ := w.exists_conjugates_near_residues hPs sc.n (q := remainingModuli q x y) ((P : ℕ) ^ sc.n * M)
    (Nat.le_mul_of_pos_right _ hMPos2)
    (fun i => by
      have h₁ := hUniformLower i
      have h₂ : ((P : ℕ) : ℝ) ^ sc.n * M ≤ sc.Y ^ sc.n * B ^ c :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hPLeY _)
          (hM2.trans (pow_le_pow_right₀ (by linarith) hc₂)) hMCastPos.le (pow_nonneg hY _)
      exact_mod_cast h₂.trans h₁)
    (mergedFamily X x y) hU
  refine ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans ?_⟩
  have hτ : g.β⁻¹ ≤ sc.τ := hGood11.1.1.2
  push_cast
  rw [mul_comm (Fintype.card w.D : ℝ), mul_div_mul_left _ _ hPPowPos.ne',
    div_le_div_iff₀ hMCastPos (by norm_num)]
  have hBetaPos5 : 0 < g.β := by linarith
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h₁ : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have hc := (BoxEstimates.conjugate_basis_bound w.growthBound4 1).card_le
    have hSizeLeT : w.supportedSet ≤ sc.T := by
      have hApplyLast := hGood11.2.2.2
      have hc1 := (BoxEstimates.conjugate_basis_bound w.growthBound4 1).one_le
      nlinarith [le_self_pow₀ hc1 (show (10 : ℕ) ≠ 0 by norm_num)]
    linarith
  have hFourCardDLeInvBetaMul : (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := by
    have : g.β⁻¹ * (B ^ 2 / 2) = g.β * sc.T ^ 2 / 2 := by
      rw [hSumEq17]; field_simp
    rw [this]
    nlinarith
  calc (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := hFourCardDLeInvBetaMul
    _ ≤ sc.τ * M := mul_le_mul hτ (by nlinarith) (by positivity) (by linarith [inv_pos.mpr hBetaPos5])

def transvectionCertificate (w : Quantitative2.Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (c : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, SampleDomain → ResidueVector w.D (q z)) (x y : ι) (hxy : x ≠ y) (a : ι → GaloisWeightFamily L)
    (τ : L ≃ₐ[ℚ] L) (betaScale2 : ℝ) (hGood11 : w.HasBalancedWitness c sc g) (hc₂ : 2 ≤ c)
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card ι ≤ sc.T) (hProfile2 : ∀ z, GaloisWeightFamily.On2 g sc.n (a z))
    (hScaleLower14 : g.β ≤ betaScale2) (hActUpper : betaScale2 ≤ g.β * sc.T ^ 2)
    (hint : ∀ k μ, a y τ k μ ≤ a x τ k μ ∧ a x τ (k + 1) μ ≤ a y τ k μ)
    (hEval13 : ∀ k μ, (a x τ k μ : ℝ) - a y τ k μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ betaScale2 * ((a x τ k μ : ℝ) - a y τ k μ) ∧ betaScale2 * ((a x τ k μ : ℝ) - a y τ k μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ') (hX : Uniform2 fun o z => X z o)
    (hCardLe10 : (Fintype.card (RemainingCoordinates w q x y) : ℝ) ≤ Real.exp sc.T)
    (hCardBound6 : (Fintype.card (ResidueVector w.D (q y)) : ℝ) ≤ Real.exp sc.T)
    (hQLarge2 : ∀ z, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q z ∧ (Fintype.card w.D : ℝ) * Real.log (q z) ≤ sc.T)
    (hN : (q y : ℝ) * sc.T ^ c ≤ q x) :
    ProfilePerturbationData w sc g c (OtherIndices2 x y) Unit (RemainingCoordinates w q x y) (ResidueVector w.D (q y)) (q x) (remainingModuli q x y) where
  j := ()
  τ := τ
  card := by rw [Fintype.card_congr (optionOtherIndicesEquiv x y hxy)]; exact hcard
  a := fun i => a (optionOtherIndicesEquiv x y hxy i.1) i.2
  toBoundedStep := fun i => (hProfile2 _ i.2).1
  nonneg6 := fun i => (hProfile2 _ i.2).2.1
  le_one := fun i => (hProfile2 _ i.2).2.2
  betaScale2 := betaScale2
  betaLower := hScaleLower14
  betaUpper := hActUpper
  int := hint
  scaledGapBounds := hEval13
  eq := heq
  X := X x
  T₀ := fun o γ => X γ.1 o
  T₁ := X y
  firstBound := hCardLe10
  firstLower := hCardBound6
  exists_uniform_multiplier_of_lifts := nondegenerate_split_family hX hxy
  U := mergedFamily X x y
  uniformBound2 := fun i => nondegenerate_component6 (nondegenerate_mergedFamily hX hxy) i
  baseCondition2 := fun γ _ _ h => congrFun h γ
  factorsThrough := fun _ _ _ h => h
  qBounds := by
    rintro (γ | ⟨⟩)
    · exact hQLarge2 γ.1
    · exact hQLarge2 y
  errorBound5 := exists_conjugate_near_residues hGood11 hc₂ hX hxy fun z => (hQLarge2 z).1
  cardBounds := ⟨hN, (hQLarge2 x).2⟩

theorem div_sq_le_quarter_of_pow_le_sq {d supportedSet T β τ Q Υ scaleParam2 : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hτ : β⁻¹ ≤ τ) (hd : d ≤ T)
    (hPowDvdPow : 0 ≤ d) (hExpNonneg3 : supportedSet ≤ T) (hOneLeCoeff2 : 1 ≤ supportedSet) (hQ : 1 ≤ Q) (hCoeffLe12 : scaleParam2 ≤ supportedSet ^ 3 * T ^ 62 * Q + 1)
    (hPowLe43 : (β * T) ^ 80 ≤ Υ ^ 2) : d * scaleParam2 / (Q * Υ ^ 2) ≤ τ / 4 := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hBetaPos5 : 0 < β := by linarith
  have hUpsilonSqPos2 : 0 < Υ ^ 2 := lt_of_lt_of_le (by positivity) hPowLe43
  rw [div_le_iff₀ (by positivity)]
  have hc3 : supportedSet ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) hExpNonneg3 3
  have hOneLeTPowMulQ : 1 ≤ T ^ 65 * Q := by nlinarith [one_le_pow₀ (n := 65) hOneLeT5]
  have hB1 : supportedSet ^ 3 * T ^ 62 * Q + 1 ≤ 2 * T ^ 65 * Q := by
    have : supportedSet ^ 3 * T ^ 62 * Q ≤ T ^ 3 * T ^ 62 * Q := by gcongr
    nlinarith
  have h1 : d * scaleParam2 ≤ 2 * T ^ 66 * Q := by
    calc d * scaleParam2 ≤ d * (2 * T ^ 65 * Q) := mul_le_mul_of_nonneg_left (hCoeffLe12.trans hB1) hPowDvdPow
      _ ≤ T * (2 * T ^ 65 * Q) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = 2 * T ^ 66 * Q := by ring
  have hEightLeTPow : 8 ≤ T ^ 14 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ hOneLeT5 (by norm_num)))
  have hBetaLePow : β ≤ β ^ 80 := le_self_pow₀ hβ (by norm_num)
  have h2 : 2 * T ^ 66 * Q * (4 * β) ≤ Q * (β * T) ^ 80 := by
    have e : (β * T) ^ 80 = β ^ 80 * (T ^ 14 * T ^ 66) := by ring
    rw [e]
    have hTPowNonneg : 0 ≤ T ^ 66 := by positivity
    have : 8 * β * T ^ 66 ≤ β ^ 80 * (T ^ 14 * T ^ 66) := by
      have := mul_le_mul hBetaLePow (mul_le_mul_of_nonneg_right hEightLeTPow hTPowNonneg) (by positivity) (by positivity)
      linarith
    nlinarith
  calc d * scaleParam2 ≤ 2 * T ^ 66 * Q := h1
    _ = β⁻¹ / 4 * (2 * T ^ 66 * Q * (4 * β)) := by field_simp
    _ ≤ β⁻¹ / 4 * (Q * (β * T) ^ 80) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ τ / 4 * (Q * Υ ^ 2) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hPowLe43 (by linarith)) (by positivity) (by
          have := inv_pos.mpr hBetaPos5; linarith)

theorem profile_swap_eval {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (a : ι → GaloisWeightFamily L) (hxy : x ≠ y)
    (τ : L ≃ₐ[ℚ] L) (heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ') (p : Option (OtherIndices2 x y ⊕ Unit) × (L ≃ₐ[ℚ] L)) :
    a (optionOtherIndicesEquiv x y hxy (@Equiv.swap _ (Classical.decEq _) (none, τ) (some (.inr ()), τ) p).1)
        (@Equiv.swap _ (Classical.decEq _) (none, τ) (some (.inr ()), τ) p).2 =
      (if optionOtherIndicesEquiv x y hxy p.1 = x then a y else if optionOtherIndicesEquiv x y hxy p.1 = y then a x else a (optionOtherIndicesEquiv x y hxy p.1))
        p.2 := by
  obtain ⟨β, τ'⟩ := p
  have n0 : optionOtherIndicesEquiv x y hxy none = x := rfl
  have ny : optionOtherIndicesEquiv x y hxy (some (.inr ())) = y := rfl
  rcases β with _ | z | ⟨⟩
  · by_cases hτ : τ' = τ
    · subst hτ
      simp [Equiv.swap_apply_def, n0, ny]
    · simp [Equiv.swap_apply_def, n0, hτ, heq τ' hτ]
  · have nz : optionOtherIndicesEquiv x y hxy (some (.inl z)) = z.1 := rfl
    simp [Equiv.swap_apply_def, nz, z.2.1, z.2.2]
  · by_cases hτ : τ' = τ
    · subst hτ
      simp [Equiv.swap_apply_def, n0, ny, hxy.symm]
    · simp [Equiv.swap_apply_def, ny, hτ, hxy.symm, (heq τ' hτ).symm]

end ZetaTheory.LocalCoverBounds2

end
