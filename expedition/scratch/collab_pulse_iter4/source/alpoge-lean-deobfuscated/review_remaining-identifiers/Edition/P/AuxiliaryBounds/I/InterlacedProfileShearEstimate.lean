/- Reading edition
Establishes an estimate for interlacing profiles with controlled gaps when a common
variable approximately determines a shear combination and selected modular coordinates.
-/

module
public import P.AuxiliaryBounds.P.ProjectiveLinePencilsAndCosts
public import P.AuxiliaryBounds.S.ShearedConeNormLowerBound
public import P.AuxiliaryBounds.P.PositiveWeightExcessPairing
public import P.AuxiliaryBounds.F.FrameInsertionNormLowerBound
import P.AuxiliaryBounds.C.CoordinateMaskingFiltrationBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone LocalModels ZeroEstimates.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D)
  {n : ℕ} {T scale12 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

open Classical in
theorem interlaced_profile_shear_estimate (hW : StandardWindowConventions) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, IsDecreasingProfile n (b α)) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hInftyNotMem : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (hEval13 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ scale12 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    {τ : ℝ} (hτ : 0 ≤ τ) (hCardTauSmall : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E : I → SampleDomain → ZMod (p ^ n)) (hE : Uniform2 fun ω α => E α ω) (s : Option ℤ) (hs : optionToProjLine p s ∉ N)
    {Θ : Type} [Fintype Θ] (Z : SampleDomain → Θ) (hDataZ : Uniform2 Z) (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T))
    (A : Finset I) (hINotMem : i ∉ A) (hjNotMem3 : j ∉ A) (integerShift : Θ → ZMod (p ^ n)) (κ : I → Θ → ZMod (p ^ n))
    (hL : prob (fun ω => pencilCombination E i j s ω ≠ integerShift (Z ω)) ≤ τ)
    (hA : ∀ α ∈ A, prob (fun ω => E α ω ≠ κ α (Z ω)) ≤ τ) (t : ℝ≥0) (ht : (t : ℝ) ≤ scale12) :
    let x := shearedFieldElement S n b E i j
    ∀ r, norm2 (fibreInterp p N (extendByZeroAtInfinity2 x) r) ^ 2 + 2 * N.card * pencilCost p n b i j A t -
        shearErrorBound scale12 T τ (Fintype.card I) N.card ≤
      norm2 (fibreInterp p (insert (optionToProjLine p s) N) (Function.update (extendByZeroAtInfinity2 x) (optionToProjLine p s) (t • partitionValue W Z)) r) ^ 2 := by
  dsimp only
  intro r
  obtain ⟨E'', L, L', Δ, Z', hU, hF, hConstructionAux, hConstructionBound, h1, h2⟩ :=
    cone_filtration_norm_lower_bound S b N hW hT hn hij hcard hb hLowerBound17 hsupp hint hInftyNotMem hk hEval13 hτ hCardTauSmall E hE s hs Z hDataZ hΘ A
      hINotMem hjNotMem3 integerShift κ hL hA t ht
  have hint' : ∀ m, ∀ μ ∈ admissibleInterval p, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ := fun m μ _ => hint m μ
  have hd : ∀ m, ∀ μ ∈ admissibleInterval p, b i m μ = b j m μ ∨
      (2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b i m μ : ℝ) - b j m μ = 0
    · left
      exact NNReal.coe_injective (sub_eq_zero.mp h0)
    · right
      exact ⟨(hEval13 m μ h0).2.1, (hEval13 m μ h0).2.2⟩
  have hex := inserted_frame_norm_sq_lower_bound S i j b N hW hij hb hint' hd hInftyNotMem hk E'' hU hs hF hConstructionAux A hINotMem hjNotMem3 hConstructionBound t r
  have hnum := positive_excess_pairing_sum hW hT hn (hb i) (hb j) (fun m μ => hLowerBound17 i m μ) (hsupp i) hint N hk hEval13 t ht
  simp only [CoordinateMasking.norm_fibreInterp_eq_filtration] at hex ⊢
  have hφ : 0 ≤ entropyScale (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2) := by
    unfold entropyScale
    exact Real.sqrt_nonneg _
  have hK : 1 ≤ 1 + (N.card : ℝ) ^ 2 * entropyScale (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2) := by
    have := mul_nonneg (sq_nonneg (N.card : ℝ)) hφ
    linarith
  have hTSqLeTPowFour : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have hB : 0 ≤ scale12 ^ 2 := sq_nonneg _
  have h4 : scale12 ^ 2 * T ^ 2 ≤ scale12 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left hTSqLeTPowFour hB
  have h5 : scale12 ^ 2 * T ^ 4 ≤ scale12 ^ 2 * T ^ 4 *
      (1 + (N.card : ℝ) ^ 2 * entropyScale (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2)) :=
    le_mul_of_one_le_right (by positivity) hK
  have hScaleSumBound : 2 * (10 ^ 3 * scale12 ^ 2 * T ^ 4 *
      (1 + (N.card : ℝ) ^ 2 * entropyScale (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2))) + 100 * scale12 ^ 2 * T ^ 2 ≤
      shearErrorBound scale12 T τ (Fintype.card I) N.card := by
    unfold shearErrorBound
    nlinarith
  unfold pencilCost
  linear_combination h1 + hex + h2 + 2 * hnum + hScaleSumBound

end ZeroEstimates.Field
