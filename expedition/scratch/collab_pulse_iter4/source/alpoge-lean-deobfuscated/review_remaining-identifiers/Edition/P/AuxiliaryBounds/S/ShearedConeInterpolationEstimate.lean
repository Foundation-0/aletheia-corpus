/- Reading edition
Records a symmetry of the cone relation at the point at infinity, and assembles bounds on
decreasing weight profiles, supports and localized data into an estimate for a sheared
cone interpolation.
-/

module

public import P.AuxiliaryBounds.S.ShearedFieldElementsAndErrorBound
public import P.AuxiliaryBounds.F.FrameInsertionNormLowerBound
public import P.AuxiliaryBounds.P.PositiveExcessMassBounds
public import P.AuxiliaryBounds.C.CoordinateMaskingIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D)
  {n : ℕ} {T scale12 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))


private theorem cone_rel_swap_at_infty {n : ℕ} (E₁ E₂ : SampleDomain → ZMod (p ^ n)) : Cone.IsAdaptedProjectiveBasis E₁ E₂ OnePoint.infty E₂ E₁ := by
  refine ⟨!![0, 1; 1, 0], ?_, ?_, ?_, 1, fun ω => ?_⟩
  · simp [Matrix.det_fin_two]
  · funext ω; simp [ratio_scalar_descends, Fin.sum_univ_two]
  · funext ω; simp [ratio_scalar_descends, Fin.sum_univ_two]
  · simp [projectiveForm]

open Classical in
theorem sheared_cone_interp_estimate (hW : StandardWindowConventions) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, IsDecreasingProfile n (b α)) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hInftyNotMem : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (hEval13 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ scale12)
    {τ : ℝ} (hτ : 0 ≤ τ) (hCardTauSmall : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {Nodes Grid : Type} [Fintype Nodes] [Fintype Grid] (X : SampleDomain → ZMod M) (T₀ : SampleDomain → Nodes) (T₁ : SampleDomain → Grid)
    (hNondegData : Uniform2 fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (hCardLe35 : (Fintype.card Nodes : ℝ) ≤ Real.exp T) (hCardSecondLe : (Fintype.card Grid : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → SampleDomain → ℤ) (hV : V none = lift2 X)
    (hVLeft : ∀ a, Loc (V (some (.inl a))) ∧ determinedBy (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ determinedBy (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod (p ^ n)) (hE : Bounds5 τ E V) :
    let x := shearedFieldElement S n b E none (some (.inr j))
    ∀ r, norm2 (fibreInterp p N (extendByZeroAtInfinity2 x) r) ^ 2 + 2 * N.card * (hi * coneMassSum p n (fun b' : σ₁ => b (some (.inr b'))) +
        windowedProfileGap p n (b none) (b (some (.inr j)))) - shearErrorBound scale12 T τ (Fintype.card (Option (σ₀ ⊕ σ₁))) N.card ≤
      norm2 (fibreInterp p (insert OnePoint.infty N) (Function.update (extendByZeroAtInfinity2 x) OnePoint.infty (hi.toNNReal • partitionValue W T₁)) r) ^ 2 := by
  intro x r
  obtain ⟨E', Δ, Z, hWitnessFirst, hWitnessSecond, hA, h1, h2⟩ := CoordinateMasking.cone_norm_sq_lower_bound S j b N hW hT hn hcard hb hLowerBound17 hsupp hInftyNotMem hk hlo hlh hhi hτ hCardTauSmall
    X T₀ T₁ hNondegData hM hCardLe35 hCardSecondLe V hV hVLeft hV₁ E hE
  have hnum := CoordinateMasking.combined_mass_estimate (T := T) (scale12 := scale12) (lo := lo) (hi := hi) j b N hW hT hn hb hLowerBound17 hsupp hint hk hEval13
    hlo hlh hhi
  have hint' : ∀ m, ∀ μ ∈ admissibleInterval p, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ :=
    fun m μ _ => hint m μ
  have hd : ∀ m, ∀ μ ∈ admissibleInterval p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · left
      have : (b none m μ : ℝ) = b (some (.inr j)) m μ := by linarith
      exact_mod_cast this
    · right
      exact (hEval13 m μ h0).2
  have hex := inserted_frame_norm_sq_lower_bound S none (some (.inr j)) b N hW (by simp) hb hint' hd hInftyNotMem hk E' hWitnessFirst hInftyNotMem
    (cone_rel_swap_at_infty (E' none) (E' (some (.inr j)))) hWitnessSecond
    ((Finset.univ.erase j).image (fun b' : σ₁ => (some (.inr b') : Option (σ₀ ⊕ σ₁)))) (by simp) (by simp)
    (by
      intro α hα
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hα
      obtain ⟨b', hb', rfl⟩ := hα
      obtain ⟨Δ', Z', hFirst, h2', hTLe⟩ := hA b' hb'
      exact ⟨Δ', Z', hFirst, hTLe, h2'⟩)
    hi.toNNReal r
  have hsum : ∑ α ∈ (Finset.univ.erase j).image (fun b' : σ₁ => (some (.inr b') : Option (σ₀ ⊕ σ₁))),
      Cone.mass2 p n (b α) = ∑ b' ∈ Finset.univ.filter (· ≠ j), Cone.mass2 p n (b (some (.inr b'))) := by
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
    congr 1
    ext b'
    simp
  rw [hsum] at hex
  rw [CoordinateMasking.norm_fibreInterp_eq_filtration] at hex ⊢
  rw [CoordinateMasking.norm_fibreInterp_eq_filtration] at hex ⊢
  have hMatrixScaleNonneg : 0 ≤ scale12 := by linarith
  have hφ : 0 ≤ entropyScale (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := Real.sqrt_nonneg _
  have hTSqLeTPowFour : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have hScaleErrorBoundNonneg : 0 ≤ scale12 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * entropyScale (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) := by
    positivity
  have hScaleSqTSqLeErrorBound : scale12 ^ 2 * T ^ 2 ≤ scale12 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * entropyScale (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) := by
    have : (1 : ℝ) ≤ 1 + N.card ^ 2 * entropyScale (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by
      have : 0 ≤ (N.card : ℝ) ^ 2 * entropyScale (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by positivity
      linarith
    calc scale12 ^ 2 * T ^ 2 ≤ scale12 ^ 2 * T ^ 4 := by gcongr
      _ = scale12 ^ 2 * T ^ 4 * 1 := by ring
      _ ≤ _ := by gcongr
  simp only [shearErrorBound]
  linarith

end ZeroEstimates
