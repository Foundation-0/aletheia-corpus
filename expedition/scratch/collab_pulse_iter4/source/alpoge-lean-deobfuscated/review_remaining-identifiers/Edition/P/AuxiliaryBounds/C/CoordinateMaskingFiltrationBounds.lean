/- Reading edition
Relates norms of fibre interpolation to projective filtration norms, bounds filtration
norms after shearing masked coordinates, and computes how inserting an independent
nondegenerate variable increases the squared norm by t²·H.
-/

module

public import P.AuxiliaryBounds.S.ShearedFieldElementsAndErrorBound
public import P.AuxiliaryBounds.C.ConeFibreInterpolationInequalities
public import P.AuxiliaryBounds.S.SupportFiberOrthogonalSplit
public import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
public import P.AuxiliaryBounds.S.ShearPerturbationEntropyBounds
public import P.PrimeCoordinates.T.TransportedProjectiveLinePairs
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.CoordinateMasking
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D)
  {n : ℕ} {T scale12 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem norm_fibreInterp_eq_filtration {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) : norm2 (fibreInterp p N z r) = norm2 (Cone.hEval6 N z) := by
  unfold fibreInterp Cone.hEval6
  rw [norm_projective_limit_eq_fiber p _ _ (embed2 p r)]


open Classical in
theorem sheared_filtration_masking_bound (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, IsDecreasingProfile n (b α)) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12) (hScaleNonneg9 : 0 ≤ scale12)
    {τ : ℝ} (hτ : 0 ≤ τ) (hCardTauSmall : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    (E E'' : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod (p ^ n)) (hE : Uniform2 fun ω α => E α ω)
    (hNondegEDoublePrime : Uniform2 fun ω α => E'' α ω)
    (hShiftLift2 : ∀ (s : ZMod (p ^ n)) α, prob (fun ω => rowShear2 E none (some (.inr j)) s α ω ≠
      rowShear2 E'' none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ)
    (N' : Finset (OnePoint (ZMod p))) (u : W.M.F) (hu : norm2 u ≤ 2 * scale12 * T) :
    norm2 (Cone.hEval6 N' (Function.update (extendByZeroAtInfinity2 (shearedFieldElement S n b E none (some (.inr j)))) OnePoint.infty u)) ^ 2 ≤
      norm2 (Cone.hEval6 N' (Function.update (extendByZeroAtInfinity2 (shearedFieldElement S n b E'' none (some (.inr j)))) OnePoint.infty u))
              ^ 2 + 16 * N'.card ^ 2 * scale12 ^ 2 * T ^ 2 * entropyScale (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by
  set ε := 8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * τ with hε
  set φ := entropyScale ε (3 * T ^ 2) with hφ
  have hε0 : 0 ≤ ε := by positivity
  have hPhiNonneg : 0 ≤ φ := Real.sqrt_nonneg _
  have hTNonneg : 0 ≤ T := by linarith
  have hBZeroLe : ∀ α, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p, b α 0 μ ≤ scale12.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hScaleNonneg9]; exact hLowerBound17 α 0 μ
  have hEntropyBound : √(Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * entropyScale ε (n * Real.log p) ≤ T * φ := by
    have h1 : √(Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T := by
      rw [Real.sqrt_le_left hTNonneg]; nlinarith
    have h2 : entropyScale ε (n * Real.log p) ≤ φ := by
      simp only [hφ, entropyScale]
      apply Real.sqrt_le_sqrt
      have : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) hTNonneg
  have hdist : ∀ s : ℤ, dist (shearedFieldElement S n b E none (some (.inr j)) s) (shearedFieldElement S n b E'' none (some (.inr j)) s) ≤
      4 * scale12 * T * φ := by
    intro s
    have := sheared_element_dist_le_entropy S b hb hBZeroLe (i := none) (j := some (.inr j)) (by simp) hE hNondegEDoublePrime hε0 (by linarith) hShiftLift2 s
    rw [Real.coe_toNNReal _ hScaleNonneg9] at this
    calc _ ≤ _ := this
      _ ≤ 4 * scale12 * (T * φ) := by gcongr
      _ = _ := by ring
  have hNondegShift : ∀ (E₀ : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod (p ^ n)), (Uniform2 fun ω α => E₀ α ω) → ∀ s : ℤ,
      norm2 (shearedFieldElement S n b E₀ none (some (.inr j)) s) ≤ scale12 * T := by
    intro E₀ hNondeg s
    have hu := nondegenerate_shear5 (i := none) (j := some (.inr j)) (by simp) hNondeg (s : ZMod (p ^ n))
    have := Cone.norm_cone_sum_le S hb hBZeroLe hu
    rw [Real.coe_toNNReal _ hScaleNonneg9] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hScaleNonneg9)
    rw [Real.sqrt_le_left hTNonneg]
    have : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log p ≤ T * T := by
      rw [mul_assoc]; exact mul_le_mul hcard hn (by positivity) hTNonneg
    nlinarith
  set z := Function.update (extendByZeroAtInfinity2 (shearedFieldElement S n b E none (some (.inr j)))) OnePoint.infty u with hz
  set updatedFun := Function.update (extendByZeroAtInfinity2 (shearedFieldElement S n b E'' none (some (.inr j)))) OnePoint.infty u with hZAuxEq
  have hDistExtendLe : ∀ v, dist (z v) (updatedFun v) ≤ 4 * scale12 * T * φ := by
    intro v
    cases v with
    | infty => simp [hz, hZAuxEq]; positivity
    | coe w =>
      simp only [hz, hZAuxEq, Function.update_of_ne (OnePoint.coe_ne_infty w), extendByZeroAtInfinity2]
      exact hdist _
  have hNormSumLe : ∀ v, norm2 (z v) + norm2 (updatedFun v) ≤ 4 * scale12 * T := by
    intro v
    cases v with
    | infty => simp [hz, hZAuxEq]; linarith
    | coe w =>
      simp only [hz, hZAuxEq, Function.update_of_ne (OnePoint.coe_ne_infty w), extendByZeroAtInfinity2]
      change norm2 (shearedFieldElement S n b E none (some (.inr j)) (w.val : ℤ)) +
        norm2 (shearedFieldElement S n b E'' none (some (.inr j)) (w.val : ℤ)) ≤ _
      have := hNondegShift E hE (w.val : ℤ)
      have := hNondegShift E'' hNondegEDoublePrime (w.val : ℤ)
      have : 0 ≤ scale12 * T := mul_nonneg hScaleNonneg9 hTNonneg
      linarith
  have key := fibre_interp_norm_sq_sub_le N' z updatedFun OnePoint.infty
  rw [norm_fibreInterp_eq_filtration, norm_fibreInterp_eq_filtration] at key
  have hs1 : ∑ v ∈ N', dist (z v) (updatedFun v) ≤ N'.card * (4 * scale12 * T * φ) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => hDistExtendLe v
  have hSumNormLe : ∑ v ∈ N', (norm2 (z v) + norm2 (updatedFun v)) ≤ N'.card * (4 * scale12 * T) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => hNormSumLe v
  have hSumDistNonneg : 0 ≤ ∑ v ∈ N', dist (z v) (updatedFun v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hScaledNormSumLe := mul_le_mul hs1 hSumNormLe (Finset.sum_nonneg fun v _ => add_nonneg dist_nonneg dist_nonneg)
    (by positivity)
  nlinarith [hScaledNormSumLe, key]

open Classical in
theorem normSq_filtration_insert_pair {N : Finset (OnePoint (ZMod p))} {w : OnePoint (ZMod p)} (hw : w ∉ N)
    (z : OnePoint (ZMod p) → W.M.F) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : SampleDomain → Γ₁} {R : SampleDomain → Γ} {Z₀ : SampleDomain → Θ}
    (hT : Loc T) (hRNondeg2 : Uniform2 R) (hi : Indep Z₀ R) (hTR : Indep T R) (hfix : ∀ v ∈ N, Invariant2 Z₀ (z v))
    (hTDetermined : determinedBy T Z₀) (t : ℝ≥0) :
    norm2 (Cone.hEval6 (insert w N) (Function.update z w (t • partitionValue W T))) ^ 2 + (t : ℝ) ^ 2 * H R =
      norm2 (Cone.hEval6 (insert w N) (Function.update z w (t • partitionValue W (pair2 T R)))) ^ 2 := by
  rw [← norm_fibreInterp_eq_filtration _ _ w, ← norm_fibreInterp_eq_filtration _ _ w]
  unfold fibreInterp
  have hNotMem : embed2 (K := PrimeFieldClosure p) p w ∉ N.map (embed2 p) := by rw [Finset.mem_map']; exact hw
  have hFixedAll : ∀ v ∈ N.map (embed2 (K := PrimeFieldClosure p) p), Invariant2 Z₀ (z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) := by
    intro v hWitness
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hWitness
    rw [ImportedGap.invFun_projective_embedding]; exact hfix v' hv'
  have key := normSq_supportFiberLimit_add_orthogonal p (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))
    hNotMem hT hRNondeg2 hi hFixedAll hTDetermined t (embed2 p w)
  have hMapInsert : (insert w N).map (embed2 (K := PrimeFieldClosure p) p) = insert (embed2 p w) (N.map (embed2 p)) := Finset.map_insert _ w N
  have hInsertAll : ∀ u : W.M.F, ∀ v ∈ insert (embed2 (K := PrimeFieldClosure p) p w) (N.map (embed2 p)),
      Function.update z w u (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) =
        Function.update (fun v => z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (embed2 p w) u v := by
    intro u v hWitness
    rcases Finset.mem_insert.1 hWitness with rfl | hWitness
    · simp [ImportedGap.invFun_projective_embedding]
    · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hWitness
      have hNeW : v' ≠ w := by rintro rfl; exact hw hv'
      rw [ImportedGap.invFun_projective_embedding, Function.update_of_ne hNeW, Function.update_of_ne, ImportedGap.invFun_projective_embedding]
      exact fun h => hNeW ((embed2 (K := PrimeFieldClosure p) p).injective h)
  rw [hMapInsert, supportFiberLimit_congr p _ _ _ _ (hInsertAll _), supportFiberLimit_congr p _ _ _ _ (hInsertAll _), ← key]
  rw [(partitionElement_pair_of_indep (W := W) hTR).1, smul_box]

end ZeroEstimates.CoordinateMasking
