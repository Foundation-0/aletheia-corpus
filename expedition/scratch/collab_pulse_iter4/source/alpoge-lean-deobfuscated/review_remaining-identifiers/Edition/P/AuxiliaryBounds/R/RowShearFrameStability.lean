/- Reading edition
Proves congruence and inverse properties of row shears, index bookkeeping for optional
shift indices, frame conditions for sheared variables, and a perturbation bound on squared
fibre norms.
-/

module
public import P.AuxiliaryBounds.P.ProjectiveLinePencilsAndCosts
public import P.AuxiliaryBounds.C.CoordinateMaskingIndependence
public import P.AuxiliaryBounds.F.FrameInsertionNormLowerBound
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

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

namespace ShearFrame

theorem row_shear_congr {σ : Type} [DecidableEq σ] {m : ℕ} {X Y : σ → SampleDomain → ZMod m} {ω ω' : SampleDomain}
    (h : ∀ α, X α ω = Y α ω') (i j : σ) (c : ZMod m) (α : σ) :
    rowShear2 X i j c α ω = rowShear2 Y i j c α ω' := by
  by_cases hα : α = i
  · rw [hα]; simp [rowShear2, h]
  · simp [rowShear2, Function.update_of_ne hα, h]

theorem row_shear_neg_cancel {σ : Type} [DecidableEq σ] {m : ℕ} (X : σ → SampleDomain → ZMod m) {i j : σ} (hij : i ≠ j)
    (c : ZMod m) (α : σ) (ω : SampleDomain) : rowShear2 (rowShear2 X i j c) i j (-c) α ω = X α ω := by
  by_cases hα : α = i
  · rw [hα]; simp [rowShear2, Function.update_of_ne hij.symm]
  · simp [rowShear2, Function.update_of_ne hα]

theorem prob_exists_finset_le_sum {ι : Type} (s : Finset ι) (A : ι → SampleDomain → Prop) :
    prob (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, prob (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact le_of_eq (Locality.prob_eq_zero fun ω ⟨k, hk, _⟩ => by simp at hk)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (FiniteProbability.event_measure_le_add_of_imp_or (B := A a) (C := fun ω => ∃ k ∈ s, A k ω) fun ω h1 h2 h3 => ?_).trans
      (add_le_add le_rfl ih)
    obtain ⟨k, hk, hA⟩ := h3
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact h1 hA
    · exact h2 ⟨k, hk, hA⟩

theorem row_shear_option_elim (hij : i ≠ j) (E : I → SampleDomain → ZMod (p ^ n)) (s : Option ℤ) :
    rowShear2 E i j (s.elim 0 fun s => (s : ZMod (p ^ n))) (s.elim j fun _ => i) = pencilCombination E i j s := by
  rcases s with _ | s
  · funext ω; simp [rowShear2, pencilCombination, Function.update_of_ne hij.symm]
  · funext ω; simp [rowShear2, pencilCombination]

theorem option_elim_index_cases (s : Option ℤ) :
    ((s.elim j fun _ => i) = i ∨ (s.elim j fun _ => i) = j) ∧
      ((s.elim i fun _ => j) = i ∨ (s.elim i fun _ => j) = j) := by
  rcases s with _ | s <;> simp

theorem option_elim_indices_ne (hij : i ≠ j) (s : Option ℤ) : (s.elim i fun _ => j) ≠ (s.elim j fun _ => i) := by
  rcases s with _ | s
  · exact hij
  · exact hij.symm

theorem frame_at_prime_row_shear (hij : i ≠ j) (G : I → SampleDomain → ZMod (p ^ n)) (s : Option ℤ) :
    IsAdaptedProjectiveBasis (rowShear2 G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) i)
      (rowShear2 G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) j) (optionToProjLine p s)
      (G (s.elim j fun _ => i)) (G (s.elim i fun _ => j)) := by
  rcases s with _ | s
  · refine ⟨!![0, 1; 1, 0], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [ratio_scalar_descends, Fin.sum_univ_two, rowShear2, Function.update_of_ne hij.symm]
    · funext ω; simp [ratio_scalar_descends, Fin.sum_univ_two, rowShear2]
    · simp [projectiveForm, optionToProjLine, rowShear2, Function.update_of_ne hij.symm]
  · refine ⟨!![1, (s : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [ratio_scalar_descends, Fin.sum_univ_two, rowShear2, Function.update_of_ne hij.symm]
    · funext ω; simp [ratio_scalar_descends, Fin.sum_univ_two, rowShear2, Function.update_of_ne hij.symm]
    · rcases n with _ | n'
      · have hs : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        rw [Units.val_one, one_mul]; exact congrArg (slotCompression p 0) (Subsingleton.elim _ _)
      · rw [slot_compression_zero_eq_cast2, slot_compression_zero_eq_cast2, Units.val_one, one_mul]
        simp [projectiveForm, optionToProjLine, rowShear2, Function.update_of_ne hij.symm, map_add, map_mul, map_intCast,
          ZMod.natCast_val]

open Classical in
theorem fibre_norm_sq_perturbation_bound (hij : i ≠ j) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, IsDecreasingProfile n (b α)) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12) (hScaleNonneg9 : 0 ≤ scale12)
    {τ : ℝ} (hτ : 0 ≤ τ) (hCardTauSmall : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E E'' : I → SampleDomain → ZMod (p ^ n)) (hE : Uniform2 fun ω α => E α ω) (hNondegEDoublePrime : Uniform2 fun ω α => E'' α ω)
    (hShiftLift2 : ∀ (s : ZMod (p ^ n)) α, prob (fun ω => rowShear2 E i j s α ω ≠ rowShear2 E'' i j s α ω) ≤
      8 * Fintype.card I * τ)
    (N' : Finset (OnePoint (ZMod p))) (w : OnePoint (ZMod p)) (u : W.M.F) (hu : norm2 u ≤ 2 * scale12 * T) :
    norm2 (Cone.hEval6 N' (Function.update (extendByZeroAtInfinity2 (shearedFieldElement S n b E i j)) w u)) ^ 2 ≤
      norm2 (Cone.hEval6 N' (Function.update (extendByZeroAtInfinity2 (shearedFieldElement S n b E'' i j)) w u)) ^ 2 +
        16 * N'.card ^ 2 * scale12 ^ 2 * T ^ 2 * entropyScale (8 * Fintype.card I * τ) (3 * T ^ 2) := by
  set ε := 8 * (Fintype.card I : ℝ) * τ with hε
  set φ := entropyScale ε (3 * T ^ 2) with hφ
  have hε0 : 0 ≤ ε := by positivity
  have hPhiNonneg : 0 ≤ φ := Real.sqrt_nonneg _
  have hTNonneg : 0 ≤ T := by linarith
  have hBZeroLe : ∀ α, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p, b α 0 μ ≤ scale12.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hScaleNonneg9]; exact hLowerBound17 α 0 μ
  have hSqrtCardMulLeTPhi : √(Fintype.card I : ℝ) * entropyScale ε (n * Real.log p) ≤ T * φ := by
    have h1 : √(Fintype.card I : ℝ) ≤ T := by
      rw [Real.sqrt_le_left hTNonneg]; nlinarith
    have h2 : entropyScale ε (n * Real.log p) ≤ φ := by
      simp only [hφ, entropyScale]
      apply Real.sqrt_le_sqrt
      have : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) hTNonneg
  have hdist : ∀ s : ℤ, dist (shearedFieldElement S n b E i j s) (shearedFieldElement S n b E'' i j s) ≤ 4 * scale12 * T * φ := by
    intro s
    have := sheared_element_dist_le_entropy S b hb hBZeroLe hij hE hNondegEDoublePrime hε0 (by linarith) hShiftLift2 s
    rw [Real.coe_toNNReal _ hScaleNonneg9] at this
    calc _ ≤ _ := this
      _ ≤ 4 * scale12 * (T * φ) := by gcongr
      _ = _ := by ring
  have hUniformShift : ∀ (E₀ : I → SampleDomain → ZMod (p ^ n)), (Uniform2 fun ω α => E₀ α ω) → ∀ s : ℤ,
      norm2 (shearedFieldElement S n b E₀ i j s) ≤ scale12 * T := by
    intro E₀ hENondeg s
    have hu := nondegenerate_shear5 hij hENondeg (s : ZMod (p ^ n))
    have := Cone.norm_cone_sum_le S hb hBZeroLe hu
    rw [Real.coe_toNNReal _ hScaleNonneg9] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hScaleNonneg9)
    rw [Real.sqrt_le_left hTNonneg]
    have : (Fintype.card I : ℝ) * n * Real.log p ≤ T * T := by
      rw [mul_assoc]; exact mul_le_mul hcard hn (by positivity) hTNonneg
    nlinarith
  set z := Function.update (extendByZeroAtInfinity2 (shearedFieldElement S n b E i j)) w u with hz
  set updatedFn := Function.update (extendByZeroAtInfinity2 (shearedFieldElement S n b E'' i j)) w u with hZAuxEq
  have hDistExtendLe : ∀ v, dist (z v) (updatedFn v) ≤ 4 * scale12 * T * φ := by
    intro v
    by_cases hWitness : v = w
    · rw [hWitness, hz, hZAuxEq, Function.update_self, Function.update_self, dist_self]; positivity
    rw [hz, hZAuxEq, Function.update_of_ne hWitness, Function.update_of_ne hWitness]
    cases v with
    | infty => show dist (0 : W.M.F) 0 ≤ _; rw [dist_self]; positivity
    | coe v0 => exact hdist _
  have hNormSumLe : ∀ v, norm2 (z v) + norm2 (updatedFn v) ≤ 4 * scale12 * T := by
    intro v
    by_cases hWitness : v = w
    · rw [hWitness, hz, hZAuxEq, Function.update_self, Function.update_self]; linarith
    rw [hz, hZAuxEq, Function.update_of_ne hWitness, Function.update_of_ne hWitness]
    cases v with
    | infty =>
      have h0 : norm2 (0 : W.M.F) = 0 := dist_self _
      show norm2 (0 : W.M.F) + norm2 (0 : W.M.F) ≤ _
      rw [h0]; nlinarith [mul_nonneg hScaleNonneg9 hTNonneg]
    | coe v0 =>
      change norm2 (shearedFieldElement S n b E i j (v0.val : ℤ)) + norm2 (shearedFieldElement S n b E'' i j (v0.val : ℤ)) ≤ _
      have := hUniformShift E hE (v0.val : ℤ)
      have := hUniformShift E'' hNondegEDoublePrime (v0.val : ℤ)
      have : 0 ≤ scale12 * T := mul_nonneg hScaleNonneg9 hTNonneg
      linarith
  have key := fibre_interp_norm_sq_sub_le N' z updatedFn OnePoint.infty
  rw [CoordinateMasking.norm_fibreInterp_eq_filtration, CoordinateMasking.norm_fibreInterp_eq_filtration] at key
  have hs1 : ∑ v ∈ N', dist (z v) (updatedFn v) ≤ N'.card * (4 * scale12 * T * φ) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => hDistExtendLe v
  have hSumNormLe : ∑ v ∈ N', (norm2 (z v) + norm2 (updatedFn v)) ≤ N'.card * (4 * scale12 * T) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => hNormSumLe v
  have hSumDistNonneg : 0 ≤ ∑ v ∈ N', dist (z v) (updatedFn v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hScaledNormSumLe := mul_le_mul hs1 hSumNormLe (Finset.sum_nonneg fun v _ => add_nonneg dist_nonneg dist_nonneg)
    (by positivity)
  nlinarith [hScaledNormSumLe, key]

end ShearFrame

end ZeroEstimates.Field
