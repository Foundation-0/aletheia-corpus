/- Reading edition
Proves that weight level sets are 0 or 1 valued and additive over families with disjoint
supports, and that a box sum of gathered points lies within Z⁻ᵏ of the fibre gather sum.
-/

module

public import P.Zeta.F.FibrewiseDepthAggregation
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.D.DisjointProfileShiftedPartitionBound
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.C.CellBlockCombinatorics
public import P.ZeroEstimates.C.CompositeModulusDigitApproximation
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.PrimeCoordinates.I.IndependentDigitSumApproximation
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory.FibreGatherEstimates.DisjointSupport3

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates ZeroEstimates.Field

theorem dist_finset_box_sum_le_sum_dist9 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

theorem fixed_by_stabilizer_finset_box_sum5 {K : Type} [Field K] {W : EquivariantModel K} {Γ σ : Type} {Z : SampleDomain → Γ} (s : Finset σ)
    {u : σ → W.M.F} (hu : ∀ i, Invariant2 Z (u i)) : Invariant2 Z (coneSum s u) := by
  unfold coneSum
  induction s.toList with
  | nil => intro g _; exact action_zero g
  | cons i l ih =>
    intro g hg
    simp only [List.map_cons, List.foldr_cons]
    rw [smul_box2, hu i g hg, ih g hg]

def prodFunctionsEquivFiberProd {ι κ : Type} (matrixBlock : κ → ι) (Γ Δ : Type) :
    (κ → Γ) × (ι → Δ) ≃ ∀ b : ι, Δ × ({k // matrixBlock k = b} → Γ) where
  toFun p b := (p.2 b, fun k => p.1 k.1)
  invFun g := (fun k => (g (matrixBlock k)).2 ⟨k, rfl⟩, fun b => (g b).1)
  left_inv _ := rfl
  right_inv g := by
    funext b
    refine Prod.ext rfl ?_
    funext ⟨k, hk⟩
    subst hk
    rfl

def fiberFunctionsEquiv {ι κ : Type} (matrixBlock : κ → ι) (Γ : Type) : (∀ b : ι, {k // matrixBlock k = b} → Γ) ≃ (κ → Γ) where
  toFun g k := g (matrixBlock k) ⟨k, rfl⟩
  invFun h _ k := h k.1
  left_inv g := by
    funext b ⟨k, hk⟩
    subst hk
    rfl
  right_inv _ := rfl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem inFixedPolar_box_of_nondegenerate (w : Quantitative2.Setup2 L) {x y : w.W.M.F} (hx : InFixedPolar x) (hy : InFixedPolar y) : InFixedPolar (x ⊞₂ y) := by
  have := Quantitative2.ExtensionBounds3.inFixedPolar_finset_sum w Finset.univ ![x, y] (fun i => by fin_cases i <;> simpa)
  simpa [cone_sum_fin_two] using this

variable (E : ZeroDensityData2 L)

theorem weightLevelSet_eq_zero_or_one (f : ZeroDensityData2.DepthProfile L) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (μ : ℝ) :
    E.weightLevelSet f τ i μ = 0 ∨ E.weightLevelSet f τ i μ = 1 := by
  by_cases h : ∃ j < E.index7, μ ∈ E.bandSet j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [ZeroDensityData2.CellBlocks.level_apply_of_mem_cell E f hj hμ]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · push_neg at h
    exact Or.inl (ZeroDensityData2.CellBlocks.level_eq_zero_of_not_mem E f h)

theorem weightLevelSet_mul_eq_zero_of_disjoint {f f' : ZeroDensityData2.DepthProfile L} (hd : ∀ τ j, f τ j ≠ 0 → f' τ j = 0)
    (τ : L ≃ₐ[ℚ] L) (i : ℕ) (μ : ℝ) : (E.weightLevelSet f τ i μ : ℝ) * E.weightLevelSet f' τ i μ = 0 := by
  by_cases h : ∃ j < E.index7, μ ∈ E.bandSet j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [ZeroDensityData2.CellBlocks.level_apply_of_mem_cell E f hj hμ, ZeroDensityData2.CellBlocks.level_apply_of_mem_cell E f' hj hμ]
    by_cases hf : f τ j = 0
    · simp [hf]
    · simp [hd τ j hf]
  · push_neg at h
    simp [ZeroDensityData2.CellBlocks.level_eq_zero_of_not_mem E f h]

theorem pairing_weightLevelSet_eq_zero_of_disjoint (m : ℕ) {f f' : ZeroDensityData2.DepthProfile L} (hd : ∀ τ j, f τ j ≠ 0 → f' τ j = 0) :
    totalCrossEnergy m (E.weightLevelSet f) (E.weightLevelSet f') = 0 := by
  unfold totalCrossEnergy
  refine Finset.sum_eq_zero fun τ _ => ?_
  unfold crossEnergy
  simp [weightLevelSet_mul_eq_zero_of_disjoint E hd τ]

theorem all_zero_or_unique_support {κ : Type} (s : Finset κ) (f : κ → ZeroDensityData2.DepthProfile L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    (∀ k ∈ s, f k τ j = 0) ∨ ∃ k₀ ∈ s, ∀ k ∈ s, k ≠ k₀ → f k τ j = 0 := by
  by_cases h : ∃ k₀ ∈ s, f k₀ τ j ≠ 0
  · obtain ⟨k₀, hk₀, hNonzero⟩ := h
    exact Or.inr ⟨k₀, hk₀, fun k hk hNe16 => hd k₀ hk₀ k hk (Ne.symm hNe16) τ j hNonzero⟩
  · push_neg at h
    exact Or.inl h

theorem sum_disjoint_family_le_bound {κ : Type} (s : Finset κ) (f : κ → ZeroDensityData2.DepthProfile L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) {m : ℕ}
    (hf : ∀ k τ j, f k τ j ≤ m) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : ∑ k ∈ s, f k τ j ≤ m := by
  rcases all_zero_or_unique_support s f hd τ j with h0 | ⟨k₀, hk₀, h0⟩
  · rw [Finset.sum_eq_zero h0]
    exact Nat.zero_le _
  · rw [Finset.sum_eq_single k₀ h0 (fun h => absurd hk₀ h)]
    exact hf _ _ _

theorem weightLevelSet_sum_of_disjoint {κ : Type} (s : Finset κ) (f : κ → ZeroDensityData2.DepthProfile L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) :
    E.weightLevelSet (fun τ j => ∑ k ∈ s, f k τ j) = ∑ k ∈ s, E.weightLevelSet (f k) := by
  funext τ i μ
  simp only [Finset.sum_apply]
  by_cases h : ∃ j < E.index7, μ ∈ E.bandSet j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [ZeroDensityData2.CellBlocks.level_apply_of_mem_cell E _ hj hμ,
      Finset.sum_congr rfl fun k _ => ZeroDensityData2.CellBlocks.level_apply_of_mem_cell E (f k) hj hμ]
    rcases all_zero_or_unique_support s f hd τ j with h0 | ⟨k₀, hk₀, h0⟩
    · rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero fun k hk => by simp [h0 k hk]]
      simp
    · rw [Finset.sum_eq_single k₀ h0 (fun h => absurd hk₀ h),
        Finset.sum_eq_single k₀ (fun k hk hNe16 => by simp [h0 k hk hNe16]) (fun h => absurd hk₀ h)]
  · push_neg at h
    rw [ZeroDensityData2.CellBlocks.level_eq_zero_of_not_mem E _ h]
    exact (Finset.sum_eq_zero fun k _ => ZeroDensityData2.CellBlocks.level_eq_zero_of_not_mem E (f k) h).symm

end ZetaTheory.FibreGatherEstimates.DisjointSupport3

namespace ZetaTheory.FibreGatherEstimates

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates ZeroEstimates.Field DisjointSupport3

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem grid_box_weighted_degree_le (hH : Quantitative2.BandApproximantExists L) : ∀ integerShift k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (matrixBlock : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q) (blockPoints : ι → SampleDomain → ResidueVector E.w.D q'),
      E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints →
    ∀ f : κ → ZeroDensityData2.DepthProfile L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → matrixBlock k = matrixBlock k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      dist (coneSum Finset.univ (fun k₁ => E.ℛ.evalOrZero (E.weightLevelSet (f k₁)) q (X k₁)) ⊞₂ E.shiftedPartition2 matrixBlock X blockPoints)
        (E.fibreGatherSum matrixBlock f q' blockPoints ⊞₂ E.shiftedPartition2 matrixBlock X blockPoints) ≤ (E.Z ^ k)⁻¹ := by
  intro integerShift k
  refine ⟨4 * integerShift + k + 4, ?_⟩
  intro E hE ι κ _ _ _ _ matrixBlock m q q' _ _ X blockPoints hF f hf hd
  obtain ⟨hm1, hMoment, hU, -, hUAux, -, -, hq, hq', hQScale, -, -⟩ := hF
  haveI : E.w.W.IsDense := E.w.toExt.isDense
  have hcR : 4 * integerShift + k + 4 ≤ E.depth6 := hE.1
  have hZT : E.Z ^ (4 * integerShift + k + 4) ≤ E.sc.T := hE.2.1
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hmn : m ≤ E.sc.n := by exact_mod_cast hMoment.trans E.hZLeNPrime
  have hShiftOfBounded : ∀ g : ZeroDensityData2.DepthProfile L, (∀ τ j, g τ j ≤ m) → ShiftChainCondition E.w E.sc E.depth6 E.B m (E.weightLevelSet g) :=
    fun g hg => ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, ZeroDensityData2.SliceDecomposition.hMapLevels E hg⟩
  have hdb : ∀ b, ∀ k ∈ Finset.univ.filter (fun k => matrixBlock k = b),
      ∀ k' ∈ Finset.univ.filter (fun k => matrixBlock k = b), k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0 := by
    intro b k hk k' hk' hNonzero
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
    exact hd k k' hNonzero (hk.trans hk'.symm)
  have hsum : ∀ b, (∑ k : {k // matrixBlock k = b}, E.weightLevelSet (f k.1)) = E.weightLevelSet (ZeroDensityData2.fibreDepthSum matrixBlock f b) := by
    intro b
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => matrixBlock k = b) (fun k => by simp) (fun k => E.weightLevelSet (f k))]
    exact (weightLevelSet_sum_of_disjoint E _ f (hdb b)).symm
  have hBlockSumShift : ∀ b, ShiftChainCondition E.w E.sc E.depth6 E.B m (∑ k : {k // matrixBlock k = b}, E.weightLevelSet (f k.1)) := by
    intro b
    rw [hsum b]
    exact hShiftOfBounded _ fun τ j => sum_disjoint_family_le_bound _ f (hdb b) hf τ j
  have hZKappaLeFourthRootT : E.Z ^ integerShift ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have h0 : (0 : ℝ) ≤ E.Z ^ integerShift := by positivity
    have h4 : (E.Z ^ integerShift) ^ 4 ≤ E.sc.T := by
      calc (E.Z ^ integerShift) ^ 4 = E.Z ^ (4 * integerShift) := by rw [← pow_mul, mul_comm]
        _ ≤ E.Z ^ (4 * integerShift + k + 4) := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ E.sc.T := hZT
    have hFourthRootPowCancel : ((E.Z ^ integerShift) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ = E.Z ^ integerShift := Real.pow_rpow_inv_natCast h0 (by norm_num)
    calc E.Z ^ integerShift = ((E.Z ^ integerShift) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ := hFourthRootPowCancel.symm
      _ ≤ E.sc.T ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      _ = E.sc.T ^ (1 / 4 : ℝ) := by norm_num
  have hcard : ∀ b, (Fintype.card {k // matrixBlock k = b} : ℝ) ≤ E.sc.T ^ (1 / 4 : ℝ) := fun b =>
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) (hUAux.trans hZKappaLeFourthRootT)
  have hCardQPrimeLe : (Fintype.card E.w.D : ℝ) * q' ≤ E.sc.τ * q / 8 := by
    have : (0 : ℝ) ≤ (Fintype.card E.w.D : ℝ) * q' := by positivity
    linarith
  have hY : Uniform2 fun o (b : ι) => ((blockPoints b o, fun k : {k // matrixBlock k = b} => X k.1 o) :
      ResidueVector E.w.D q' × ({k // matrixBlock k = b} → ResidueVector E.w.D q)) :=
    Locality.nondegenerate_comp_equiv hU (prodFunctionsEquivFiberProd matrixBlock _ _)
  obtain ⟨hEachYNondeg, hYMutuallyIndep⟩ := nondegenerate_family_iff.mp hY
  have hXMutuallyIndep : mutuallyIndep X := (nondegenerate_family_iff.mp (Locality.nondegenerate_fst_of_pair hU)).2
  have hEachXNondeg : ∀ k, Uniform2 (X k) := (nondegenerate_family_iff.mp (Locality.nondegenerate_fst_of_pair hU)).1
  have hBlockFstNondeg : ∀ b, Uniform2 (blockPoints b) := fun b => Locality.nondegenerate_fst_of_pair (hEachYNondeg b)
  have hBlockDegreeLe := fun b => E.ℛ.grid_box_weighted_degree_le (κ := {k // matrixBlock k = b}) (m := m) (q := q) (q' := q')
    (fun k => E.weightLevelSet (f k.1)) (by omega) (by omega) (fun k => hShiftOfBounded _ (hf k.1)) (hBlockSumShift b)
    (fun k l hKNeL => pairing_weightLevelSet_eq_zero_of_disjoint E m fun τ j hNonzero =>
      hd k.1 l.1 (fun h => hKNeL (Subtype.ext h)) (k.2.trans l.2.symm) τ j hNonzero)
    (fun k τ j μ => weightLevelSet_eq_zero_or_one E (f k.1) τ j μ) (hcard b) hq hq' hCardQPrimeLe (blockPoints b) (fun k => X k.1) (hEachYNondeg b)
  set u : ι → E.w.W.M.F := fun b =>
    coneSum Finset.univ fun k : {k // matrixBlock k = b} => E.ℛ.evalOrZero (E.weightLevelSet (f k.1)) q (X k.1) with hu
  set v : ι → E.w.W.M.F := fun b =>
    partitionValue E.w.W fun o (k : {k // matrixBlock k = b}) => E.w.shiftByIntegralVector 1 (X k.1) (fun o' => -E.w.galoisIntegerLift 1 (blockPoints b) o') o with hWitness
  set r : ι → E.w.W.M.F := fun b =>
    E.ℛ.evalOrZero (∑ k : {k // matrixBlock k = b}, E.weightLevelSet (f k.1)) q' (blockPoints b) with hr
  have hMb : ∀ b, dist (u b ⊞₂ v b) (r b ⊞₂ v b) ≤ E.sc.e * E.sc.T ^ 2 * Fintype.card {k // matrixBlock k = b} :=
    fun b => (hBlockDegreeLe b).2.1
  have hA : ∀ b, Uniform2 fun o (k : {k // matrixBlock k = b}) => E.w.shiftByIntegralVector 1 (X k.1) (fun o' => -E.w.galoisIntegerLift 1 (blockPoints b) o') o :=
    fun b => Locality.nondegenerate_snd_of_pair (hBlockDegreeLe b).1
  have hBlocksIndep : mutuallyIndep fun b o (k : {k // matrixBlock k = b}) =>
      E.w.shiftByIntegralVector 1 (X k.1) (fun o' => -E.w.galoisIntegerLift 1 (blockPoints b) o') o :=
    ZeroEstimates.mutuallyIndep_comp hYMutuallyIndep fun b p k => shiftByElement (E.w.galoisConjugateBasis 1) (p.2 k) (-lift2 (E.w.galoisConjugateBasis 1) p.1)
  have hBlockFamilyNondeg : Uniform2 fun o (b : ι) (k : {k // matrixBlock k = b}) =>
      E.w.shiftByIntegralVector 1 (X k.1) (fun o' => -E.w.galoisIntegerLift 1 (blockPoints b) o') o :=
    (nondegenerate_family_iff (E := fun b o (k : {k // matrixBlock k = b}) =>
      E.w.shiftByIntegralVector 1 (X k.1) (fun o' => -E.w.galoisIntegerLift 1 (blockPoints b) o') o)).mpr ⟨hA, hBlocksIndep⟩
  have hIndexedFamilyNondeg : Uniform2 fun o k₁ => E.shiftByLift matrixBlock X blockPoints k₁ o := Locality.nondegenerate_comp_equiv hBlockFamilyNondeg (fiberFunctionsEquiv matrixBlock _)
  obtain ⟨hEachIndexedNondeg, hFGIndep⟩ := nondegenerate_family_iff.mp hIndexedFamilyNondeg
  have hPartitionPolarFixed : ∀ k₁, InFixedPolar (partitionValue E.w.W (E.shiftByLift matrixBlock X blockPoints k₁)) ∧
      Invariant2 (E.shiftByLift matrixBlock X blockPoints k₁) (partitionValue E.w.W (E.shiftByLift matrixBlock X blockPoints k₁)) :=
    fun k₁ => ⟨polar_partitionElement (hEachIndexedNondeg k₁).1, partitionElement_fixedByStabilizer (hEachIndexedNondeg k₁).1⟩
  obtain ⟨innerSet, hK₂, hFlatSubconeMem, -⟩ := exists_flatSubcone_of_indep hFGIndep hPartitionPolarFixed
  have hvb : ∀ b, v b = coneSum Finset.univ fun k₁ : {k // matrixBlock k = b} => partitionValue E.w.W (E.shiftByLift matrixBlock X blockPoints k₁.1) := by
    intro b
    refine (partitionElement_eq_boxSum (hA b) Finset.univ fun o o' => ?_).trans (finsetBoxSum_congr fun k₁ _ => ?_)
    · simp [funext_iff]
    · obtain ⟨k₁, rfl⟩ := k₁
      rfl
  have hBoxSumEqV : E.shiftedPartition2 matrixBlock X blockPoints = coneSum Finset.univ v := by
    have h0 : E.shiftedPartition2 matrixBlock X blockPoints = coneSum Finset.univ fun k₁ => partitionValue E.w.W (E.shiftByLift matrixBlock X blockPoints k₁) :=
      partitionElement_eq_boxSum hIndexedFamilyNondeg Finset.univ fun o o' => by simp [funext_iff]
    rw [h0]
    refine hK₂.cone_sum_eq_of_inner_sum_eq (fun k₁ _ => hFlatSubconeMem k₁) (fun b _ => ?_) fun z hz => ?_
    · rw [hvb b]
      exact hK₂.finsetBoxSum_mem fun k₁ _ => hFlatSubconeMem k₁.1
    · rw [← Fintype.sum_fiberwise matrixBlock]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hvb b]
      exact (hK₂.sum_inner_le_inner_finset_box_sum hz fun k₁ _ => hFlatSubconeMem k₁.1).symm
  have hGatherPolarFixed : ∀ k₁, InFixedPolar (E.ℛ.evalOrZero (E.weightLevelSet (f k₁)) q (X k₁)) ∧ Invariant2 (X k₁) (E.ℛ.evalOrZero (E.weightLevelSet (f k₁)) q (X k₁)) :=
    fun k₁ => ⟨E.ℛ.outputNode (X k₁) (hShiftOfBounded _ (hf k₁)) hq (hEachXNondeg k₁), E.ℛ.fix (X k₁) (hShiftOfBounded _ (hf k₁)) hq (hEachXNondeg k₁)⟩
  obtain ⟨𝒦, hK, hmem, -⟩ := exists_flatSubcone_of_indep hXMutuallyIndep hGatherPolarFixed
  have hreg : coneSum Finset.univ (fun k₁ => E.ℛ.evalOrZero (E.weightLevelSet (f k₁)) q (X k₁)) = coneSum Finset.univ u := by
    refine hK.cone_sum_eq_of_inner_sum_eq (fun k₁ _ => hmem k₁) (fun b _ => hK.finsetBoxSum_mem fun k₁ _ => hmem k₁.1) fun z hz => ?_
    rw [← Fintype.sum_fiberwise matrixBlock]
    exact Finset.sum_congr rfl fun b _ => (hK.sum_inner_le_inner_finset_box_sum hz fun k₁ _ => hmem k₁.1).symm
  have hUFixedPolarAndRel : ∀ b, InFixedPolar (u b) ∧ Invariant2 (fun o => (blockPoints b o, fun k : {k // matrixBlock k = b} => X k.1 o)) (u b) := fun b =>
    ⟨Quantitative2.ExtensionBounds3.inFixedPolar_finset_sum E.w _ _ fun k₁ => (hGatherPolarFixed k₁.1).1,
      fixed_by_stabilizer_finset_box_sum5 _ fun k₁ => (hGatherPolarFixed k₁.1).2.mono fun o o' h => congrFun (congrArg Prod.snd h) k₁⟩
  have hVFixedPolarAndRel : ∀ b, InFixedPolar (v b) ∧ Invariant2 (fun o => (blockPoints b o, fun k : {k // matrixBlock k = b} => X k.1 o)) (v b) := by
    intro b
    refine ⟨polar_partitionElement (hA b).1, (partitionElement_fixedByStabilizer (hA b).1).mono fun o o' h => ?_⟩
    have h1 : blockPoints b o = blockPoints b o' := congrArg Prod.fst h
    have h2 : ∀ k₁ : {k // matrixBlock k = b}, X k₁.1 o = X k₁.1 o' := fun k₁ => congrFun (congrArg Prod.snd h) k₁
    funext k₁
    simp only [Quantitative2.Setup2.shiftByIntegralVector, Quantitative2.Setup2.galoisIntegerLift, h1, h2 k₁]
  have hrN : ∀ b, InFixedPolar (r b) ∧ Invariant2 (fun o => (blockPoints b o, fun k : {k // matrixBlock k = b} => X k.1 o)) (r b) := fun b =>
    ⟨E.ℛ.outputNode (blockPoints b) (hBlockSumShift b) hq' (hBlockFstNondeg b),
      (E.ℛ.fix (blockPoints b) (hBlockSumShift b) hq' (hBlockFstNondeg b)).mono fun o o' h => congrArg Prod.fst h⟩
  have hL : coneSum Finset.univ (fun k₁ => E.ℛ.evalOrZero (E.weightLevelSet (f k₁)) q (X k₁)) ⊞₂ E.shiftedPartition2 matrixBlock X blockPoints =
      coneSum Finset.univ fun b => u b ⊞₂ v b := by
    rw [hreg, hBoxSumEqV]
    have := box_sum_add_smul_box_sum hYMutuallyIndep hUFixedPolarAndRel hVFixedPolarAndRel (fun b => inFixedPolar_box_of_nondegenerate E.w (hUFixedPolarAndRel b).1 (hVFixedPolarAndRel b).1) 1
    simpa only [one_smul] using this
  have hBoxSumEqR : E.fibreGatherSum matrixBlock f q' blockPoints = coneSum Finset.univ r := by
    unfold ZeroDensityData2.fibreGatherSum
    exact finsetBoxSum_congr fun b _ => (congrArg (fun a => E.ℛ.evalOrZero a q' (blockPoints b)) (hsum b)).symm
  have hR : E.fibreGatherSum matrixBlock f q' blockPoints ⊞₂ E.shiftedPartition2 matrixBlock X blockPoints = coneSum Finset.univ fun b => r b ⊞₂ v b := by
    rw [hBoxSumEqR, hBoxSumEqV]
    have := box_sum_add_smul_box_sum hYMutuallyIndep hrN hVFixedPolarAndRel (fun b => inFixedPolar_box_of_nondegenerate E.w (hrN b).1 (hVFixedPolarAndRel b).1) 1
    simpa only [one_smul] using this
  have hcs : (∑ b, (Fintype.card {k // matrixBlock k = b} : ℝ)) = Fintype.card κ := by
    have : ∑ b, Fintype.card {k // matrixBlock k = b} = Fintype.card κ := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv matrixBlock)
    exact_mod_cast this
  have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
  have he0 : 0 < E.sc.e := E.sc.tPowInvPos
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hZPowPos : 0 < E.Z ^ k := by positivity
  have hETSqNonneg : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg he0.le (by positivity)
  have h1 : (Fintype.card κ : ℝ) * E.Z ^ k ≤ E.sc.T :=
    calc (Fintype.card κ : ℝ) * E.Z ^ k ≤ E.Z ^ integerShift * E.Z ^ k := mul_le_mul_of_nonneg_right hUAux hZPowPos.le
      _ = E.Z ^ (integerShift + k) := (pow_add _ _ _).symm
      _ ≤ E.Z ^ (4 * integerShift + k + 4) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ E.sc.T := hZT
  have h2 : E.sc.e * E.sc.T ^ 2 * E.sc.T ≤ 1 := by
    have hpos : 0 < E.sc.T ^ E.depth6 := by positivity
    calc E.sc.e * E.sc.T ^ 2 * E.sc.T = E.sc.e * E.sc.T ^ 3 := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.depth6 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) he0.le
      _ ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ E.depth6 := mul_le_mul_of_nonneg_right he hpos.le
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  rw [hL, hR]
  calc dist (coneSum Finset.univ fun b => u b ⊞₂ v b) (coneSum Finset.univ fun b => r b ⊞₂ v b)
      ≤ ∑ b, dist (u b ⊞₂ v b) (r b ⊞₂ v b) := dist_finset_box_sum_le_sum_dist9 _ _ _
    _ ≤ ∑ b, E.sc.e * E.sc.T ^ 2 * (Fintype.card {k // matrixBlock k = b} : ℝ) :=
        Finset.sum_le_sum fun b _ => hMb b
    _ = E.sc.e * E.sc.T ^ 2 * Fintype.card κ := by rw [← Finset.mul_sum, hcs]
    _ ≤ (E.Z ^ k)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hZPowPos]
        calc E.sc.e * E.sc.T ^ 2 * Fintype.card κ * E.Z ^ k
            = E.sc.e * E.sc.T ^ 2 * (Fintype.card κ * E.Z ^ k) := by ring
          _ ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T := mul_le_mul_of_nonneg_left h1 hETSqNonneg
          _ ≤ 1 := h2

end ZetaTheory.FibreGatherEstimates

end
