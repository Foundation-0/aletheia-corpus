/- Reading edition
Expresses the shear carry offset through Boolean carry digits, builds a domain-splitting
equivalence, and bounds the comparison error between sheared stacked families and
reweighted top paths.
-/

module

public import P.Zeta.S.ShearCarryOffsets
public import P.ZeroEstimates.V.VanishingWeightShiftStability
public import P.ZeroEstimates.M.MixedRowsBoxSumSplitting
public import P.ZeroEstimates.I.IndependentBoxSumIdentities
public import P.ZeroEstimates.C.CoordinateShearsAndInterpolationNorms
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
public import P.ZeroEstimates.C.CenteredPartitionsAndIndependentGramPairs

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ShearCarryComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem zero_add_cone {A : ArithmeticModel} (x : A.M.F) : (0 : A.M.F) ⊞₂ x = x := by
  have h := smul_box_smul_same (0 : ℝ≥0) 1 x
  rwa [MetricCone.zero_smul', one_smul, zero_add, one_smul] at h

theorem dist_finset_box_sum_le_sum_dist13 {A : ArithmeticModel} {ι : Type} (s : Finset ι) (u u' : ι → A.M.F) :
    dist (coneSum s u) (coneSum s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : PairDecomposition Pl Rest σ)

def upperRepresentative (β : σ) : σ :=
  match e.symm β with
  | Sum.inl (π, _) => e.up π
  | Sum.inr _ => β

def carryDigit {q : σ → ℕ} (v : ℤ) (X : Box q) (α : σ) : Fin 2 :=
  match e.symm α with
  | Sum.inl (π, i) => if i = 0 then e.shearCarryIndicator v X π else 0
  | Sum.inr _ => 0

def upperCarryOffset (q : σ → ℕ) (α : σ) (c : Fin 2) : ℤ :=
  match e.symm α with
  | Sum.inl (_, i) => if i = 0 then (q α : ℤ) * (c : ℕ) else 0
  | Sum.inr _ => 0

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem carryOffset_eq_steps {q : σ → ℕ} [∀ α, NeZero (q α)] {v : ℤ} (hWitness : 0 ≤ v)
    (hLoMulLeUp : ∀ π, v * q (e.lo π) ≤ q (e.up π)) (X : Box q) (α : σ) :
    carryOffset e v X α = upperCarryOffset e q α (carryDigit e v X α) := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [carryOffset, upperCarryOffset, carryDigit, Equiv.symm_apply_apply, ite_true, PairDecomposition.shearCarryIndicator]
      rcases carry_eq_zero_or_one e hWitness hLoMulLeUp X π  with h | h <;> simp [h]
    · simp [carryOffset, upperCarryOffset]
  · simp [carryOffset, upperCarryOffset]

def boxProdFiberEquiv (Q₀ q : σ → ℕ) :
    Box Q₀ × Box q ≃ ∀ α, ZMod (Q₀ α) × ∀ b : {β // upperRepresentative e β = α}, ZMod (q b.1) where
  toFun p α := (p.1 α, fun b => p.2 b.1)
  invFun r := (fun α => (r α).1, fun β => (r (upperRepresentative e β)).2 ⟨β, rfl⟩)
  left_inv _ := rfl
  right_inv r := by
    funext α
    refine Prod.ext rfl (funext fun b => ?_)
    obtain ⟨β, rfl⟩ := b
    rfl

theorem shift_comparison_le {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q Q₀ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q₀ α)]
    {v : ℤ} (hWitness : 0 ≤ v) (hLoMulLeUp : ∀ π, v * q (e.lo π) ≤ q (e.up π)) (hqMulTPowLe : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α)
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (Q₀ α) (st α)) :
    Le (fun b X => addCarryOffset e v b X) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (reweight 1 (e.shearCarryIndicator v) (topPath : StructuralData w (Box q)))
      (Fintype.card σ * (50 * sc.e + 20 * entropyScale (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)) := by
  refine ⟨fun d => (Equiv.addRight (fun α => ((carryOffset e v d α : ℤ) : ZMod (Q₀ α)))).bijective, fun A X hAXProp => ?_⟩
  set B : ∀ α, SampleDomain → ZMod (Q₀ α) := fun α o => A o α with hSumEq17
  set W : ∀ α, SampleDomain → Fin 2 := fun α o => carryDigit e v (X o) α with hCast2
  set E : ∀ α, SampleDomain → ZMod (Q₀ α) × ∀ b : {β // upperRepresentative e β = α}, ZMod (q b.1) :=
    fun α o => (A o α, fun b => X o b.1) with hEEq
  have hR : Uniform2 fun o α => E α o := Locality.nondegenerate_comp_equiv hAXProp (boxProdFiberEquiv e Q₀ q)
  obtain ⟨hRLoc, hRI⟩ := nondegenerate_family_iff.mp hR
  have hBX : ∀ α, Uniform2 (B α) ∧ Indep (B α) (fun o => (E α o).2) := fun α =>
    let h := nondegenerate_pair_iff.mp (hRLoc α); ⟨h.1, h.2.2⟩
  have hWMeas : ∀ α, determinedBy (W α) (fun o => (E α o).2) := by
    intro α ω ω' h
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · have hu : upperRepresentative e (e.up π) = e (Sum.inl (π, 0)) := by simp [upperRepresentative, PairDecomposition.up]
        have hl : upperRepresentative e (e.lo π) = e (Sum.inl (π, 0)) := by simp [upperRepresentative, PairDecomposition.lo, PairDecomposition.up]
        have h1 : X ω (e.up π) = X ω' (e.up π) := congrFun h ⟨e.up π, hu⟩
        have h2 : X ω (e.lo π) = X ω' (e.lo π) := congrFun h ⟨e.lo π, hl⟩
        simp only [hCast2, carryDigit, Equiv.symm_apply_apply, ite_true, PairDecomposition.shearCarryIndicator, PairDecomposition.auxiliaryIndex2, h1, h2]
        rfl
      · simp [hCast2, carryDigit]
    · simp [hCast2, carryDigit]
  have hBWIndep : ∀ α, Indep (B α) (W α) := fun α => (hBX α).2.mono (fun _ _ h => h) (hWMeas α)
  have hWLoc : ∀ α, Loc (W α) := fun α => (hBWIndep α).2.1
  have hPairIndep : mutuallyIndep fun α => pair2 (B α) (W α) := mutuallyIndep.of_determinedBy hRI fun α ω ω' h => by
    have h1 : B α ω = B α ω' := congrArg Prod.fst h
    have h2 : W α ω = W α ω' := hWMeas α ω ω' (congrArg Prod.snd h)
    simp only [pair2, h1, h2]
  have hWIndep : mutuallyIndep W := mutuallyIndep.of_determinedBy hRI fun α ω ω' h => hWMeas α ω ω' (congrArg Prod.snd h)
  have hBNondeg : ∀ α, Uniform2 (B α) := fun α => (hBX α).1
  have hPartitionEq : partitionValue w.A.toEquivariantModel (fun o => e.shearCarryIndicator v (X o)) = partitionValue w.A.toEquivariantModel (fun o α => W α o) := by
    refine ConeBounds.partition_eq_of_mutual_determination (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext π
      have h3 := congrFun h (e.up π)
      simpa [hCast2, carryDigit, PairDecomposition.up] using h3
    · funext α
      simp only [hCast2, carryDigit]
      rw [h]
  have hPartitionSum : partitionValue w.A.toEquivariantModel (fun o α => W α o) = coneSum Finset.univ fun α => partitionValue w.A.toEquivariantModel (W α) :=
    (finset_box_sum_partition_eq_joint w.A hWIndep hWLoc).symm
  have hShiftEq : ∀ α, (fun o => addCarryOffset e v (A o) (X o) α) = shift2 (B α) (fun o => upperCarryOffset e q α (W α o)) := by
    intro α
    funext o
    simp only [addCarryOffset, shift2, hSumEq17, hCast2, carryOffset_eq_steps e hWitness hLoMulLeUp]
  have hShiftNondeg : ∀ α, Uniform2 (shift2 (B α) (fun o => upperCarryOffset e q α (W α o))) := fun α =>
    (Indep.shearMatrix (hBNondeg α) (hBWIndep α) fun c => Equiv.addRight ((upperCarryOffset e q α c : ℤ) : ZMod (Q₀ α))).1
  have hx0 : ∀ α, ((J α).Y (B α)).mean2 = 0 ∧ Invariant2 (pair2 (B α) (W α)) ((J α).Y (B α)) := fun α =>
    ⟨(J α).toRationalApproximantFamily.mean _ (hBNondeg α), ((J α).toRationalApproximantFamily.fix _ (hBNondeg α)).mono fun ω ω' h => congrArg Prod.fst h⟩
  have hx1 : ∀ α, ((J α).Y (shift2 (B α) (fun o => upperCarryOffset e q α (W α o)))).mean2 = 0 ∧
      Invariant2 (pair2 (B α) (W α)) ((J α).Y (shift2 (B α) (fun o => upperCarryOffset e q α (W α o)))) := fun α =>
    ⟨(J α).toRationalApproximantFamily.mean _ (hShiftNondeg α), ((J α).toRationalApproximantFamily.fix _ (hShiftNondeg α)).mono fun ω ω' h => by
      have h1 : B α ω = B α ω' := congrArg Prod.fst h
      have h2 : W α ω = W α ω' := congrArg Prod.snd h
      simp only [shift2, h1, h2]⟩
  have hy : ∀ α, (partitionValue w.A.toEquivariantModel (W α)).mean2 = 0 ∧ Invariant2 (pair2 (B α) (W α)) (partitionValue w.A.toEquivariantModel (W α)) :=
    fun α => ⟨firstMoment_partitionElement _ (hWLoc α), (partitionElement_fixedByStabilizer (hWLoc α)).mono fun ω ω' h => congrArg Prod.snd h⟩
  have hSplitZero := (splitPowerCoordinates hPairIndep hx0 hy).1
  have r1 := (splitPowerCoordinates hPairIndep hx1 hy).1
  have hH : ∀ α, H (W α) ≤ sc.G := fun α => by
    have h1 := entropy_le_log_card (hWLoc α)
    norm_num at h1
    linarith [sc.hundred_le_T, sc.threshold_le_half, Real.log_two_lt_d9]
  have hFourLe : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) sc.hundred_le_T 10)
  have hInvLe : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 4) hFourLe
    simpa [one_div] using h1
  have hκ : ∀ α c, |(upperCarryOffset e q α c : ℝ)| ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by
    intro α c
    have hq : (q α : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by
      rw [le_inv_mul_iff₀ (by positivity)]
      linarith [hqMulTPowLe α]
    have h0 : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by positivity
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · by_cases hi : i = 0
      · subst hi
        fin_cases c <;> simp [upperCarryOffset] <;> linarith
      · simpa [upperCarryOffset, hi] using h0
    · simpa [upperCarryOffset] using h0
  have hgoal : dist (coneSum Finset.univ (fun α => (J α).Y (B α)) ⊞₂ partitionValue w.A.toEquivariantModel (fun o α => W α o))
      (coneSum Finset.univ (fun α => (J α).Y (shift2 (B α) (fun o => upperCarryOffset e q α (W α o)))) ⊞₂
        partitionValue w.A.toEquivariantModel (fun o α => W α o)) ≤
      Fintype.card σ * (50 * sc.e + 20 * entropyScale (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) := by
    rw [hPartitionSum, hSplitZero, r1]
    refine (dist_finset_box_sum_le_sum_dist13 _ _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 50 * sc.e + 20 * entropyScale (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)
      fun α _ => ?_).trans (le_of_eq ?_)
    · rw [dist_comm]
      exact Setup2.VanishingWeights.dist_shift_box_le_with_entropy w (J α) (hBNondeg α) (hWLoc α) (hBWIndep α) (hH α) (upperCarryOffset e q α) hInvLe (hκ α)
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hFunEq : (fun α => (J α).toRationalApproximantFamily.Y (fun o => addCarryOffset e v (A o) (X o) α)) =
      fun α => (J α).Y (shift2 (B α) (fun o => upperCarryOffset e q α (W α o))) := funext fun α => by rw [hShiftEq α]
  change dist (coneSum Finset.univ (fun α => (J α).toRationalApproximantFamily.Y (fun o => A o α)) ⊞₂
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => e.shearCarryIndicator v (X o)))
      (coneSum Finset.univ (fun α => (J α).toRationalApproximantFamily.Y (fun o => addCarryOffset e v (A o) (X o) α)) ⊞₂
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => e.shearCarryIndicator v (X o))) ≤ _
  rw [one_smul, zero_add_cone, hPartitionEq, hFunEq]
  exact hgoal

end ZetaTheory.WeightedStepFiberCompatibility.ShearCarryComparison
