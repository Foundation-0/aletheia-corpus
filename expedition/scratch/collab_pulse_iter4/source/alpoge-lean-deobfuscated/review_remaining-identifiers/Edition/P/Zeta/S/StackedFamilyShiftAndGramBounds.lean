/- Reading edition
Proves distance subadditivity for box sums, orthogonality and a Pythagorean identity for
independent centered fixed elements, and shift-distance and Gram-pairing bounds for
stacked graded families over product residue rings.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.P.ProductCompatibilityRescaling
public import P.Zeta.C.CoarsenedScalePushforward
public import P.Zeta.S.ShiftedCellGramSmallness
public import P.Zeta.P.ProjectedPartitionSumApproximation
public import P.Zeta.A.AffineRelatedCellsPartitionDistance
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.I.IndependentBoxSumIdentities
public import P.ZeroEstimates.S.SupportedDegreeZeroSplitting
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.ZeroEstimates.S.ScaleAndBinaryEntropyBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.MultiLevelApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells


private theorem dist_finsetBoxSum_le_sum3 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

private def prodPiEquivPiProd {σ : Type} {Γ Δ : σ → Type} : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem stacked_shift_dist_le_entropy_sum (w : ZeroEstimates.Setup2) {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {Q Q₂ : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (Q₂ α)] {s : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.VanishingWeights sc (Q α) (s α)) (J₂ : ∀ α, w.VanishingWeights sc (Q₂ α) (s α))
    (hQ₂ : ∀ α, 4 * (Q α : ℝ) ≤ sc.τ * Q₂ α) (hcard : ∀ α, (Q₂ α : ℝ) ≤ Real.exp sc.T)
    {Γ : Type} [Fintype Γ] {B : SampleDomain → ∀ α, ZMod (Q α)} {X : SampleDomain → Γ} {D : SampleDomain → ∀ α, ZMod (Q₂ α)}
    (hU : Uniform2 fun ω => (B ω, X ω, D ω)) (ν : Γ → σ → ℤ) {radius9 : ℝ} (hR : ∀ x α, |(ν x α : ℝ)| ≤ radius9)
    (hAnalytic23 : ∀ α, radius9 / Q α ≤ 1 / 8) :
    dist ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun ω α => B ω α + ((ν (X ω) α : ℤ) : ZMod (Q α))) ⊞₂
        partitionValue w.A.toEquivariantModel D)
      ((StructuralData.stack fun α => (J₂ α).toRationalApproximantFamily.toStructuralData).Y
          (fun ω α => D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))) ⊞₂
        partitionValue w.A.toEquivariantModel D) ≤
      ∑ α, (70 * sc.e + 20 * entropyScale (2 * (radius9 / Q α) + 2 * sc.τ) sc.T) := by
  classical
  set A := w.A with hA
  set V : SampleDomain → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (X ω) α : ℤ) : ZMod (Q α)) with hVDef
  have hBXDNondeg : Uniform2 (pair2 B (pair2 X D)) := hU
  have hVXDNondeg : Uniform2 (pair2 V (pair2 X D)) := by
    have := Uniform2.pair_add_function_of_snd hBXDNondeg (fun p : Γ × (∀ α, ZMod (Q₂ α)) => fun α => ((ν p.1 α : ℤ) : ZMod (Q α)))
    exact this
  obtain ⟨hV, hXD, hVXDIndep⟩ := (nondegenerate_pair_iff).1 hVXDNondeg
  obtain ⟨hX, hD, hXDIndep⟩ := (nondegenerate_pair_iff).1 hXD
  have hVDIndep : Indep V D := hVXDIndep.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h; exact h.2)
  have hVDNondeg : Uniform2 (pair2 V D) := (nondegenerate_pair_iff).2 ⟨hV, hD, hVDIndep⟩
  have hVDPairFamilyNondeg : Uniform2 fun ω α => (V ω α, D ω α) :=
    Locality.nondegenerate_comp_equiv hVDNondeg (prodPiEquivPiProd (Γ := fun α => ZMod (Q α)) (Δ := fun α => ZMod (Q₂ α)))
  obtain ⟨hPairCoordNondeg, hPairFamilyIndep⟩ := (nondegenerate_family_iff (E := fun α ω => (V ω α, D ω α))).1 hVDPairFamilyNondeg
  have hVCoordNondeg : ∀ α, Uniform2 fun ω => V ω α := fun α => ((nondegenerate_pair_iff).1 (hPairCoordNondeg α)).1
  have hDCoordNondeg : ∀ α, Uniform2 fun ω => D ω α := fun α => ((nondegenerate_pair_iff).1 (hPairCoordNondeg α)).2.1
  have hVDCoordIndep : ∀ α, Indep (fun ω => V ω α) (fun ω => D ω α) := fun α => ((nondegenerate_pair_iff).1 (hPairCoordNondeg α)).2.2
  have hVDCoordIndep : ∀ α, Indep (fun ω => V ω α) (fun ω => D ω α) := fun α => ((nondegenerate_pair_iff).1 (hPairCoordNondeg α)).2.2
  have hDFamilyIndep : mutuallyIndep fun α ω => D ω α := ((nondegenerate_family_iff (E := fun α ω => D ω α)).1 hD).2
  have hB : Uniform2 B := ((nondegenerate_pair_iff).1 hBXDNondeg).1
  have hBCoordNondeg : ∀ α, Uniform2 fun ω => B ω α := fun α => ((nondegenerate_family_iff (E := fun α ω => B ω α)).1 hB).1 α
  have hBXDIndep : Indep B (pair2 X D) := ((nondegenerate_pair_iff).1 hBXDNondeg).2.2
  set liftedV : ∀ α, SampleDomain → ZMod (Q₂ α) := fun α ω => D ω α + ((((V ω α).val : ℤ)) : ZMod (Q₂ α)) with hLiftedVEq
  set shiftedB : ∀ α, SampleDomain → ZMod (Q₂ α) := fun α ω => D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))
    with hShiftedBEq
  have hLiftedVNondeg : ∀ α, Uniform2 (liftedV α) := by
    intro α
    have hp : Uniform2 (pair2 (fun ω => D ω α) (fun ω => V ω α)) := (nondegenerate_pair_iff).2 ⟨hDCoordNondeg α, hVCoordNondeg α, (hVDCoordIndep α).symm⟩
    exact Uniform2.toPaired (Uniform2.pair_add_function_of_snd hp (fun v : ZMod (Q α) => (((v.val : ℤ)) : ZMod (Q₂ α))))
  have hDBXNondeg : Uniform2 (pair2 D (pair2 B X)) := by
    exact Locality.nondegenerate_comp_equiv hBXDNondeg
      (Equiv.mk (fun p => (p.2.2, (p.1, p.2.1))) (fun p => (p.2.1, (p.2.2, p.1))) (fun _ => rfl) (fun _ => rfl) :
        ((∀ α, ZMod (Q α)) × Γ × (∀ α, ZMod (Q₂ α))) ≃ ((∀ α, ZMod (Q₂ α)) × (∀ α, ZMod (Q α)) × Γ))
  have hShiftedBNondeg : ∀ α, Uniform2 (shiftedB α) := by
    have h1 := Uniform2.toPaired (Uniform2.pair_add_function_of_snd hDBXNondeg (fun p : (∀ α, ZMod (Q α)) × Γ =>
      fun α => ((((p.1 α).val : ℤ) + ν p.2 α : ℤ) : ZMod (Q₂ α))))
    exact fun α => ((nondegenerate_family_iff (E := fun α ω => shiftedB α ω)).1 h1).1 α
  have hunit : ∀ α, dist ((J₂ α).Y (liftedV α) ⊞₂ partitionValue A.toEquivariantModel (fun ω => D ω α))
      ((J α).Y (fun ω => V ω α) ⊞₂ partitionValue A.toEquivariantModel (fun ω => D ω α)) ≤ 50 * sc.e := by
    intro α
    have hDVCoordIndep : Indep (fun ω => D ω α) (fun ω => V ω α) := (hVDCoordIndep α).symm
    have hDLiftVIndep : Indep (fun ω => D ω α) (lift2 fun ω => V ω α) :=
      hDVCoordIndep.mono (fun _ _ h => h) (fun ω ω' h => by simp only [lift2, h])
    have hQTwoPos : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    refine ZetaTheory.SelectedCoordinatePairs.dist_partition_sums_of_affine_relation w (J₂ α) (J α) (degreeVec := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      (hDCoordNondeg α).1 (by simpa [ZMod.card] using hcard α) (hVCoordNondeg α) (hVDCoordIndep α)
      (fun d : ZMod (Q₂ α) => ((d.val : ℕ) : ℤ)) (hLiftedVNondeg α) ?_
    have hWrapProb := shift_wraparound_prob_le (X := fun ω => D ω α) (V := lift2 fun ω => V ω α) (hDCoordNondeg α) hDLiftVIndep (m := Q α) (fun ω => by
      have h1 : (((V ω α).val : ℕ) : ℝ) < Q α := by exact_mod_cast ZMod.val_lt (V ω α)
      simp only [lift2]
      rw [abs_of_nonneg (by positivity)]
      push_cast
      exact h1.le)
    have hle : (Q α : ℝ) / Q₂ α ≤ sc.τ / 4 := by
      rw [div_le_div_iff₀ hQTwoPos (by norm_num)]
      linarith [hQ₂ α]
    refine le_trans (le_of_eq ?_) (hWrapProb.trans hle)
    simp [lift2, liftedV, shift2]
  have hLiftedVDistLe : ∀ α, dist ((J₂ α).Y (liftedV α)) ((J₂ α).Y (shiftedB α)) ≤
      20 * sc.e + 20 * entropyScale (2 * (radius9 / Q α) + 2 * sc.τ) sc.T := by
    intro α
    refine Setup2.VanishingWeights.dist_le_of_disagreement w (J₂ α) (J₂ α) (hLiftedVNondeg α) (hShiftedBNondeg α) (by linarith [hAnalytic23 α]) ?_
    have hBAuxiliary2 : Indep (fun ω => B ω α) (fun ω => ν (X ω) α) :=
      hBXDIndep.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => by
        simp only [pair2, Prod.mk.injEq] at h; rw [h.1])
    have hWrapProb := shift_wraparound_prob_le (X := fun ω => B ω α) (V := fun ω => ν (X ω) α) (hBCoordNondeg α) hBAuxiliary2 (m := radius9)
      (fun ω => hR (X ω) α)
    refine le_trans ?_ hWrapProb
    unfold prob
    refine measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hEq
    apply hω
    have hne' : (((shift2 (fun ω => B ω α) (fun ω => ν (X ω) α) ω).val : ℤ)) = ((B ω α).val : ℤ) + ν (X ω) α := hEq
    have hLiftedVEqShiftedB : liftedV α ω = shiftedB α ω := by
      show D ω α + ((((V ω α).val : ℤ)) : ZMod (Q₂ α)) =
        D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))
      rw [← hne']
      rfl
    show (((liftedV α ω).val : ℤ)) = ((shiftedB α ω).val : ℤ)
    rw [hLiftedVEqShiftedB]
  have hYVMem : ∀ α, (J α).Y (fun ω => V ω α) ∈ ZeroEstimates.stabilizerSlice A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨Invariant2.mono ((J α).fix _ (hVCoordNondeg α)) (fun ω ω' h => congrArg Prod.fst h), (J α).mean _ (hVCoordNondeg α)⟩
  have hYLiftedVMem : ∀ α, (J₂ α).Y (liftedV α) ∈ ZeroEstimates.stabilizerSlice A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨Invariant2.mono ((J₂ α).fix _ (hLiftedVNondeg α)) (fun ω ω' h => by
      have h1 : V ω α = V ω' α := congrArg Prod.fst h
      have h2 : D ω α = D ω' α := congrArg Prod.snd h
      simp only [liftedV, h1, h2]), (J₂ α).mean _ (hLiftedVNondeg α)⟩
  have hPartitionDMem : ∀ α, partitionValue A.toEquivariantModel (fun ω => D ω α) ∈ ZeroEstimates.stabilizerSlice A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨Invariant2.mono (partitionElement_fixedByStabilizer (hDCoordNondeg α).1) (fun ω ω' h => congrArg Prod.snd h),
      ZetaTheory.TransferCertificate.partitionElement_firstMoment_zero (w := w) _ (hDCoordNondeg α).1⟩
  have hPartitionDEqBoxSum : partitionValue A.toEquivariantModel D = coneSum Finset.univ fun α => partitionValue A.toEquivariantModel fun ω => D ω α :=
    (ZeroEstimates.finset_box_sum_partition_eq_joint A hDFamilyIndep (fun α => (hDCoordNondeg α).1)).symm
  have hVPartitionComparison := (ZeroEstimates.dist_sq_and_box_sum_of_mutually_indep A hPairFamilyIndep hYVMem hPartitionDMem).2
  have hLiftedVPartitionComparison := (ZeroEstimates.dist_sq_and_box_sum_of_mutually_indep A hPairFamilyIndep hYLiftedVMem hPartitionDMem).2
  change dist (coneSum Finset.univ (fun α => (J α).Y fun ω => V ω α) ⊞₂ partitionValue A.toEquivariantModel D)
    (coneSum Finset.univ (fun α => (J₂ α).Y (shiftedB α)) ⊞₂ partitionValue A.toEquivariantModel D) ≤ _
  have h1 : dist (coneSum Finset.univ (fun α => (J α).Y fun ω => V ω α) ⊞₂ partitionValue A.toEquivariantModel D)
      (coneSum Finset.univ (fun α => (J₂ α).Y (liftedV α)) ⊞₂ partitionValue A.toEquivariantModel D) ≤ ∑ α : σ, 50 * sc.e := by
    rw [hPartitionDEqBoxSum, hVPartitionComparison, hLiftedVPartitionComparison]
    refine (dist_finsetBoxSum_le_sum3 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [dist_comm]
    exact hunit α
  have h2 : dist (coneSum Finset.univ (fun α => (J₂ α).Y (liftedV α)) ⊞₂ partitionValue A.toEquivariantModel D)
      (coneSum Finset.univ (fun α => (J₂ α).Y (shiftedB α)) ⊞₂ partitionValue A.toEquivariantModel D) ≤
      ∑ α, (20 * sc.e + 20 * entropyScale (2 * (radius9 / Q α) + 2 * sc.τ) sc.T) := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact (dist_finsetBoxSum_le_sum3 _ _ _).trans (Finset.sum_le_sum fun α _ => hLiftedVDistLe α)
  calc _ ≤ _ := dist_triangle _ _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring


private theorem gram_eq_zero_of_indep_fixed2 {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {Γ Δ : Type} {Z : SampleDomain → Γ}
    {Z' : SampleDomain → Δ} (h : Indep Z Z') {N u : W.M.F} (hN : InFixedPolar N) (hFixedN : Invariant2 Z N) (hu : Invariant2 Z' u) : pairing2 N u = 0 := by
  have e := DigitPartitionGeometry.gram_box_of_indep h hN hFixedN (AuxiliaryTheory.PrimeCoordinates.ImportedChain.fixedByStabilizer_zero Z') hu
  rwa [box_zero, gram_zero_left4] at e

private theorem normFromZero_sq_finsetBoxSum (A : ArithmeticModel) {κ : Type} [Fintype κ] {Γ : κ → Type} {inputFamily : ∀ k, SampleDomain → Γ k}
    (hX : mutuallyIndep inputFamily) {x : κ → A.M.F} (hx : ∀ k, x k ∈ ZeroEstimates.stabilizerSlice A (inputFamily k)) :
    norm2 (coneSum Finset.univ x) ^ 2 = ∑ k, norm2 (x k) ^ 2 := by
  have h0 : ∀ k, (0 : A.M.F) ∈ ZeroEstimates.stabilizerSlice A (inputFamily k) := fun k => ⟨AuxiliaryTheory.PrimeCoordinates.ImportedChain.fixedByStabilizer_zero _, Filtration2.first_moment_eq_zero2⟩
  have e := (ZeroEstimates.dist_sq_and_box_sum_of_mutually_indep A hX hx h0).1
  rw [AuxiliaryTheory.PrimeCoordinates.DigitPartitions.finsetBoxSum_eq_zero (fun _ _ => rfl)] at e
  exact e

private theorem gram_box_sums_eq_sum_of_mutually_indep (A : ArithmeticModel) {κ : Type} [Fintype κ] {Γ : κ → Type} {inputFamily : ∀ k, SampleDomain → Γ k}
    (hX : mutuallyIndep inputFamily) {x f : κ → A.M.F} (hx : ∀ k, x k ∈ ZeroEstimates.stabilizerSlice A (inputFamily k))
    (hf : ∀ k, f k ∈ ZeroEstimates.stabilizerSlice A (inputFamily k)) :
    pairing2 (coneSum Finset.univ x) (coneSum Finset.univ f) = ∑ k, pairing2 (x k) (f k) := by
  have hxf : ∀ k, x k ⊞₂ f k ∈ ZeroEstimates.stabilizerSlice A (inputFamily k) :=
    fun k => (ZeroEstimates.tangent_realization_stabilizer_slice A (inputFamily k)).box (x k) (hx k) (f k) (hf k)
  have e1 := normOf_box_sq (coneSum Finset.univ x) (coneSum Finset.univ f)
  rw [(ZeroEstimates.dist_sq_and_box_sum_of_mutually_indep A hX hx hf).2, normFromZero_sq_finsetBoxSum A hX hxf, normFromZero_sq_finsetBoxSum A hX hx, normFromZero_sq_finsetBoxSum A hX hf] at e1
  have e2 : ∀ k, norm2 (x k ⊞₂ f k) ^ 2 = norm2 (x k) ^ 2 + norm2 (f k) ^ 2 + 2 * pairing2 (x k) (f k) :=
    fun k => normOf_box_sq _ _
  simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum] at e1
  linarith

theorem gram_stacked_shifted_le_card_mul (w : ZeroEstimates.Setup2) {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {N : ℕ} [NeZero N] (F : ∀ α, StructuralData w (ZMod (Q α))) {Γ : Type} [Fintype Γ]
    {B : SampleDomain → ∀ α, ZMod (Q α)} {E : SampleDomain → Γ} {Ξ : SampleDomain → σ → ZMod N} (hU : Uniform2 (pair2 B (pair2 E Ξ)))
    (ν : Γ → σ → ℤ) {o : ℝ}
    (hFiBound : ∀ α (B₀ : SampleDomain → ZMod (Q α)) (X₀ : SampleDomain → ZMod N), Uniform2 (pair2 B₀ X₀) →
      pairing2 ((F α).Y (shift2 B₀ (lift2 X₀))) (partitionValue w.A.toEquivariantModel B₀) ≤ o) :
    pairing2 ((StructuralData.stack F).Y (fun ω α => B ω α + ((ν (E ω) α + ((Ξ ω α).val : ℤ) : ℤ) : ZMod (Q α))))
      (partitionValue w.A.toEquivariantModel B) ≤ Fintype.card σ * o := by
  classical
  set shiftedB2 : SampleDomain → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (E ω) α : ℤ) : ZMod (Q α)) with hConstantEq
  have hZeroEXiNondeg : Uniform2 (pair2 shiftedB2 (pair2 E Ξ)) :=
    Uniform2.pair_add_function_of_snd hU (fun p : Γ × (σ → ZMod N) => fun α => ((ν p.1 α : ℤ) : ZMod (Q α)))
  obtain ⟨hB0, hEXiNondeg, hZeroEXiIndep⟩ := (nondegenerate_pair_iff).1 hZeroEXiNondeg
  obtain ⟨hE, hUNondeg, hEXiIndep⟩ := (nondegenerate_pair_iff).1 hEXiNondeg
  obtain ⟨hB, -, hBi⟩ := (nondegenerate_pair_iff).1 hU
  have hBEIndep : Indep B E := hBi.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h; exact h.1)
  have hZeroEIndep : Indep shiftedB2 E := hZeroEXiIndep.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h; exact h.1)
  have hEZeroXiIndep : Indep E (pair2 shiftedB2 Ξ) := (Indep.box_assoc2 hZeroEXiIndep hEXiIndep).2
  have hZeroXiNondeg : Uniform2 (pair2 shiftedB2 Ξ) := (nondegenerate_pair_iff).2 ⟨hB0, hUNondeg, hZeroEXiIndep.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h; exact h.2)⟩
  let e : (∀ α, ZMod (Q α)) × (σ → ZMod N) ≃ ∀ α, ZMod (Q α) × ZMod N :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hZU : Uniform2 (fun ω α => ((fun α ω => (shiftedB2 ω α, Ξ ω α)) : ∀ α, SampleDomain → ZMod (Q α) × ZMod N) α ω) :=
    AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hZeroXiNondeg e
  obtain ⟨hZUCoordNondeg, hZUFamilyIndep⟩ := nondegenerate_family_iff.1 hZU
  obtain ⟨hZeroCoordNondeg, hZeroFamilyIndep⟩ := nondegenerate_family_iff.1 (show Uniform2 (fun ω α => ((fun α ω => shiftedB2 ω α) : ∀ α, SampleDomain → ZMod (Q α)) α ω)
    from hB0)
  set V : SampleDomain → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (E ω) α + ((Ξ ω α).val : ℤ) : ℤ) : ZMod (Q α)) with hVDef
  set x : σ → w.A.M.F := fun α => (F α).Y (shift2 (fun ω => shiftedB2 ω α) (lift2 (fun ω => Ξ ω α))) with hxDef
  set f : σ → w.A.M.F := fun α => partitionValue w.A.toEquivariantModel (fun ω => shiftedB2 ω α) with hF4
  have hVEqZeroAddLift : V = fun ω => shiftedB2 ω + (fun α => (((Ξ ω α).val : ℤ) : ZMod (Q α))) := by
    funext ω α
    simp only [hVDef, hConstantEq, Pi.add_apply]
    push_cast
    ring
  have hVU : Uniform2 V := by
    rw [hVEqZeroAddLift]
    exact Uniform2.toPaired (Uniform2.pair_add_function_of_snd hZeroXiNondeg (fun ξ : σ → ZMod N => fun α => (((ξ α).val : ℤ) : ZMod (Q α))))
  have hYVEqBoxSum : (StructuralData.stack F).Y V = coneSum Finset.univ x := by
    show StructuralData.lowerProfile F V = _
    unfold StructuralData.lowerProfile
    refine finsetBoxSum_congr (fun α _ => ?_)
    simp only [hxDef]
    congr 1
    funext ω
    simp only [hVDef, hConstantEq, shift2, lift2]
    push_cast
    ring
  have hZeroLiftCoordNondeg : ∀ α, Uniform2 (shift2 (fun ω => shiftedB2 ω α) (lift2 (fun ω => Ξ ω α))) := fun α =>
    Uniform2.toPaired (Uniform2.pair_add_function_of_snd (hZUCoordNondeg α) (fun ξ : ZMod N => ((ξ.val : ℤ) : ZMod (Q α))))
  have hx : ∀ α, x α ∈ ZeroEstimates.stabilizerSlice w.A (fun ω => (shiftedB2 ω α, Ξ ω α)) := fun α =>
    ⟨Invariant2.mono ((F α).fix _ (hZeroLiftCoordNondeg α)) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [shift2, lift2, h.1, h.2]), (F α).mean _ (hZeroLiftCoordNondeg α)⟩
  have hf : ∀ α, f α ∈ ZeroEstimates.stabilizerSlice w.A (fun ω => (shiftedB2 ω α, Ξ ω α)) := fun α =>
    ⟨Invariant2.mono (partitionElement_fixedByStabilizer (hZeroCoordNondeg α).1) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      exact h.1), ZetaTheory.TransferCertificate.partitionElement_firstMoment_zero _ (hZeroCoordNondeg α).1⟩
  have hZeroPartitionEqBoxSum : partitionValue w.A.toEquivariantModel shiftedB2 = coneSum Finset.univ f :=
    (ZeroEstimates.finset_box_sum_partition_eq_joint w.A hZeroFamilyIndep (fun α => (hZeroCoordNondeg α).1)).symm
  have hStackFixed2 : Invariant2 (pair2 shiftedB2 Ξ) ((StructuralData.stack F).Y V) := Invariant2.mono ((StructuralData.stack F).fix V hVU) (fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h
    simp only [hVEqZeroAddLift, h.1, h.2])
  have h1 : pairing2 ((StructuralData.stack F).Y V) (partitionValue w.A.toEquivariantModel B) + pairing2 ((StructuralData.stack F).Y V) (partitionValue w.A.toEquivariantModel E) ≤
      pairing2 ((StructuralData.stack F).Y V) (partitionValue w.A.toEquivariantModel (pair2 B E)) := by
    rw [(partitionElement_pair_of_indep hBEIndep).1]
    exact MetricCone.inner_box_left_of_compatible _ _ _
  have h2 : partitionValue w.A.toEquivariantModel (pair2 B E) = partitionValue w.A.toEquivariantModel (pair2 shiftedB2 E) := by
    refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [pair2, Prod.mk.injEq] at h ⊢
      refine ⟨?_, h.2⟩
      funext α
      have h' := congrFun h.1 α
      simp only [hConstantEq, h.2] at h'
      exact add_right_cancel h'
    · simp only [pair2, Prod.mk.injEq] at h ⊢
      refine ⟨?_, h.2⟩
      funext α
      simp only [hConstantEq, h.1, h.2]
  have h3 : pairing2 ((StructuralData.stack F).Y V) (partitionValue w.A.toEquivariantModel (pair2 shiftedB2 E)) =
      pairing2 ((StructuralData.stack F).Y V) (partitionValue w.A.toEquivariantModel shiftedB2) := by
    rw [(partitionElement_pair_of_indep hZeroEIndep).1, inner_comm, box_comm, inner_comm ((StructuralData.stack F).Y V)]
    exact DigitPartitionGeometry.gram_box_of_indep hEZeroXiIndep (polar_partitionElement hE.1) (partitionElement_fixedByStabilizer hE.1)
      (Invariant2.mono (partitionElement_fixedByStabilizer hB0.1) (fun ω ω' h => by simp only [pair2, Prod.mk.injEq] at h; exact h.1)) hStackFixed2
  have h4 : pairing2 ((StructuralData.stack F).Y V) (partitionValue w.A.toEquivariantModel E) = 0 := by
    rw [inner_comm]
    exact gram_eq_zero_of_indep_fixed2 hEZeroXiIndep (polar_partitionElement hE.1) (partitionElement_fixedByStabilizer hE.1) hStackFixed2
  have h5 : pairing2 ((StructuralData.stack F).Y V) (partitionValue w.A.toEquivariantModel shiftedB2) = ∑ α, pairing2 (x α) (f α) := by
    rw [hYVEqBoxSum, hZeroPartitionEqBoxSum]
    exact gram_box_sums_eq_sum_of_mutually_indep w.A hZUFamilyIndep hx hf
  have hGramSumLe : ∑ α, pairing2 (x α) (f α) ≤ ∑ _α : σ, o :=
    Finset.sum_le_sum fun α _ => hFiBound α (fun ω => shiftedB2 ω α) (fun ω => Ξ ω α) (hZUCoordNondeg α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hGramSumLe
  show pairing2 ((StructuralData.stack F).Y V) (partitionValue w.A.toEquivariantModel B) ≤ _
  rw [h2, h3, h4] at h1
  linarith

end ZetaTheory.MultiLevelApprox
