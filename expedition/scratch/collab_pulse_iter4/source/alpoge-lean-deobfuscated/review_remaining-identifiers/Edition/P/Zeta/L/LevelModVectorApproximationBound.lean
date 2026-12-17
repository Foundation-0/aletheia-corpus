/- Reading edition
Derives coordinate-wise nondegeneracy and mutual independence for paired maps and states a
multi-level approximation theorem for vanishing-weight families evaluated on integer grid
lifts over level-indexed modular vectors.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.A.AffineRelatedCellsPartitionDistance
public import P.ZeroEstimates.I.IndependentBoxSumIdentities
public import P.ZeroEstimates.S.SupportedDegreeZeroSplitting
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
public import P.PrimeCoordinates.S.ScaleBoundsAndFiniteDescentPart2
public import P.PrimeCoordinates.M.ModularDigitCouplingsAndShears

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ShiftEstimates3

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.Filter

private theorem nondegenerate_indep_coordinate_pairs {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : SampleDomain → ∀ α, Γ α} {X : SampleDomain → ∀ α, Δ α} (h : Uniform2 (pair2 A X)) :
    (∀ α, Uniform2 fun o => (A o α, X o α)) ∧ mutuallyIndep fun α o => (A o α, X o α) := by
  have hu : Uniform2 (fun o (α : σ) => (A o α, X o α)) :=
    Uniform2.comp h (f := fun p α => (p.1 α, p.2 α))
      (uniform_fibers_equiv
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  exact nondegenerate_family_iff.1 hu

theorem levelMod_vanishingWeights_bound {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (CoordIndex2 κ m → ℤ)}
    {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : CoordIndex2 κ m → ℕ → ℝ → ℝ≥0}
    (J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (a α)) {Q₂ : CoordIndex2 κ m → ℕ} [∀ α, NeZero (Q₂ α)]
    (J₂ : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q₂ α) (a α)) (hRPowLeQ : ∀ α : CoordIndex2 κ m, 4 * (Q α.2 : ℝ) ≤ sc.τ * Q₂ α)
    (hcard : ∀ α : CoordIndex2 κ m, (Q₂ α : ℝ) ≤ Real.exp sc.T) {radius9 t : ℝ}
    (hAbsShiftLe : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) (ht : ∀ i, radius9 / Q i ≤ t) (hTLeQuarter : t ≤ 1 / 4)
    (B' : SampleDomain → ResidueBox (κ := κ) Q) (X : SampleDomain → weightedSimplex 𝓔 N) (D : SampleDomain → ∀ α : CoordIndex2 κ m, ZMod (Q₂ α))
    (hU : Uniform2 (pair2 D (pair2 B' X))) :
    dist ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => shiftModVector 1 (B' o) (X o)) ⊞₂ partitionValue w.A.toEquivariantModel D)
      ((StructuralData.stack fun α => (J₂ α).toRationalApproximantFamily.toStructuralData).Y (fun o α => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
          ((gridLiftInt 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α))) ⊞₂ partitionValue w.A.toEquivariantModel D) ≤
      √(Fintype.card (CoordIndex2 κ m) : ℝ) * (50 * sc.e) +
        Fintype.card (CoordIndex2 κ m) * (20 * sc.e + 20 * entropyScale (2 * t + 2 * sc.τ) sc.T) := by
  classical
  set M : ℝ := (Fintype.card (CoordIndex2 κ m) : ℝ) with hM
  obtain ⟨hD, hBX, hIndepDBX⟩ := (nondegenerate_pair_iff (E := D) (E' := pair2 B' X)).1 hU
  obtain ⟨hB', hX, hB'X⟩ := (nondegenerate_pair_iff (E := B') (E' := X)).1 hBX
  set V : SampleDomain → ResidueBox (κ := κ) Q := fun o => shiftModVector 1 (B' o) (X o) with hV
  have hVNondeg : Uniform2 V := TransferCertificate.nondegenerate_comp_balanced shiftModVector_balanced _ hBX
  have hVDeterminedByBX : determinedBy V (pair2 B' X) := fun o o' h => by
    have h1 : B' o = B' o' := congrArg Prod.fst h
    have h2 : X o = X o' := congrArg Prod.snd h
    show shiftModVector 1 (B' o) (X o) = shiftModVector 1 (B' o') (X o')
    rw [h1, h2]
  have hIndepVD : Indep V D := hIndepDBX.symm.mono hVDeterminedByBX (Locality.factors_through_self D)
  have hDVNondeg : Uniform2 (pair2 D V) := nondegenerate_pair_iff.2 ⟨hD, hVNondeg, hIndepVD.symm⟩
  obtain ⟨hcu, hci⟩ := nondegenerate_indep_coordinate_pairs hDVNondeg
  have hDs := (nondegenerate_family_iff (E := fun α o => D o α)).1 hD
  have hVs := (nondegenerate_family_iff (E := fun α o => V o α)).1 hVNondeg
  have hFamilyNondeg := (nondegenerate_family_iff (E := fun α o => B' o α)).1 hB'
  have hF : partitionValue w.A.toEquivariantModel D = coneSum Finset.univ fun α => partitionValue w.A.toEquivariantModel fun o => D o α :=
    (finset_box_sum_partition_eq_joint w.A hDs.2 fun α => (hDs.1 α).1).symm
  set W : ∀ α : CoordIndex2 κ m, SampleDomain → ZMod (Q₂ α) := fun α => shift2 (fun o => D o α) (lift2 fun o => V o α) with hW
  have hDiv : ∀ α : CoordIndex2 κ m, Indep (fun o => D o α) (lift2 fun o => V o α) := fun α =>
    ((nondegenerate_pair_iff (E := fun o => D o α) (E' := fun o => V o α)).1 (hcu α)).2.2.mono
      (fun o o' h => h) (fun o o' h => by simp only [lift2, h])
  have hWNondeg : ∀ α, Uniform2 (W α) := fun α => AuxiliaryTheory.PrimeCoordinates.ImportedChain.nondegenerate_shift_of_indep (hDs.1 α) (hDiv α)
  set W₂ : ∀ α : CoordIndex2 κ m, SampleDomain → ZMod (Q₂ α) := fun α o => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
    ((gridLiftInt 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α)) with hW₂
  have hNondegWTwo : ∀ α, Uniform2 (W₂ α) := fun α => by
    have hi : Indep (fun o => D o α) (fun o => ((B' o α).val : ℤ) + gridLiftInt 𝓔 N (X o) α) :=
      hIndepDBX.mono (fun o o' h => by simp only [h]) (fun o o' h => by
        have h1 : B' o = B' o' := congrArg Prod.fst h
        have h2 : X o = X o' := congrArg Prod.snd h
        simp only [h1, h2])
    have h := AuxiliaryTheory.PrimeCoordinates.ImportedChain.nondegenerate_shift_of_indep (hDs.1 α) hi
    convert h using 1
    funext o
    simp only [hW₂, shift2]
    push_cast
    ring
  set x : CoordIndex2 κ m → w.A.M.F := fun α => (J α).Y fun o => V o α with hx
  set y : CoordIndex2 κ m → w.A.M.F := fun α => (J₂ α).Y (W α) with hy
  set z : CoordIndex2 κ m → w.A.M.F := fun α => (J₂ α).Y (W₂ α) with hz
  set fieldFamily : CoordIndex2 κ m → w.A.M.F := fun α => partitionValue w.A.toEquivariantModel fun o => D o α with hFSpec
  have hgoal : dist ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => shiftModVector 1 (B' o) (X o)) ⊞₂
        partitionValue w.A.toEquivariantModel D)
      ((StructuralData.stack fun α => (J₂ α).toRationalApproximantFamily.toStructuralData).Y (fun o α => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
          ((gridLiftInt 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α))) ⊞₂ partitionValue w.A.toEquivariantModel D) =
      dist (coneSum Finset.univ x ⊞₂ coneSum Finset.univ fieldFamily) (coneSum Finset.univ z ⊞₂ coneSum Finset.univ fieldFamily) := by
    rw [hF]; rfl
  rw [hgoal]
  set pairedDV : ∀ α : CoordIndex2 κ m, SampleDomain → ZMod (Q₂ α) × ZMod (Q α.2) := fun α o => (D o α, V o α) with hXsAux
  have hmem : ∀ α, x α ∈ stabilizerSlice w.A (pairedDV α) ∧ y α ∈ stabilizerSlice w.A (pairedDV α) ∧
      fieldFamily α ∈ stabilizerSlice w.A (pairedDV α) := by
    intro α
    refine ⟨⟨((J α).fix _ (hVs.1 α)).mono fun o o' h => congrArg Prod.snd h, (J α).mean _ (hVs.1 α)⟩,
      ⟨((J₂ α).fix _ (hWNondeg α)).mono fun o o' h => ?_, (J₂ α).mean _ (hWNondeg α)⟩,
      ⟨(partitionElement_fixedByStabilizer (hDs.1 α).1).mono fun o o' h => congrArg Prod.fst h, ?_⟩⟩
    · have h1 : D o α = D o' α := congrArg Prod.fst h
      have h2 : V o α = V o' α := congrArg Prod.snd h
      simp only [hW, shift2, lift2, h1, h2]
    · simpa using StructuralData.scaledPartition_mean_zero (w := w) (1 : ℝ≥0) _ (hDs.1 α)
  have hxf : ∀ α, x α ⊞₂ fieldFamily α ∈ stabilizerSlice w.A (pairedDV α) := fun α =>
    ⟨AuxiliaryTheory.PrimeCoordinates.TowerApproximation.fixed_box (hmem α).1.1 (hmem α).2.2.1, by
      rw [Filtration2.degree_box, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hyf : ∀ α, y α ⊞₂ fieldFamily α ∈ stabilizerSlice w.A (pairedDV α) := fun α =>
    ⟨AuxiliaryTheory.PrimeCoordinates.TowerApproximation.fixed_box (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [Filtration2.degree_box, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  have hxy := (dist_sq_and_box_sum_of_mutually_indep w.A hci hxf hyf).1
  rw [← (dist_sq_and_box_sum_of_mutually_indep w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    ← (dist_sq_and_box_sum_of_mutually_indep w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2] at hxy
  have hA : ∀ α, dist (y α ⊞₂ fieldFamily α) (x α ⊞₂ fieldFamily α) ≤ 50 * sc.e := fun α => by
    have hVDCoordIndep : Indep (fun o => V o α) (fun o => D o α) :=
      ((nondegenerate_pair_iff (E := fun o => D o α) (E' := fun o => V o α)).1 (hcu α)).2.2.symm
    have hQ2Pos : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    have hCardZModLeExp : (Fintype.card (ZMod (Q₂ α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]; exact hcard α
    refine ZetaTheory.SelectedCoordinatePairs.dist_partition_sums_of_affine_relation w (J₂ α) (J α) (degreeVec := 1) le_rfl (fun P _ => Nat.coprime_one_left P)
      (hDs.1 α).1 hCardZModLeExp (hVs.1 α) hVDCoordIndep (fun d => ((d.val : ℕ) : ℤ)) (hWNondeg α) ?_
    have hWraparoundProbLe := shift_wraparound_prob_le (X := fun o => D o α) (V := lift2 fun o => V o α) (hDs.1 α) (hDiv α) (m := Q α.2)
      (fun o => by
        have h1 : ((V o α).val : ℝ) < Q α.2 := by exact_mod_cast ZMod.val_lt (V o α)
        simp only [lift2]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
    have hle : (Q α.2 : ℝ) / Q₂ α ≤ sc.τ / 4 := by
      rw [div_le_div_iff₀ hQ2Pos (by norm_num)]
      linarith [hRPowLeQ α]
    refine le_trans (le_of_eq ?_) (hWraparoundProbLe.trans hle)
    simp [lift2, W]
  have hB : ∀ α, dist (y α) (z α) ≤ 20 * sc.e + 20 * entropyScale (2 * t + 2 * sc.τ) sc.T := fun α => by
    refine ZeroEstimates.Setup2.VanishingWeights.dist_le_of_disagreement w (J₂ α) (J₂ α) (hWNondeg α) (hNondegWTwo α) hTLeQuarter ?_
    have hIndepBImage : Indep (fun o => B' o α) (fun o => gridLiftInt 𝓔 N (X o) α) :=
      hB'X.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
    have hWraparoundProbLe := AuxiliaryTheory.PrimeCoordinates.FiniteProbability.shift_wraparound_prob_le (X := fun o => B' o α) (V := fun o => gridLiftInt 𝓔 N (X o) α) (hFamilyNondeg.1 α) hIndepBImage
      (b := radius9) (fun o => hAbsShiftLe (X o) α)
    refine le_trans ?_ (hWraparoundProbLe.trans (ht α.2))
    unfold prob
    refine measureReal_mono (fun o ho => ?_)
    simp only [Set.mem_ofPred_eq] at ho ⊢
    intro hContra
    apply ho
    have hV' : ((V o α).val : ℤ) = ((B' o α).val : ℤ) + gridLiftInt 𝓔 N (X o) α := by
      have : V o α = B' o α + ((gridLiftInt 𝓔 N (X o) α : ℤ) : ZMod (Q α.2)) := by
        simp [hV, shiftModVector]
      rw [this]; exact hContra
    have hWEqWTwo : W α o = W₂ α o := by
      simp only [hW, hW₂, shift2, lift2]
      rw [hV']
      push_cast
      ring
    simp only [lift2, hWEqWTwo]
  have hb₁ : 0 ≤ 50 * sc.e := by have := sc.tPowInvPos; positivity
  have hDistXYLe : dist (coneSum Finset.univ x ⊞₂ coneSum Finset.univ fieldFamily) (coneSum Finset.univ y ⊞₂ coneSum Finset.univ fieldFamily) ≤
      √M * (50 * sc.e) := by
    have hsq : dist (coneSum Finset.univ x ⊞₂ coneSum Finset.univ fieldFamily) (coneSum Finset.univ y ⊞₂ coneSum Finset.univ fieldFamily) ^ 2 ≤
        (√M * (50 * sc.e)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hxy]
      calc ∑ α, dist (x α ⊞₂ fieldFamily α) (y α ⊞₂ fieldFamily α) ^ 2 ≤ ∑ _α : CoordIndex2 κ m, (50 * sc.e) ^ 2 :=
            Finset.sum_le_sum fun α _ => by
              refine pow_le_pow_left₀ dist_nonneg ?_ 2
              rw [dist_comm]
              exact hA α
        _ = M * (50 * sc.e) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have hDistYZLe : dist (coneSum Finset.univ y ⊞₂ coneSum Finset.univ fieldFamily) (coneSum Finset.univ z ⊞₂ coneSum Finset.univ fieldFamily) ≤
      M * (20 * sc.e + 20 * entropyScale (2 * t + 2 * sc.τ) sc.T) := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_finset_box_sum_le_sum_dist _ _ _).trans ?_
    calc ∑ α, dist (y α) (z α) ≤ ∑ _α : CoordIndex2 κ m, (20 * sc.e + 20 * entropyScale (2 * t + 2 * sc.τ) sc.T) :=
          Finset.sum_le_sum fun α _ => hB α
      _ = M * (20 * sc.e + 20 * entropyScale (2 * t + 2 * sc.τ) sc.T) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc dist (coneSum Finset.univ x ⊞₂ coneSum Finset.univ fieldFamily) (coneSum Finset.univ z ⊞₂ coneSum Finset.univ fieldFamily)
      ≤ dist (coneSum Finset.univ x ⊞₂ coneSum Finset.univ fieldFamily) (coneSum Finset.univ y ⊞₂ coneSum Finset.univ fieldFamily) +
        dist (coneSum Finset.univ y ⊞₂ coneSum Finset.univ fieldFamily) (coneSum Finset.univ z ⊞₂ coneSum Finset.univ fieldFamily) :=
        dist_triangle _ _ _
    _ ≤ √M * (50 * sc.e) + M * (20 * sc.e + 20 * entropyScale (2 * t + 2 * sc.τ) sc.T) := add_le_add hDistXYLe hDistYZLe

end ZetaTheory.ShiftEstimates3
