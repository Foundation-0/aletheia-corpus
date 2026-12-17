/- Reading edition
Shows that adding an independent uniform shift preserves nondegeneracy and bounds the
resulting distance by an explicit entropy error plus a square-root term controlled by a
Gram pairing bound.
-/

module
public import P.Zeta.A.AffineRelatedCellsPartitionDistance
public import P.Zeta.P.ProjectedPartitionSumApproximation
public import P.Zeta.P.ProductCompatibilityRescaling
public import P.ZeroEstimates.W.WeightPairingNormEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ProductCompatibleRescaling.IndependentShiftEstimate

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem independent_shift_dist_le {w : ZeroEstimates.Setup2} {S : InfiniteDepthScaling} {Q Q₂ q : ℕ} [NeZero Q] [NeZero Q₂] [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights S Q a) (J₂ : w.VanishingWeights S Q₂ a) {B : SampleDomain → ZMod Q} {X : SampleDomain → ZMod q}
    {D : SampleDomain → ZMod Q₂} (hBX : Uniform2 (pair2 B X)) (hD : Uniform2 D) (hIndepD4 : Indep D (pair2 B X))
    (hQ₂ : 4 * (Q : ℝ) ≤ S.τ * Q₂) (hcard : (Q₂ : ℝ) ≤ Real.exp S.T) (hFourQLe : 4 * (q : ℝ) ≤ Q) {o : ℝ}
    (hip : pairing2 (J.Y (shift2 B (lift2 X))) (partitionValue w.A.toEquivariantModel B) ≤ o) :
    Uniform2 (pair2 (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)) X) ∧
      dist (stabilizerProj X (J.Y (shift2 B (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B))
        (stabilizerProj X (J₂.Y (shift2 (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)) (lift2 X)) ⊞₂
          partitionValue w.A.toEquivariantModel (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)))) ≤
        (70 * S.e + 20 * entropyScale (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T) +
          Real.sqrt (2 * o + 2 * (70 * S.e + 20 * entropyScale (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T) *
            Real.sqrt (Real.log Q)) := by
  classical
  set V : SampleDomain → ZMod Q := shift2 B (lift2 X) with hVDef
  set B₂ : SampleDomain → ZMod Q₂ := fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂) with hBTwoDef
  set W : SampleDomain → ZMod Q₂ := shift2 D (lift2 V) with hCast2
  set W' : SampleDomain → ZMod Q₂ := shift2 B₂ (lift2 X) with hWPrime2
  have hB : Uniform2 B := ((nondegenerate_pair_iff).1 hBX).1
  have hX : Uniform2 X := ((nondegenerate_pair_iff).1 hBX).2.1
  have hIndepBX : Indep B X := ((nondegenerate_pair_iff).1 hBX).2.2
  have hV : Uniform2 V := Uniform2.toPaired (Uniform2.pair_add_function_of_snd hBX (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q)))
  have hPairFactor : determinedBy V (pair2 B X) := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    simp only [hVDef, shift2, lift2, h.1, h.2]
  have hIndepDV : Indep D V := hIndepD4.mono (fun _ _ h => h) hPairFactor
  have hIndepDLift : Indep D (lift2 V) := hIndepD4.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [lift2, hPairFactor ω ω' h])
  have hW : Uniform2 W := Uniform2.toPaired (Uniform2.pair_add_function_of_snd ((nondegenerate_pair_iff).2 ⟨hD, hV, hIndepDV⟩)
    (fun v : ZMod Q => (((v.val : ℤ)) : ZMod Q₂)))
  have hNondegTriple : Uniform2 (pair2 D (pair2 B X)) := (nondegenerate_pair_iff).2 ⟨hD, hBX, hIndepD4⟩
  have hNondegTriple2 : Uniform2 (pair2 B₂ (pair2 B X)) :=
    Uniform2.pair_add_function_of_snd hNondegTriple (fun pair : ZMod Q × ZMod q => (((pair.1.val : ℕ)) : ZMod Q₂))
  have hB₂ : Uniform2 B₂ := ((nondegenerate_pair_iff).1 hNondegTriple2).1
  have hNondegB2X : Uniform2 (pair2 B₂ X) := (nondegenerate_pair_iff).2 ⟨hB₂, hX,
    ((nondegenerate_pair_iff).1 hNondegTriple2).2.2.mono (fun _ _ h => h) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; exact h.2)⟩
  have hW' : Uniform2 W' := Uniform2.toPaired (Uniform2.pair_add_function_of_snd hNondegB2X (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q₂)))
  have hτ := S.tauPos
  have he := S.tPowInvPos
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQTwoPos : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have hQPos3 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hunit : dist (J₂.Y W ⊞₂ partitionValue w.A.toEquivariantModel D) (J.Y V ⊞₂ partitionValue w.A.toEquivariantModel D) ≤ 50 * S.e := by
    refine ZetaTheory.SelectedCoordinatePairs.dist_partition_sums_of_affine_relation w J₂ J (degreeVec := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      hD.1 (by simpa [ZMod.card] using hcard) hV hIndepDV.symm (fun d : ZMod Q₂ => ((d.val : ℕ) : ℤ)) hW ?_
    have hWrap := shift_wraparound_prob_le (X := D) (V := lift2 V) hD hIndepDLift (m := Q) (fun ω => by
      have h1 : ((V ω).val : ℝ) < Q := by exact_mod_cast ZMod.val_lt (V ω)
      simp only [lift2]
      rw [abs_of_nonneg (by positivity)]
      push_cast
      exact h1.le)
    have hle : (Q : ℝ) / Q₂ ≤ S.τ / 4 := by
      rw [div_le_div_iff₀ hQTwoPos (by norm_num)]
      linarith
    refine le_trans (le_of_eq ?_) (hWrap.trans hle)
    simp [lift2, W]
  have hDistLe : dist (J₂.Y W) (J₂.Y W') ≤ 20 * S.e + 20 * entropyScale (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T := by
    refine Setup2.VanishingWeights.dist_le_of_disagreement w J₂ J₂ hW hW' ?_ ?_
    · rw [div_le_iff₀ hQPos]; linarith
    · have hIndepLift : Indep B (lift2 X) := hIndepBX.mono (fun _ _ h => h) (fun ω ω' h => by simp only [lift2, h])
      have hWrap := shift_wraparound_prob_le (X := B) (V := lift2 X) hB hIndepLift (m := q) (fun ω => by
        have h1 : ((X ω).val : ℝ) < q := by exact_mod_cast ZMod.val_lt (X ω)
        simp only [lift2]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
      refine le_trans ?_ hWrap
      unfold prob
      refine measureReal_mono (fun ω hω => ?_)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro hEq
      apply hω
      have hne' : (((shift2 B (lift2 X) ω).val : ℤ)) = ((B ω).val : ℤ) + ((X ω).val : ℤ) := hEq
      have hWEq : W ω = W' ω := by
        show D ω + ((((shift2 B (lift2 X)) ω).val : ℤ) : ZMod Q₂) =
          (D ω + (((B ω).val : ℕ) : ZMod Q₂)) + (((X ω).val : ℤ) : ZMod Q₂)
        rw [hne']
        push_cast
        ring
      show (((W ω).val : ℤ)) = ((W' ω).val : ℤ)
      rw [hWEq]
  have hDistSum : dist (J₂.Y W ⊞₂ partitionValue w.A.toEquivariantModel D) (J₂.Y W' ⊞₂ partitionValue w.A.toEquivariantModel D) ≤
      20 * S.e + 20 * entropyScale (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T :=
    by
      refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact hDistLe
  have hd : dist (J.Y V ⊞₂ partitionValue w.A.toEquivariantModel D) (J₂.Y W' ⊞₂ partitionValue w.A.toEquivariantModel D) ≤
      70 * S.e + 20 * entropyScale (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T := by
    have := dist_triangle (J.Y V ⊞₂ partitionValue w.A.toEquivariantModel D) (J₂.Y W ⊞₂ partitionValue w.A.toEquivariantModel D)
      (J₂.Y W' ⊞₂ partitionValue w.A.toEquivariantModel D)
    rw [dist_comm] at hunit
    linarith
  have hXD : Uniform2 (pair2 X D) := (nondegenerate_pair_iff).2 ⟨hX, hD,
    (hIndepD4.mono (fun _ _ h => h) (fun ω ω' h => by simp only [Prod.mk.injEq] at h; exact h.2)).symm⟩
  have hIndepPair14 : Indep B (pair2 D X) := (Indep.box_assoc2 hIndepD4 hIndepBX).2
  have hIndepBXD : Indep B (pair2 X D) := hIndepPair14.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
  have hU : Uniform2 fun ω => (B ω, X ω, D ω) := (nondegenerate_pair_iff).2 ⟨hB, hXD, hIndepBXD⟩
  have hFixedV : Invariant2 (pair2 B X) (J.Y V) := Invariant2.mono (J.fix V hV) hPairFactor
  have hFixedW : Invariant2 (pair2 B₂ X) (J₂.Y W') := Invariant2.mono (J₂.fix W' hW') (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [W', shift2, lift2, h.1, h.2])
  have hTransport := ZetaTheory.SelectedCoordinatePairs.dist_projected_partition_sum_le w.A hU (fun b : ZMod Q => (((b.val : ℕ)) : ZMod Q₂))
    (J.mean V hV) hFixedV (J₂.mean W' hW') hFixedW hd hip
  have hEntropyB : H B = Real.log Q := by rw [Uniform2.H hB, ZMod.card]
  rw [hEntropyB] at hTransport
  exact ⟨hNondegB2X, hTransport.2.1⟩

end ZetaTheory.ProductCompatibleRescaling.IndependentShiftEstimate
