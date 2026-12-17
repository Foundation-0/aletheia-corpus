/- Reading edition
Verifies that adjacent mixed gathering sums are good combined points and combines their
stepwise distance bounds to obtain an endpoint estimate of nβ/T.
-/

module

public import P.Zeta.C.ChainGatheringInterpolation
public import P.Zeta.O.OrderedFinsetBoxSumEnumeration
public import P.Zeta.G.GoodCombinedPointZeroExtension
public import P.Zeta.R.RecursiveChainDigitRemapping

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold.RenamingApprox
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.SmallDigitFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem weight_zero_eq_zero {g : ExtendedGridPoint} {n R : ℕ} {component2 : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ} (C : RectangleRefinementChain g n R component2 ϑ) :
    C.weight3 0 = 0 := by
  funext τ k μ
  show (C.S 0 τ).toBoundedStep k μ = 0
  unfold RectangleRepresentation.toBoundedStep
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [C.hGaugeCondition2 τ i, if_neg (by omega)]

theorem gather_coord_reduce_congr_modulus {w : Setup2 L} {sc : InfiniteDepthScaling} {depth6 : ℕ} {B : ℝ} (ℛ : RealizationSystem w sc depth6 B) (a : GaloisWeightFamily L)
    {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (y : SampleDomain → 𝓞 L) :
    ℛ.evalOrZero a q (fun o => coordReduce (w.galoisConjugateBasis 1) q (y o)) = ℛ.evalOrZero a q' (fun o => coordReduce (w.galoisConjugateBasis 1) q' (y o)) := by
  subst hq
  rfl

theorem lift_coord_reduce_congr_modulus {w : Setup2 L} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (t : 𝓞 L) :
    lift2 (w.galoisConjugateBasis 1) (coordReduce (w.galoisConjugateBasis 1) q t) = lift2 (w.galoisConjugateBasis 1) (coordReduce (w.galoisConjugateBasis 1) q' t) := by
  subst hq
  rfl

theorem nondegenerate_reduce_of_modulus_eq {w : Setup2 L} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (y : SampleDomain → 𝓞 L)
    (hu : Uniform2 fun o => coordReduce (w.galoisConjugateBasis 1) q' (y o)) : Uniform2 fun o => coordReduce (w.galoisConjugateBasis 1) q (y o) := by
  subst hq
  exact hu

theorem lift_reduce_small_eq_self {w : Setup2 L} (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (top : SampleDomain → 𝓞 L) {k : ℕ} (hk : k < G.n) :
    (fun o => lift2 (w.galoisConjugateBasis 1) (coordReduce (w.galoisConjugateBasis 1) (G.stepModulus k) (G.small top k o))) = G.small top k := by
  funext o
  obtain ⟨d, hd⟩ : ∃ d, G.n - k = d + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : G.n - (d + 1) = k := by omega
  simp only [ChainGluingData.small, hd, ChainGluingData.descendFromTop]
  rw [lift_coord_reduce_congr_modulus (w := w) (show G.stepModulus k = G.stepModulus (G.n - (d + 1)) by rw [hk']), coordReduce_integerLift]

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {depth6 : ℕ} {B : ℝ}

theorem mixed_gather_congr_family (ℛ : RealizationSystem w sc depth6 B) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (a : ℕ → GaloisWeightFamily L) (moduli2 : ℕ → ℕ)
    [∀ j, NeZero (moduli2 j)] {v v' : ℕ → SampleDomain → 𝓞 L} (hWitness : ∀ j < G.n, v j = v' j) (h : ℕ) :
    mixedGatherSum ℛ G a moduli2 v h = mixedGatherSum ℛ G a moduli2 v' h := by
  unfold mixedGatherSum coneSum
  refine congrArg (List.foldr _ _) (List.map_congr_left fun j hj => ?_)
  rw [hWitness j (Finset.mem_range.mp (Finset.mem_toList.mp hj))]

theorem good_combined_point_mixed_gather (ℛ : RealizationSystem w sc depth6 B) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) {c : ℕ} {g : ExtendedGridPoint} {p₀ : Place2 L}
    {component2 : ℕ → (L ≃ₐ[ℚ] L)} {m : ℕ} {ϑ : ℝ} (C : RectangleRefinementChain g m G.n component2 ϑ) (hm1 : 1 ≤ m) (hmn : m ≤ sc.n)
    (hF : GluingChainConditions w G c (InfiniteDepthScaling.depth sc m) g p₀ component2) (hT : ∀ r ≤ G.n, ShiftChainCondition w sc depth6 B m (C.weight3 r))
    (moduli2 : ℕ → ℕ) [∀ j, NeZero (moduli2 j)] (v : ℕ → SampleDomain → 𝓞 L)
    (hA : ∀ j < G.n, IsAdmissibleExtension w sc m (G.stepModulus j) ∧ IsAdmissibleExtension w sc m (moduli2 j))
    (hU : ∀ j < G.n, Uniform2 fun o => coordReduce (w.galoisConjugateBasis 1) (moduli2 j) (v j o))
    (hiv : ∀ j < G.n, (fun o => lift2 (w.galoisConjugateBasis 1) (coordReduce (w.galoisConjugateBasis 1) (moduli2 j) (v j o))) = v j)
    {k h : ℕ} (hk : k < G.n) (h1 : k ≤ h) (h2 : h ≤ k + 1) :
    w.IsGoodCombinedPoint (InfiniteDepthScaling.depth sc m) (splitWeightProfile G C k) (G.replaceFamily v k (G.replacePrefix v h k))
      (mixedGatherSum ℛ G C.weight3 moduli2 v h) := by
  obtain ⟨σ, hσ⟩ := FinsetEnumeration.exists_fin_enumeration_toList (Finset.range G.n)
  have hSigmaLtN : ∀ i, σ i < G.n := fun i => Finset.mem_range.1 (FinsetEnumeration.mem_of_enumeration hσ i)
  let q : Fin (Finset.range G.n).card → ℕ := fun i => if σ i < h then G.stepModulus (σ i) else moduli2 (σ i)
  haveI hQNonneg2 : ∀ i, NeZero (q i) := fun i => by
    show NeZero (ite _ _ _)
    split <;> infer_instance
  let X : ∀ i, SampleDomain → ResidueVector w.D (q i) := fun i o => coordReduce (w.galoisConjugateBasis 1) (q i) (G.replacePrefix v h (σ i) o)
  have hLiftEq : ∀ i, (fun o => lift2 (w.galoisConjugateBasis 1) (X i o)) = G.replacePrefix v h (σ i) := by
    intro i
    funext o
    show lift2 (w.galoisConjugateBasis 1) (coordReduce (w.galoisConjugateBasis 1) (q i) (G.replacePrefix v h (σ i) o)) = _
    by_cases hi : σ i < h
    · rw [lift_coord_reduce_congr_modulus (show q i = G.stepModulus (σ i) from if_pos hi)]
      simp only [ChainGluingData.replacePrefix, if_pos hi, coordReduce_integerLift]
    · rw [lift_coord_reduce_congr_modulus (show q i = moduli2 (σ i) from if_neg hi)]
      simp only [ChainGluingData.replacePrefix, if_neg hi]
      exact congrFun (hiv _ (hSigmaLtN i)) o
  have hunif : ∀ i, Uniform2 (X i) := by
    intro i
    show Uniform2 fun o => coordReduce (w.galoisConjugateBasis 1) (q i) (G.replacePrefix v h (σ i) o)
    by_cases hi : σ i < h
    · refine nondegenerate_reduce_of_modulus_eq (show q i = G.stepModulus (σ i) from if_pos hi) _ ?_
      have e : (fun o => coordReduce (w.galoisConjugateBasis 1) (G.stepModulus (σ i)) (G.replacePrefix v h (σ i) o)) = G.X (σ i) := by
        funext o
        simp only [ChainGluingData.replacePrefix, if_pos hi, coordReduce_integerLift]
      rw [e]
      exact G.coordinate_nondegenerate (hSigmaLtN i)
    · refine nondegenerate_reduce_of_modulus_eq (show q i = moduli2 (σ i) from if_neg hi) _ ?_
      simp only [ChainGluingData.replacePrefix, if_neg hi]
      exact hU _ (hSigmaLtN i)
  have hadm : ∀ i, IsAdmissibleExtension w sc m (q i) := fun i => by
    show IsAdmissibleExtension w sc m (ite _ _ _)
    split
    · exact (hA _ (hSigmaLtN i)).1
    · exact (hA _ (hSigmaLtN i)).2
  have hcard : (Fintype.card (Fin (Finset.range G.n).card) : ℝ) ≤ sc.T := by
    rw [Fintype.card_fin, Finset.card_range]
    have hD : (1 : ℝ) ≤ Fintype.card w.D := by
      haveI := (w.galoisConjugateBasis 1).index_nonempty
      exact_mod_cast Fintype.card_pos
    have h0 : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T := hF.card_le
    have hNNonneg : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith
  have key := ℛ.hApproximation8 m (fun i => C.weight3 (G.n - σ i)) q X (fun _ => 1) hcard
    (fun i => hT _ (Nat.sub_le _ _)) hadm hunif (fun _ => le_rfl)
  have hGatherSumEq : (coneSum Finset.univ fun i => (1 : ℝ≥0) • ℛ.evalOrZero (C.weight3 (G.n - σ i)) (q i) (X i)) =
      mixedGatherSum ℛ G C.weight3 moduli2 v h := by
    show _ = coneSum (Finset.range G.n) fun j => if j < h then ℛ.evalOrZero (C.weight3 (G.n - j)) (G.stepModulus j) (G.X j)
      else ℛ.evalOrZero (C.weight3 (G.n - j)) (moduli2 j) fun o => coordReduce (w.galoisConjugateBasis 1) (moduli2 j) (v j o)
    rw [FinsetEnumeration.box_sum_eq_of_enumeration hσ]
    congr 1
    funext i
    simp only [one_smul, Function.comp]
    show ℛ.evalOrZero (C.weight3 (G.n - σ i)) (q i) (fun o => coordReduce (w.galoisConjugateBasis 1) (q i) (G.replacePrefix v h (σ i) o)) = _
    by_cases hi : σ i < h
    · rw [if_pos hi, gather_coord_reduce_congr_modulus ℛ _ (show q i = G.stepModulus (σ i) from if_pos hi)]
      congr 1
      funext o
      simp only [ChainGluingData.replacePrefix, if_pos hi, coordReduce_integerLift]
    · rw [if_neg hi, gather_coord_reduce_congr_modulus ℛ _ (show q i = moduli2 (σ i) from if_neg hi)]
      congr 1
      funext o
      simp only [ChainGluingData.replacePrefix, if_neg hi]
  rw [← hGatherSumEq]
  refine GoodCombinedPointExtension.good_combined_point_zero_extend (fun i => G.digitIndex k hk (σ i)) ?_ ?_ ?_ ?_ ?_ key
  · intro i j hij
    exact FinsetEnumeration.injective_of_enumeration hσ (G.digitIndex_injective_iff hk (hSigmaLtN i).le (hSigmaLtN j).le hij)
  · intro i τ
    show C.weight3 (G.n - G.insertIndex k (G.digitIndex k hk (σ i))) τ = (1 : ℝ≥0) • C.weight3 (G.n - σ i) τ
    rw [G.slotIndex_digitIndex hk (hSigmaLtN i).le, one_smul]
  · intro α hα τ
    show C.weight3 (G.n - G.insertIndex k α) τ = 0
    by_cases hlt : G.insertIndex k α < G.n
    · exfalso
      obtain ⟨i, hi⟩ := FinsetEnumeration.exists_preimage_of_enumeration hσ (Finset.mem_range.2 hlt)
      exact hα i (by rw [hi, G.digitIndex_slotIndex hk α hlt])
    · rw [show G.n - G.insertIndex k α = 0 by omega, weight_zero_eq_zero]
      rfl
  · intro p
    rw [InfiniteDepthScaling.depth_n_of_bounds hm1 hmn]
    exact (C.S _ _).toBoundedStep_isBounded fun i => C.stage_identity _ _ i
  · intro i
    rw [G.replacePrefix_insertIndex v hk h1 h2 (hSigmaLtN i).le]
    exact (hLiftEq i).symm

theorem mixed_gather_endpoint_dist_le (ℛ : RealizationSystem w sc depth6 B) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) {c : ℕ} {g : ExtendedGridPoint} {p₀ : Place2 L}
    {cp : PermutingSymmetry w.toExt} (S : ImportedHeightTransferSite w.toLocalExpansionData cp p₀) {component2 : ℕ → (L ≃ₐ[ℚ] L)} {m : ℕ} {ϑ : ℝ}
    (C : RectangleRefinementChain g m G.n component2 ϑ) (hm1 : 1 ≤ m) (hmn : m ≤ sc.n) (hF : GluingChainConditions w G c (InfiniteDepthScaling.depth sc m) g p₀ component2)
    (hT : ∀ r ≤ G.n, ShiftChainCondition w sc depth6 B m (C.weight3 r)) (moduli2 : ℕ → ℕ) [∀ j, NeZero (moduli2 j)] (v : ℕ → SampleDomain → 𝓞 L)
    (hA : ∀ j < G.n, IsAdmissibleExtension w sc m (G.stepModulus j) ∧ IsAdmissibleExtension w sc m (moduli2 j))
    (hU : ∀ j < G.n, Uniform2 fun o => coordReduce (w.galoisConjugateBasis 1) (moduli2 j) (v j o))
    (hiv : ∀ j < G.n, (fun o => lift2 (w.galoisConjugateBasis 1) (coordReduce (w.galoisConjugateBasis 1) (moduli2 j) (v j o))) = v j)
    (hStageComparison : ∀ k < G.n, ∀ x x' : w.W.M.F,
      w.IsGoodCombinedPoint (InfiniteDepthScaling.depth sc m) (splitWeightProfile G C k) (G.replaceFamily v k (w.galoisIntegerLift 1 (G.X k))) x →
      w.IsGoodCombinedPoint (InfiniteDepthScaling.depth sc m) (splitWeightProfile G C k) (G.replaceFamily v k (v k)) x' →
      dist (S.nu2 (g.β.toNNReal • x')) (S.nu2 (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist (S.nu2 (g.β.toNNReal • mixedGatherSum ℛ G C.weight3 moduli2 v 0)) (S.nu2 (g.β.toNNReal • mixedGatherSum ℛ G C.weight3 moduli2 v G.n)) ≤
      G.n * g.β / sc.T := by
  rw [mul_div_assoc]
  refine mixed_gather_dist_le_of_step_bound S g.β.toNNReal ℛ G C.weight3 moduli2 v (g.β / sc.T) fun k hk => ?_
  have hx := good_combined_point_mixed_gather ℛ G C hm1 hmn hF hT moduli2 v hA hU hiv hk (Nat.le_succ k) le_rfl
  have hx' := good_combined_point_mixed_gather ℛ G C hm1 hmn hF hT moduli2 v hA hU hiv hk le_rfl (Nat.le_succ k)
  have e1 : G.replacePrefix v (k + 1) k = w.galoisIntegerLift 1 (G.X k) := by
    simp only [ChainGluingData.replacePrefix, if_pos (Nat.lt_succ_self k)]
  have e2 : G.replacePrefix v k k = v k := by simp only [ChainGluingData.replacePrefix, lt_irrefl, if_false]
  rw [e1] at hx
  rw [e2] at hx'
  rw [dist_comm]
  exact hStageComparison k hk _ _ hx hx'

end ZetaTheory.SmallDigitFold.RenamingApprox

namespace ZetaTheory.SmallDigitFold.RenamingApprox
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.SmallDigitFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem small_residue_chain_dist_le (c : ℕ) (w : Setup2 L) (cp : PermutingSymmetry w.toExt) (p₀ : Place2 L)
    (S : ImportedHeightTransferSite w.toLocalExpansionData cp p₀) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (component2 : ℕ → (L ≃ₐ[ℚ] L)) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (m : ℕ)
    (C : RectangleRefinementChain g m G.n component2 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (depth6 : ℕ) (B : ℝ) (ℛ : RealizationSystem w sc depth6 B) :
    1 ≤ m → m ≤ sc.n → GluingChainConditions w G c (InfiniteDepthScaling.depth sc m) g p₀ component2 → (∀ r ≤ G.n, ShiftChainCondition w sc depth6 B m (C.weight3 r)) →
    (∀ k < G.n, IsAdmissibleExtension w sc m (G.stepModulus k) ∧ IsAdmissibleExtension w sc m (G.M k)) →
    ((∀ k < G.n, ∀ x x' : w.W.M.F, w.IsGoodCombinedPoint (InfiniteDepthScaling.depth sc m) (splitWeightProfile G C k) (G.replaceFamily G.largeRecursionAtLevel k (w.galoisIntegerLift 1 (G.X k))) x →
        w.IsGoodCombinedPoint (InfiniteDepthScaling.depth sc m) (splitWeightProfile G C k) (G.replaceFamily G.largeRecursionAtLevel k (G.largeRecursionAtLevel k)) x' →
        dist (S.nu2 (g.β.toNNReal • x')) (S.nu2 (g.β.toNNReal • x)) ≤ g.β / sc.T) →
      dist (S.nu2 (g.β.toNNReal • gatheredMinorSum ℛ G C.weight3)) (S.nu2 (g.β.toNNReal • gatheredChainSum ℛ G C.weight3)) ≤
        G.n * g.β / sc.T) ∧
    ∀ residueVector : SampleDomain → ResidueVector w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (residueVector = G.R ∨ ∃ j < G.N, residueVector = G.modulus5 j) →
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    (∀ k < G.n, ∀ x x' : w.W.M.F, w.IsGoodCombinedPoint (InfiniteDepthScaling.depth sc m) (splitWeightProfile G C k) (G.replaceFamily (scaledResidueLiftFamily w G c' residueVector) k (w.galoisIntegerLift 1 (G.X k))) x →
        w.IsGoodCombinedPoint (InfiniteDepthScaling.depth sc m) (splitWeightProfile G C k) (G.replaceFamily (scaledResidueLiftFamily w G c' residueVector) k ((scaledResidueLiftFamily w G c' residueVector) k)) x' →
        dist (S.nu2 (g.β.toNNReal • x')) (S.nu2 (g.β.toNNReal • x)) ≤ g.β / sc.T) →
      dist (S.nu2 (g.β.toNNReal • mixedGatherSum ℛ G C.weight3 G.stepModulus (G.small (intMulGaloisIntegerLift w c' residueVector)) 0))
          (S.nu2 (g.β.toNNReal • gatheredChainSum ℛ G C.weight3)) ≤ G.n * g.β / sc.T := by
  intro hm1 hmn hF hT hA
  refine ⟨fun hStageComparison => ?_, fun residueVector hAux c' hc' hStageComparison => ?_⟩
  · rw [← mixed_gather_zero_eq_lift_sum ℛ G C.weight3, ← mixed_gather_full_eq_chain_sum ℛ G C.weight3 G.M G.largeRecursionAtLevel]
    exact mixed_gather_endpoint_dist_le ℛ G S C hm1 hmn hF hT G.M G.largeRecursionAtLevel hA (fun j hj => G.reduce_level_nondegenerate hj.le)
      (fun j hj => G.integerLift_reduce_level hj.le) hStageComparison
  · have e : ∀ j < G.n, scaledResidueLiftFamily w G c' residueVector j = G.small (intMulGaloisIntegerLift w c' residueVector) j := fun j hj => by
      unfold scaledResidueLiftFamily
      rw [if_neg hj.ne]
    rw [mixed_gather_congr_family ℛ G C.weight3 G.stepModulus (fun j hj => (e j hj).symm) 0, ← mixed_gather_full_eq_chain_sum ℛ G C.weight3 G.stepModulus (scaledResidueLiftFamily w G c' residueVector)]
    refine mixed_gather_endpoint_dist_le ℛ G S C hm1 hmn hF hT G.stepModulus (scaledResidueLiftFamily w G c' residueVector) (fun j hj => ⟨(hA j hj).1, (hA j hj).1⟩)
      (fun j hj => ?_) (fun j hj => ?_) hStageComparison
    · rw [e j hj]
      exact (nondegenerate_family_iff.1 (ChainDigitNondegeneracy.nondegenerate_small_high_residues w G residueVector hAux c')).1 ⟨j, hj⟩
    · rw [e j hj]
      exact lift_reduce_small_eq_self G (intMulGaloisIntegerLift w c' residueVector) hj

end ZetaTheory.SmallDigitFold.RenamingApprox
