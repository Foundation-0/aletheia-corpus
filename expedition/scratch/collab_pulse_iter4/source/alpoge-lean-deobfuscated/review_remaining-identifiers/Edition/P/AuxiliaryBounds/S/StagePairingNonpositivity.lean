/- Reading edition
Uses the adapted path distance identity to bound stage pairings by zero under disjoint
support or independent stabilizer hypotheses and a vanishing first moment.
-/

module
public import P.AuxiliaryBounds.B.BusemannAdditivityForSplitVectors
public import P.AuxiliaryBounds.A.AdaptedPathPairingNonpositivity
public import P.AuxiliaryBounds.F.FieldAdaptedImageIsometry
public import P.AuxiliaryBounds.E.EquivariantStageFactorsOnBasicFiltrations
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.Auxiliary.L.LabelPreservingSwapPermutations
public import P.Auxiliary.L.LocalRenamingPermutationGroups

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L}

theorem pairing_nonpos_of_disjoint_support (hI : AdaptedPathDistanceIdentity h) (p : Place2 L) {I₀ excluded : Finset CoordSlot} (hd : Disjoint I₀ excluded)
    {a : PartitionPath CoordSlot} (ha : a.IsFinitelyAdapted) (hu : SupportedOn I₀ (h.W.F a)) {x : h.W.M.F} (hx : SupportedOn excluded x)
    (hx0 : x.mean2 = 0) : (h.stageFactor p).b (h.W.F a) ((h.stageFactor p).nu2 x) ≤ 0 := by
  obtain ⟨I, haI⟩ := ha
  obtain ⟨g₀, T', hT', hg₀, hp₂⟩ := ZeroEstimates.exists_renaming_adapted_move haI (I \ I₀) (I ∪ I₀ ∪ excluded) (fun n hn => by simp [hn])
  have hTPrimeDisjointIZero : Disjoint T' I₀ := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have hTPrimeDisjointBlock : Disjoint T' excluded := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have hF : h.W.F (a.move g₀.1) = h.W.F a := by
    have h1 : g₀ • h.W.F a = h.W.F a :=
      hu g₀ _ hg₀ (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, hTPrimeDisjointIZero.symm⟩)
    rw [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_embed _ _ ⟨I, haI⟩] at h1
    exact h1
  set p₂ := a.move g₀.1 with hMoveEq
  set I₂ := (I \ (I \ I₀)) ∪ T' with hIRightDef
  have hI₂ : Disjoint I₂ excluded := by
    refine Finset.disjoint_union_left.mpr ⟨?_, hTPrimeDisjointBlock⟩
    refine Finset.disjoint_of_subset_left ?_ hd
    intro n hn
    simp only [Finset.mem_sdiff, not_and, not_not] at hn
    exact hn.2 hn.1
  have hPTwoAdapted : p₂.IsFinitelyAdapted := ⟨I₂, hp₂⟩
  have hvol : (h.stageFactor p).volume3 ((h.stageFactor p).nu2 x) = 0 := ((h.stageFactor p).center_properties x x).2.1
  set β := (h.stageFactor p).b (h.W.F a) ((h.stageFactor p).nu2 x) with hβ
  have key : ∀ N : ℕ, 1 ≤ N → ∃ (q : PartitionPath CoordSlot) (K : Finset CoordSlot), q.AdaptedTo K ∧ Disjoint K excluded ∧
      norm2 (h.W.F q) ^ 2 = N * norm2 (h.W.F a) ^ 2 ∧ (N : ℝ) * β ≤ (h.stageFactor p).b (h.W.F q) ((h.stageFactor p).nu2 x) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => exact ⟨p₂, I₂, hp₂, hI₂, by rw [hF]; push_cast; ring, by rw [hF, hβ]; simp⟩
    | succ N hN ih =>
      obtain ⟨q, K, hqSupport, hK, hn, hb⟩ := ih
      obtain ⟨g, J', hJ', hg, hp₃⟩ := ZeroEstimates.exists_renaming_adapted_move hp₂ I₂ (I₂ ∪ K ∪ excluded) (fun n hn => by simp [hn])
      have hp₃' : (p₂.move g.1).AdaptedTo J' := hp₃.mono2 (by intro n hn; simp at hn ⊢; tauto)
      have hJPrimeDisjointBlock : Disjoint J' excluded := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ'
      have hKDisjointJPrime : Disjoint K J' :=
        (Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ').symm
      have hgx : g • x = x :=
        hx g _ hg (Finset.disjoint_union_right.mpr ⟨hI₂.symm, hJPrimeDisjointBlock.symm⟩)
      have hu' : h.W.F (p₂.move g.1) = g • h.W.F a := by
        rw [← hF, EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_embed _ _ hPTwoAdapted]
      have hQAdapted : q.IsFinitelyAdapted := ⟨K, hqSupport⟩
      have hMoveAdapted : (p₂.move g.1).IsFinitelyAdapted := ⟨J', hp₃'⟩
      have hQNonneg2 : (h.W.F q).mean2 = 0 := (h.W.degree_norm_embed hQAdapted).1
      have hMoveFirstMomentZero : (h.W.F (p₂.move g.1)).mean2 = 0 := (h.W.degree_norm_embed hMoveAdapted).1
      have hMoveNormEq : norm2 (h.W.F (p₂.move g.1)) = norm2 (h.W.F a) := by
        rw [(h.W.degree_norm_embed hMoveAdapted).2, PartitionPath.IsFinitelyAdapted.norm_move hPTwoAdapted (show IsLocalRenaming g.1 from g.2),
          ← (h.W.degree_norm_embed hPTwoAdapted).2, hF]
      refine ⟨q.add (p₂.move g.1), K ∪ J', hqSupport.add hp₃' hKDisjointJPrime, Finset.disjoint_union_left.mpr ⟨hK, hJPrimeDisjointBlock⟩, ?_, ?_⟩
      · rw [h.W.add K J' q _ hqSupport hp₃' hKDisjointJPrime, normOf_box_sq, h.W.inner_embed_of_disjoint hqSupport hp₃' hKDisjointJPrime, hn, hMoveNormEq]
        push_cast
        ring
      · rw [h.W.add K J' q _ hqSupport hp₃' hKDisjointJPrime]
        have hiso : ∀ t : ℝ≥0, dist ((h.stageFactor p).nu2 (t • h.W.F q)) ((h.stageFactor p).nu2 (t • h.W.F (p₂.move g.1))) =
            t * dist (h.W.F q) (h.W.F (p₂.move g.1)) := by
          intro t
          by_cases ht : t = 0
          · subst ht
            rw [((h.stageFactor p).center_properties (h.W.F q) (h.W.F q)).2.2.2.1,
              ((h.stageFactor p).center_properties (h.W.F (p₂.move g.1)) (h.W.F q)).2.2.2.1]
            simp
          · have hTRealPos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
            have hsq := h.W.scale t q ht hQAdapted
            have hMoveScale := h.W.scale t (p₂.move g.1) ht hMoveAdapted
            have hqs : (q.rescaleTime t).IsFinitelyAdapted := ⟨K, hqSupport.rescaleTime hTRealPos⟩
            have hus : ((p₂.move g.1).rescaleTime t).IsFinitelyAdapted := ⟨J', hp₃'.rescaleTime hTRealPos⟩
            rw [← hsq, ← hMoveScale, hI p _ _ hqs hus, centered_of_first_moment_zero (h.W.degree_norm_embed hqs).1,
              centered_of_first_moment_zero (h.W.degree_norm_embed hus).1, hsq, hMoveScale, MetricCone.dist_smul_smul]
        have hStageFactorEstimate := busemann_add_le_copySum (h.stageFactor p) hQNonneg2 hMoveFirstMomentZero hiso hvol
        have hb' : (h.stageFactor p).b (h.W.F (p₂.move g.1)) ((h.stageFactor p).nu2 x) = β := by
          rw [hu', EquivariantModel.smul_eq_actOn]
          conv_lhs => rw [← hgx, EquivariantModel.smul_eq_actOn, StageEquivariance.nu_action h p g x,
            StageEquivariance.pairing_action_invariant h p g (h.W.F a) ((h.stageFactor p).nu2 x)]
        push_cast
        linarith
  by_contra hpos
  push_neg at hpos
  set c := norm2 (h.W.F a) * norm2 x with hc
  have hc0 : 0 ≤ c := mul_nonneg (normOf_nonneg _) (normOf_nonneg _)
  set N : ℕ := ⌈(c / β) ^ 2⌉₊ + 1 with hN
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hDivBetaSqLtN : (c / β) ^ 2 < N := by
    rw [hN]; push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  obtain ⟨q, K, hqSupport, -, hn, hb⟩ := key N hN1
  have hQNonneg2 : (h.W.F q).mean2 = 0 := (h.W.degree_norm_embed ⟨K, hqSupport⟩).1
  have habs := (h.stageFactor p).abs_busemann_le (h.W.F q) ((h.stageFactor p).nu2 x)
  rw [(h.stageFactor p).dist_center_origin, centered_of_first_moment_zero hQNonneg2, centered_of_first_moment_zero hx0] at habs
  have h1 : (N : ℝ) * β ≤ norm2 (h.W.F q) * norm2 x := hb.trans (le_abs_self _ |>.trans habs)
  have hNRealPos : (0 : ℝ) < N := by exact_mod_cast hN1
  have h2 : ((N : ℝ) * β) ^ 2 ≤ (norm2 (h.W.F q) * norm2 x) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hNRealPos.le hpos.le) h1 2
  rw [mul_pow, mul_pow, hn] at h2
  have h3 : (N : ℝ) * β ^ 2 ≤ c ^ 2 := by
    have : (N : ℝ) * ((N : ℝ) * β ^ 2) ≤ (N : ℝ) * c ^ 2 :=
      calc (N : ℝ) * ((N : ℝ) * β ^ 2) = (N : ℝ) ^ 2 * β ^ 2 := by ring
        _ ≤ N * norm2 (h.W.F a) ^ 2 * norm2 x ^ 2 := h2
        _ = (N : ℝ) * c ^ 2 := by rw [hc]; ring
    exact le_of_mul_le_mul_left this hNRealPos
  rw [div_pow, div_lt_iff₀ (pow_pos hpos 2)] at hDivBetaSqLtN
  linarith

theorem pairing_nonpos_of_indep (hI : AdaptedPathDistanceIdentity h) (p : Place2 L) {Γ Δ : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ}
    (hDataZ : Indep Z Z') {a : PartitionPath CoordSlot} (ha : a.IsFinitelyAdapted) (hu : Invariant2 Z (h.W.F a)) {x : h.W.M.F} (hx : Invariant2 Z' x)
    (hx0 : x.mean2 = 0) : (h.stageFactor p).b (h.W.F a) ((h.stageFactor p).nu2 x) ≤ 0 := by
  classical
  obtain ⟨B, hPairNondeg, hRepresentative⟩ := hDataZ.exists_representative_of_blocks
  have hon := Locality.depends_on_block_move hPairNondeg B.g⁻¹
  have hoff := Locality.depends_off_block_move hRepresentative B.g⁻¹
  rw [Locality.move_inv_eq_copySupport] at hon hoff
  have hRenameDependsOnI : DependsOn (rename2 B.g⁻¹ Z) (B.I : Set CoordSlot) := by
    rw [dependsOn_iff_kerOn]
    simpa [SignedDigitExpansion.refinesBlock, SignedDigitExpansion.coord3, SignedDigitExpansion.copySupport, ConfigPartition.DependsOnlyOn, ConfigPartition.move_one] using hon
  obtain ⟨J, hDependsOnJ⟩ := hoff.1
  have hAgreeOffLeKer : agreeOff B.I ≤ Setoid.ker (rename2 B.g⁻¹ Z') := by
    simpa [SignedDigitExpansion.isLocalOffBlock, SignedDigitExpansion.offBlockPartition, SignedDigitExpansion.copySupport, ConfigPartition.move_one] using hoff.2
  have hRenameDependsOnDiff : DependsOn (rename2 B.g⁻¹ Z') ((J \ B.I : Finset CoordSlot) : Set CoordSlot) := by
    intro ω ω' hω
    let patchedConfig : SampleDomain := fun n => if n ∈ B.I then ω' n else ω n
    have h1 : rename2 B.g⁻¹ Z' patchedConfig = rename2 B.g⁻¹ Z' ω :=
      hAgreeOffLeKer (show (fun n : {n // n ∉ B.I} => patchedConfig n.1) = fun n : {n // n ∉ B.I} => ω n.1 from
        funext fun n => by simp [patchedConfig, n.2])
    have h2 : rename2 B.g⁻¹ Z' patchedConfig = rename2 B.g⁻¹ Z' ω' := hDependsOnJ (fun n hn => by
      by_cases hnI : n ∈ B.I
      · simp [patchedConfig, hnI]
      · simp only [patchedConfig, hnI, if_false]
        exact hω n (by simp [hn, hnI]))
    rw [← h1, h2]
  have hu₁ : SupportedOn B.I (B.g⁻¹ • h.W.F a) := (hu.smul B.g⁻¹).supported_on_of_depends_on hRenameDependsOnI
  have hx₁ : SupportedOn (J \ B.I) (B.g⁻¹ • x) := (hx.smul B.g⁻¹).supported_on_of_depends_on hRenameDependsOnDiff
  have hF : B.g⁻¹ • h.W.F a = h.W.F (a.move (B.g⁻¹).1) := by
    rw [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_embed _ _ ha]
  rw [hF] at hu₁
  have hInvSmulFirstMomentZero : (B.g⁻¹ • x).mean2 = 0 := by rw [(smul_preserves_law_moment (W := h.W) B.g⁻¹ x).2, hx0]
  have hb := pairing_nonpos_of_disjoint_support hI p Finset.disjoint_sdiff (ha.move (show IsLocalRenaming (B.g⁻¹).1 from (B.g⁻¹).2))
    hu₁ hx₁ hInvSmulFirstMomentZero
  rw [← hF, EquivariantModel.smul_eq_actOn, EquivariantModel.smul_eq_actOn, StageEquivariance.nu_action h p B.g⁻¹ x,
    StageEquivariance.pairing_action_invariant h p B.g⁻¹ (h.W.F a) ((h.stageFactor p).nu2 x)] at hb
  exact hb

end ZeroEstimates.Field.Quantitative2
