/- Reading edition
Shows adapted paths can be moved by a renaming onto fresh indices, and that for adapted
positive paths the pairing with any mean-zero vector of disjoint or independent support is
nonpositive.
-/

module

public import P.AuxiliaryBounds.B.BusemannAdditivityForSplitVectors
public import P.AuxiliaryBounds.C.ConeAdaptedImageIsometry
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
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

theorem exists_renaming_adapted_move {p : PartitionPath CoordSlot} {I : Finset CoordSlot} (hp : p.AdaptedTo I) (J B : Finset CoordSlot) (hIB : I ⊆ B) :
    ∃ (g : RenamingGroup) (J' : Finset CoordSlot), Disjoint J' (B ∪ J) ∧ Renaming g.1 (J ∪ J') ∧
      (p.move g.1).AdaptedTo ((I \ J) ∪ J') := by
  obtain ⟨σ, hσ1, -, hd, hfix⟩ := ConfigRenaming.exists_renaming J B
  have hs : ∀ n, SizedIndex.size (σ n) = SizedIndex.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [hσ1]
  have hUnionRenaming : Renaming (ConfigRenaming.permuteCoords σ hs) (J ∪ J.image σ) := ConfigRenaming.renaming_permute_coords hs hfix
  refine ⟨⟨ConfigRenaming.permuteCoords σ hs, show IsLocalRenaming _ from ⟨_, hUnionRenaming⟩⟩, J.image σ, hd, hUnionRenaming, ?_⟩
  have hMoved := hp.move (ConfigRenaming.move_agree_on_permute_coords hs I) (ConfigRenaming.move_agree_off_permute_coords hs I)
  refine hMoved.mono2 ?_
  intro m hm
  rw [Finset.mem_image] at hm
  obtain ⟨n, hnI, rfl⟩ := hm
  by_cases hnLeJ : n ∈ J
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ hnLeJ)
  · have hn' : n ∉ J.image σ := fun h =>
      Finset.disjoint_left.mp hd h (Finset.mem_union_left _ (hIB hnI))
    rw [hfix n (by simp [hnLeJ, hn'])]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hnI, hnLeJ⟩)

variable {A : ArithmeticModel}

theorem pairing_nonpos_of_disjoint_support (hI : AdaptedPathDistanceIdentity A) (ℓ : Nat.Primes) {I₀ excluded : Finset CoordSlot} (hd : Disjoint I₀ excluded)
    {p : PartitionPath CoordSlot} (hp : p.IsFinitelyAdapted) (hu : SupportedOn I₀ (A.F p)) {x : A.M.F} (hx : SupportedOn excluded x)
    (hx0 : x.mean2 = 0) : (A.pl ℓ).b (A.F p) ((A.pl ℓ).nu2 x) ≤ 0 := by
  obtain ⟨I, hpI⟩ := hp
  obtain ⟨g₀, T', hT', hg₀, hp₂⟩ := exists_renaming_adapted_move hpI (I \ I₀) (I ∪ I₀ ∪ excluded) (fun n hn => by simp [hn])
  have hTPrimeDisjointIZero : Disjoint T' I₀ := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have hTPrimeDisjointBlock : Disjoint T' excluded := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have hF : A.F (p.move g₀.1) = A.F p := by
    have h1 : g₀ • A.F p = A.F p :=
      hu g₀ _ hg₀ (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, hTPrimeDisjointIZero.symm⟩)
    rw [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_embed _ _ ⟨I, hpI⟩] at h1
    exact h1
  set p₂ := p.move g₀.1 with hMoveEq
  set I₂ := (I \ (I \ I₀)) ∪ T' with hIRightDef
  have hI₂ : Disjoint I₂ excluded := by
    refine Finset.disjoint_union_left.mpr ⟨?_, hTPrimeDisjointBlock⟩
    refine Finset.disjoint_of_subset_left ?_ hd
    intro n hn
    simp only [Finset.mem_sdiff, not_and, not_not] at hn
    exact hn.2 hn.1
  have hpTwoWitness : p₂.IsFinitelyAdapted := ⟨I₂, hp₂⟩
  have hvol : (A.pl ℓ).volume3 ((A.pl ℓ).nu2 x) = 0 := ((A.pl ℓ).center_properties x x).2.1
  set β := (A.pl ℓ).b (A.F p) ((A.pl ℓ).nu2 x) with hβ
  have key : ∀ N : ℕ, 1 ≤ N → ∃ (q : PartitionPath CoordSlot) (K : Finset CoordSlot), q.AdaptedTo K ∧ Disjoint K excluded ∧
      norm2 (A.F q) ^ 2 = N * norm2 (A.F p) ^ 2 ∧ (N : ℝ) * β ≤ (A.pl ℓ).b (A.F q) ((A.pl ℓ).nu2 x) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => exact ⟨p₂, I₂, hp₂, hI₂, by rw [hF]; push_cast; ring, by rw [hF, hβ]; simp⟩
    | succ N hN ih =>
      obtain ⟨q, K, hqSupport, hK, hn, hb⟩ := ih
      obtain ⟨g, J', hJ', hg, hp₃⟩ := exists_renaming_adapted_move hp₂ I₂ (I₂ ∪ K ∪ excluded) (fun n hn => by simp [hn])
      have hp₃' : (p₂.move g.1).AdaptedTo J' := hp₃.mono2 (by intro n hn; simp at hn ⊢; tauto)
      have hJPrimeDisjointBlock : Disjoint J' excluded := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ'
      have hKDisjointJPrime : Disjoint K J' :=
        (Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ').symm
      have hgx : g • x = x :=
        hx g _ hg (Finset.disjoint_union_right.mpr ⟨hI₂.symm, hJPrimeDisjointBlock.symm⟩)
      have hu' : A.F (p₂.move g.1) = g • A.F p := by
        rw [← hF, EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_embed _ _ hpTwoWitness]
      have hQAdapted : q.IsFinitelyAdapted := ⟨K, hqSupport⟩
      have hMovedWitness : (p₂.move g.1).IsFinitelyAdapted := ⟨J', hp₃'⟩
      have hQNonneg2 : (A.F q).mean2 = 0 := (A.toEquivariantModel.degree_norm_embed hQAdapted).1
      have hMovedMomentZero : (A.F (p₂.move g.1)).mean2 = 0 := (A.toEquivariantModel.degree_norm_embed hMovedWitness).1
      have hMovedNormEq : norm2 (A.F (p₂.move g.1)) = norm2 (A.F p) := by
        rw [(A.toEquivariantModel.degree_norm_embed hMovedWitness).2, PartitionPath.IsFinitelyAdapted.norm_move hpTwoWitness (show IsLocalRenaming g.1 from g.2),
          ← (A.toEquivariantModel.degree_norm_embed hpTwoWitness).2, hF]
      refine ⟨q.add (p₂.move g.1), K ∪ J', hqSupport.add hp₃' hKDisjointJPrime, Finset.disjoint_union_left.mpr ⟨hK, hJPrimeDisjointBlock⟩, ?_, ?_⟩
      · rw [A.toEquivariantModel.add K J' q _ hqSupport hp₃' hKDisjointJPrime, normOf_box_sq, A.toEquivariantModel.inner_embed_of_disjoint hqSupport hp₃' hKDisjointJPrime, hn,
          hMovedNormEq]
        push_cast
        ring
      · rw [A.toEquivariantModel.add K J' q _ hqSupport hp₃' hKDisjointJPrime]
        have hiso : ∀ t : ℝ≥0, dist ((A.pl ℓ).nu2 (t • A.F q)) ((A.pl ℓ).nu2 (t • A.F (p₂.move g.1))) =
            t * dist (A.F q) (A.F (p₂.move g.1)) := by
          intro t
          by_cases ht : t = 0
          · subst ht
            rw [((A.pl ℓ).center_properties (A.F q) (A.F q)).2.2.2.1,
              ((A.pl ℓ).center_properties (A.F (p₂.move g.1)) (A.F q)).2.2.2.1]
            simp
          · have hTRealPos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
            have hsq := A.toEquivariantModel.scale t q ht hQAdapted
            have hMovedScale := A.toEquivariantModel.scale t (p₂.move g.1) ht hMovedWitness
            have hqs : (q.rescaleTime t).IsFinitelyAdapted := ⟨K, hqSupport.rescaleTime hTRealPos⟩
            have hus : ((p₂.move g.1).rescaleTime t).IsFinitelyAdapted := ⟨J', hp₃'.rescaleTime hTRealPos⟩
            rw [← hsq, ← hMovedScale, hI ℓ _ _ hqs hus, centered_of_first_moment_zero (A.toEquivariantModel.degree_norm_embed hqs).1,
              centered_of_first_moment_zero (A.toEquivariantModel.degree_norm_embed hus).1, hsq, hMovedScale, MetricCone.dist_smul_smul]
        have hIsometryResult := busemann_add_le_copySum (A.pl ℓ) hQNonneg2 hMovedMomentZero hiso hvol
        have hb' : (A.pl ℓ).b (A.F (p₂.move g.1)) ((A.pl ℓ).nu2 x) = β := by
          have e1 := (ArithmeticModel.placeData_actOn (A := A) ℓ g x (A.F p) ((A.pl ℓ).nu2 x))
          rw [hu', EquivariantModel.smul_eq_actOn]
          conv_lhs => rw [← hgx, EquivariantModel.smul_eq_actOn, e1.1, e1.2]
        push_cast
        linarith
  by_contra hpos
  push_neg at hpos
  set c := norm2 (A.F p) * norm2 x with hc
  have hc0 : 0 ≤ c := mul_nonneg (normOf_nonneg _) (normOf_nonneg _)
  set N : ℕ := ⌈(c / β) ^ 2⌉₊ + 1 with hN
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hDivBetaSqLtN : (c / β) ^ 2 < N := by
    rw [hN]; push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  obtain ⟨q, K, hqSupport, -, hn, hb⟩ := key N hN1
  have hQNonneg2 : (A.F q).mean2 = 0 := (A.toEquivariantModel.degree_norm_embed ⟨K, hqSupport⟩).1
  have habs := (A.pl ℓ).abs_busemann_le (A.F q) ((A.pl ℓ).nu2 x)
  rw [(A.pl ℓ).dist_center_origin, centered_of_first_moment_zero hQNonneg2, centered_of_first_moment_zero hx0] at habs
  have h1 : (N : ℝ) * β ≤ norm2 (A.F q) * norm2 x := hb.trans (le_abs_self _ |>.trans habs)
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN1
  have h2 : ((N : ℝ) * β) ^ 2 ≤ (norm2 (A.F q) * norm2 x) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hNPos.le hpos.le) h1 2
  rw [mul_pow, mul_pow, hn] at h2
  have h3 : (N : ℝ) * β ^ 2 ≤ c ^ 2 := by
    have : (N : ℝ) * ((N : ℝ) * β ^ 2) ≤ (N : ℝ) * c ^ 2 :=
      calc (N : ℝ) * ((N : ℝ) * β ^ 2) = (N : ℝ) ^ 2 * β ^ 2 := by ring
        _ ≤ N * norm2 (A.F p) ^ 2 * norm2 x ^ 2 := h2
        _ = (N : ℝ) * c ^ 2 := by rw [hc]; ring
    exact le_of_mul_le_mul_left this hNPos
  rw [div_pow, div_lt_iff₀ (pow_pos hpos 2)] at hDivBetaSqLtN
  linarith

theorem pairing_nonpos_of_indep (hI : AdaptedPathDistanceIdentity A) (ℓ : Nat.Primes) {Γ Δ : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ}
    (hDataZ : Indep Z Z') {p : PartitionPath CoordSlot} (hp : p.IsFinitelyAdapted) (hu : Invariant2 Z (A.F p)) {x : A.M.F} (hx : Invariant2 Z' x)
    (hx0 : x.mean2 = 0) : (A.pl ℓ).b (A.F p) ((A.pl ℓ).nu2 x) ≤ 0 := by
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
  have hu₁ : SupportedOn B.I (B.g⁻¹ • A.F p) := (hu.smul B.g⁻¹).supported_on_of_depends_on hRenameDependsOnI
  have hx₁ : SupportedOn (J \ B.I) (B.g⁻¹ • x) := (hx.smul B.g⁻¹).supported_on_of_depends_on hRenameDependsOnDiff
  have hF : B.g⁻¹ • A.F p = A.F (p.move (B.g⁻¹).1) := by
    rw [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_embed _ _ hp]
  rw [hF] at hu₁
  have hInvSmulMomentZero : (B.g⁻¹ • x).mean2 = 0 := by rw [(smul_preserves_law_moment (W := A.toEquivariantModel) B.g⁻¹ x).2, hx0]
  have hb := pairing_nonpos_of_disjoint_support hI ℓ Finset.disjoint_sdiff (hp.move (show IsLocalRenaming (B.g⁻¹).1 from (B.g⁻¹).2))
    hu₁ hx₁ hInvSmulMomentZero
  rw [← hF, EquivariantModel.smul_eq_actOn, EquivariantModel.smul_eq_actOn, (ArithmeticModel.placeData_actOn (A := A) ℓ B.g⁻¹ x (A.F p) ((A.pl ℓ).nu2 x)).1,
    (ArithmeticModel.placeData_actOn (A := A) ℓ B.g⁻¹ x (A.F p) ((A.pl ℓ).nu2 x)).2] at hb
  exact hb

end ZeroEstimates
