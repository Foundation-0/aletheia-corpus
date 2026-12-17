/- Reading edition
Shows box sums of fixed polar points from independent coordinates split Gram pairings and
squared distances additively, and assembles generator sums with sections into norm and
pairing bounds.
-/

module
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.AuxiliaryBounds.I.IndependentBoxSumIsometry
import P.AuxiliaryBounds.P.PolarFixedTangentSets
import P.AuxiliaryBounds.A.ApproximantFamilyMonotonicity
import P.AuxiliaryBounds.I.IndependenceOfCoordinateFamilies
import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
import P.AuxiliaryBounds.N.NondegeneratePairToolkit
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.Auxiliary.C.ConeMetricInnerProductLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ZeroEstimates.Field.Quantitative2.GramBoxIdentities
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem zero_fixed_and_in_fixed_polar {Γ : Type} (Z : SampleDomain → Γ) : Invariant2 Z (0 : h.W.M.F) ∧ InFixedPolar (0 : h.W.M.F) :=
  (tangent_realization_stabilizer_slice2 h Z).zero

theorem inner_self (x : h.W.M.F) : pairing2 x x = norm2 x ^ 2 := by
  unfold pairing2
  rw [dist_self]
  ring

theorem gram_zero_right (x : h.W.M.F) : pairing2 x 0 = 0 := by
  unfold pairing2 norm2
  rw [dist_self]
  ring

theorem indep_box_dist_and_assoc {Γ₁ Γ₂ : Type} {Z₁ : SampleDomain → Γ₁} {Z₂ : SampleDomain → Γ₂} (hi : Indep Z₁ Z₂) {a a' b b' : h.W.M.F}
    (ha : Invariant2 Z₁ a ∧ InFixedPolar a) (ha' : Invariant2 Z₁ a' ∧ InFixedPolar a') (hb : Invariant2 Z₂ b ∧ InFixedPolar b) (hb' : Invariant2 Z₂ b' ∧ InFixedPolar b') :
    dist (a ⊞₂ b) (a' ⊞₂ b') ^ 2 = dist a a' ^ 2 + dist b b' ^ 2 ∧
      (a ⊞₂ b) ⊞₂ (a' ⊞₂ b') = (a ⊞₂ a') ⊞₂ (b ⊞₂ b') := by
  have hP : mutuallyIndep fun _ : Unit => pair2 Z₁ Z₂ := by
    refine ⟨fun _ => Loc.pair2 hi.1 hi.2.1, fun c => ?_⟩
    rw [Fintype.prod_unique]
    congr 1
    funext ω
    exact propext ⟨fun hω => hω default, fun hω u => by cases u; exact hω⟩
  have hS := mutually_indep_split_pairs hP (fun _ => hi)
  have huniv : (Finset.univ : Finset (Unit ⊕ Unit)) = {Sum.inl (), Sum.inr ()} := by
    ext x
    cases x <;> simp
  have hInlNeInr : (Sum.inl () : Unit ⊕ Unit) ≠ Sum.inr () := Sum.inl_ne_inr
  have key := dist_sq_and_box_sum_of_mutually_indep2 h hS (x := Sum.elim (fun _ => a) (fun _ => b))
    (x' := Sum.elim (fun _ => a') (fun _ => b')) (fun k => by cases k; exacts [ha, hb])
    (fun k => by cases k; exacts [ha', hb'])
  rw [huniv] at key
  simp only [DigitPartitions.finsetBoxSum_pair hInlNeInr, Finset.sum_pair hInlNeInr, Sum.elim_inl, Sum.elim_inr] at key
  exact key

theorem gram_box_of_indep2 {Γ₁ Γ₂ : Type} {Z₁ : SampleDomain → Γ₁} {Z₂ : SampleDomain → Γ₂} (hi : Indep Z₁ Z₂) {a a' b b' : h.W.M.F}
    (ha : Invariant2 Z₁ a ∧ InFixedPolar a) (ha' : Invariant2 Z₁ a' ∧ InFixedPolar a') (hb : Invariant2 Z₂ b ∧ InFixedPolar b) (hb' : Invariant2 Z₂ b' ∧ InFixedPolar b') :
    pairing2 (a ⊞₂ b) (a' ⊞₂ b') = pairing2 a a' + pairing2 b b' := by
  have h1 := (indep_box_dist_and_assoc h hi ha ha' hb hb').1
  have h2 := (indep_box_dist_and_assoc h hi ha (zero_fixed_and_in_fixed_polar h Z₁) hb (zero_fixed_and_in_fixed_polar h Z₂)).1
  have h3 := (indep_box_dist_and_assoc h hi ha' (zero_fixed_and_in_fixed_polar h Z₁) hb' (zero_fixed_and_in_fixed_polar h Z₂)).1
  simp only [box_zero] at h2 h3
  simp only [pairing2, norm2]
  rw [h1, h2, h3]
  ring

theorem gram_finset_box_sum_of_indep {κ : Type} [Fintype κ] {Γ : κ → Type} {vars2 : ∀ k, SampleDomain → Γ k} (hX : mutuallyIndep vars2)
    (a b : κ → h.W.M.F) (ha : ∀ k, Invariant2 (vars2 k) (a k) ∧ InFixedPolar (a k)) (hb : ∀ k, Invariant2 (vars2 k) (b k) ∧ InFixedPolar (b k)) :
    pairing2 (coneSum Finset.univ a) (coneSum Finset.univ b) = ∑ k, pairing2 (a k) (b k) := by
  have hz : coneSum Finset.univ (fun _ : κ => (0 : h.W.M.F)) = 0 := by
    unfold coneSum
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.foldr_cons, ih, box_zero]
  have h0 : ∀ k, Invariant2 (vars2 k) (0 : h.W.M.F) ∧ InFixedPolar (0 : h.W.M.F) := fun k => zero_fixed_and_in_fixed_polar h (vars2 k)
  have h1 := box_sum_dist_sq_eq_sum h hX a b ha hb
  have h2 := box_sum_dist_sq_eq_sum h hX a (fun _ => 0) ha h0
  have h3 := box_sum_dist_sq_eq_sum h hX b (fun _ => 0) hb h0
  rw [hz] at h2 h3
  simp only [pairing2, norm2]
  rw [h1, h2, h3, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]

end ZeroEstimates.Field.Quantitative2.GramBoxIdentities

namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates.Field ZeroEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

variable {sc : InfiniteDepthScaling} {κ : Type} [Fintype κ] [DecidableEq κ] {M : κ → ℕ} [∀ k, NeZero (M k)]
  {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ k, w.VanishingWeightsFamily sc (M k) (a k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
  [∀ k, DecidableEq (Θ k)] (X : ∀ k, SampleDomain → ResidueVector w.D (M k)) (V : ∀ k, SampleDomain → Θ k) {Δ : Type} (Z : SampleDomain → Δ)
  (S : w.W.M.F)

theorem Setup2.generator_sums_fixed_and_polar (hX : ∀ k, Uniform2 (X k)) :
    (∀ k, Invariant2 (X k) (w.sumVanishingWeights (J k) (X k)) ∧ InFixedPolar (w.sumVanishingWeights (J k) (X k))) ∧
      Invariant2 (fun o k => X k o) (w.combinedConjugateBoxSum J X) ∧ InFixedPolar (w.combinedConjugateBoxSum J X) := by
  have hk : ∀ k, Invariant2 (X k) (w.sumVanishingWeights (J k) (X k)) ∧ InFixedPolar (w.sumVanishingWeights (J k) (X k)) := fun k =>
    (tangent_realization_stabilizer_slice2 w.toLocalExpansionData (X k)).coneSum fun τ' _ =>
      ⟨(Setup2.RationalApproximantFamily.symmetric2 w (J k τ').toRationalApproximantFamily).eqv.perm_apply_eq_of_fixes_torsion (hX k),
        (Setup2.RationalApproximantFamily.symmetric2 w (J k τ').toRationalApproximantFamily).outputNode _ (hX k)⟩
  exact ⟨hk, (tangent_realization_stabilizer_slice2 w.toLocalExpansionData (fun o k => X k o)).coneSum fun k _ =>
    ⟨(hk k).1.mono fun ω ω' hω => congrFun hω k, (hk k).2⟩⟩

theorem Setup2.digit_pair_fixed_polar_and_indep (hNondegPair14 : Uniform2 fun o k => (X k o, V k o)) :
    (Invariant2 (fun o k => (X k o, V k o)) (w.combinedConjugateBoxSum J X) ∧ InFixedPolar (w.combinedConjugateBoxSum J X)) ∧
      (Invariant2 (fun o k => (X k o, V k o)) (partitionValue w.W fun o k => V k o) ∧ InFixedPolar (partitionValue w.W fun o k => V k o)) ∧
      Indep (fun o k => X k o) (fun o k => V k o) ∧
      (Invariant2 (fun o k => X k o) (w.combinedConjugateBoxSum J X) ∧ InFixedPolar (w.combinedConjugateBoxSum J X)) ∧
      (Invariant2 (fun o k => V k o) (partitionValue w.W fun o k => V k o) ∧ InFixedPolar (partitionValue w.W fun o k => V k o)) ∧
      Loc (fun o k => V k o) := by
  obtain ⟨hU, hE⟩ := nondegenerate_family_iff.mp hNondegPair14
  have hNondegX7 : ∀ k, Uniform2 (X k) := fun k => Locality.nondegenerate_fst_of_pair (E := X k) (E' := V k) (hU k)
  have hy := (w.generator_sums_fixed_and_polar J X hNondegX7).2
  have hXDetermined : determinedBy (fun o k => X k o) (fun o k => (X k o, V k o)) := fun ω ω' hω =>
    funext fun k => congrArg Prod.fst (congrFun hω k)
  have hVDetermined : determinedBy (fun o k => V k o) (fun o k => (X k o, V k o)) := fun ω ω' hω =>
    funext fun k => congrArg Prod.snd (congrFun hω k)
  have hLocV : Loc (fun o k => V k o) := Loc.of_determined hNondegPair14.1 hVDetermined
  have hPartV : Invariant2 (fun o k => V k o) (partitionValue w.W fun o k => V k o) ∧ InFixedPolar (partitionValue w.W fun o k => V k o) :=
    ⟨partitionElement_fixedByStabilizer hLocV, polar_partitionElement hLocV⟩
  have hind : Indep (fun o k => X k o) (fun o k => V k o) :=
    indep_families_of_coordinatewise hE (A := X) (B := V) (fun k ω ω' hω => congrArg Prod.fst hω)
      (fun k ω ω' hω => congrArg Prod.snd hω) (fun k => Uniform2.linear_independent_of_cover (E := X k) (E' := V k) (hU k))
  exact ⟨⟨hy.1.mono hXDetermined, hy.2⟩, ⟨hPartV.1.mono hVDetermined, hPartV.2⟩, hind, hy, hPartV, hLocV⟩

theorem Setup2.generator_section_swap (hNondegPair14 : Uniform2 fun o k => (X k o, V k o)) (hDataZ : Indep (fun o k => (X k o, V k o)) Z)
    (hS : InFixedPolar S ∧ Invariant2 Z S) :
    (w.combinedConjugateBoxSum J X ⊞₂ partitionValue w.W (fun o k => V k o)) ⊞₂ S = (w.combinedConjugateBoxSum J X ⊞₂ S) ⊞₂ partitionValue w.W (fun o k => V k o) := by
  obtain ⟨hyA, hPolar6, -⟩ := w.digit_pair_fixed_polar_and_indep J X V hNondegPair14
  have key := (GramBoxIdentities.indep_box_dist_and_assoc w.toLocalExpansionData hDataZ hyA hPolar6 ⟨hS.2, hS.1⟩ (GramBoxIdentities.zero_fixed_and_in_fixed_polar w.toLocalExpansionData Z)).2
  simp only [box_zero] at key
  exact key.symm

theorem Setup2.gram_reduced_generator_le (hNondegPair14 : Uniform2 fun o k => (X k o, V k o)) (hDataZ : Indep (fun o k => (X k o, V k o)) Z)
    (hS : InFixedPolar S ∧ Invariant2 Z S) (N₀ : ℕ) {θ : ℝ}
    (hθ : ∀ k, pairing2 (w.sumVanishingWeights (J k) (X k)) (partitionValue w.W (fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 (X k) o))) ≤ θ) :
    pairing2 ((w.combinedConjugateBoxSum J X ⊞₂ S) ⊞₂ partitionValue w.W (fun o k => V k o))
             (partitionValue w.W (fun o k => (coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 (X k) o), V k o))) ≤
      ∑ k, Real.log (Fintype.card (Θ k)) + Fintype.card κ * θ := by
  rw [← w.generator_section_swap J X V Z S hNondegPair14 hDataZ hS]
  obtain ⟨hU, hE⟩ := nondegenerate_family_iff.mp hNondegPair14
  have hNondegX7 : ∀ k, Uniform2 (X k) := fun k => Locality.nondegenerate_fst_of_pair (E := X k) (E' := V k) (hU k)
  have hIndepXV : ∀ k, Indep (X k) (V k) := fun k => Uniform2.linear_independent_of_cover (E := X k) (E' := V k) (hU k)
  have hXSpec := (w.generator_sums_fixed_and_polar J X hNondegX7).1
  obtain ⟨hyA, hPolar6, -⟩ := w.digit_pair_fixed_polar_and_indep J X V hNondegPair14
  have hiv : ∀ k, determinedBy (fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 (X k) o)) (X k) := fun k ω ω' hω => by
    simp only [Setup2.galoisIntegerLift, hω]
  have hPairDetermined : ∀ k, determinedBy (pair2 (fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 (X k) o)) (V k))
      (fun o => (X k o, V k o)) := fun k ω ω' hω => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hω
    exact Prod.ext (hiv k ω ω' h1) h2
  have hVPairDetermined : ∀ k, determinedBy (V k) (fun o => (X k o, V k o)) := fun k ω ω' hω => congrArg Prod.snd hω
  have hXE : ∀ k, determinedBy (X k) (fun o => (X k o, V k o)) := fun k ω ω' hω => congrArg Prod.fst hω
  have hLE : ∀ k, Loc (fun o => (X k o, V k o)) := fun k => (hU k).1
  have hLocV : ∀ k, Loc (V k) := fun k => Loc.of_determined (hLE k) (hVPairDetermined k)
  have hPairLoc : ∀ k, Loc (pair2 (fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 (X k) o)) (V k)) := fun k =>
    Loc.of_determined (hLE k) (hPairDetermined k)
  have hLocProj : ∀ k, Loc (fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 (X k) o)) := fun k => Loc.of_determined (hNondegX7 k).1 (hiv k)
  have hVIndep : mutuallyIndep V := mutually_indep_of_determined hE hVPairDetermined
  have hPairIndep : mutuallyIndep fun k => pair2 (fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 (X k) o)) (V k) :=
    mutually_indep_of_determined hE hPairDetermined
  have hPartV : partitionValue w.W (fun o k => V k o) = coneSum Finset.univ fun k => partitionValue w.W (V k) :=
    (box_sum_partition_element_joint w.toLocalExpansionData hVIndep hLocV).symm
  have hF' : partitionValue w.W (fun o k => (coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 (X k) o), V k o)) =
      coneSum Finset.univ fun k => partitionValue w.W (pair2 (fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 (X k) o)) (V k)) :=
    (box_sum_partition_element_joint w.toLocalExpansionData hPairIndep hPairLoc).symm
  have hFixedPolar : ∀ k, Invariant2 (fun o => (X k o, V k o)) (w.sumVanishingWeights (J k) (X k)) ∧ InFixedPolar (w.sumVanishingWeights (J k) (X k)) := fun k =>
    ⟨(hXSpec k).1.mono (hXE k), (hXSpec k).2⟩
  have hWFixedPolar : ∀ k, Invariant2 (fun o => (X k o, V k o)) (partitionValue w.W (V k)) ∧ InFixedPolar (partitionValue w.W (V k)) := fun k =>
    ⟨(partitionElement_fixedByStabilizer (hLocV k)).mono (hVPairDetermined k), polar_partitionElement (hLocV k)⟩
  have hP : w.combinedConjugateBoxSum J X ⊞₂ partitionValue w.W (fun o k => V k o) =
      coneSum Finset.univ fun k => w.sumVanishingWeights (J k) (X k) ⊞₂ partitionValue w.W (V k) := by
    rw [hPartV]
    exact box_sum_box_add_comm w.toLocalExpansionData hE _ _ hFixedPolar hWFixedPolar
  have hPc : Invariant2 (fun o k => (X k o, V k o)) (w.combinedConjugateBoxSum J X ⊞₂ partitionValue w.W (fun o k => V k o)) ∧
      InFixedPolar (w.combinedConjugateBoxSum J X ⊞₂ partitionValue w.W (fun o k => V k o)) :=
    (tangent_realization_stabilizer_slice2 w.toLocalExpansionData _).box _ hyA _ hPolar6
  have hLocJoint : Loc (fun o k => (coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 (X k) o), V k o)) :=
    Loc.of_determined hNondegPair14.1 fun ω ω' hω => funext fun k => hPairDetermined k ω ω' (congrFun hω k)
  have hJointFixed : Invariant2 (fun o k => (X k o, V k o)) (partitionValue w.W (fun o k => (coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 (X k) o), V k o))) ∧
      InFixedPolar (partitionValue w.W (fun o k => (coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 (X k) o), V k o))) :=
    ⟨(partitionElement_fixedByStabilizer hLocJoint).mono fun ω ω' hω => funext fun k => hPairDetermined k ω ω' (congrFun hω k), polar_partitionElement hLocJoint⟩
  have e1 := GramBoxIdentities.gram_box_of_indep2 w.toLocalExpansionData hDataZ hPc hJointFixed ⟨hS.2, hS.1⟩ (GramBoxIdentities.zero_fixed_and_in_fixed_polar w.toLocalExpansionData Z)
  rw [box_zero, GramBoxIdentities.gram_zero_right, add_zero] at e1
  rw [e1, hP, hF']
  have hPairFixed : ∀ k, Invariant2 (fun o => (X k o, V k o))
      (partitionValue w.W (pair2 (fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 (X k) o)) (V k))) ∧
      InFixedPolar (partitionValue w.W (pair2 (fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 (X k) o)) (V k))) := fun k =>
    ⟨(partitionElement_fixedByStabilizer (hPairLoc k)).mono (hPairDetermined k), polar_partitionElement (hPairLoc k)⟩
  rw [GramBoxIdentities.gram_finset_box_sum_of_indep w.toLocalExpansionData hE _ _ (fun k => (tangent_realization_stabilizer_slice2 w.toLocalExpansionData _).box _ (hFixedPolar k) _ (hWFixedPolar k))
    hPairFixed]
  have hk : ∀ k, pairing2 (w.sumVanishingWeights (J k) (X k) ⊞₂ partitionValue w.W (V k))
      (partitionValue w.W (pair2 (fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 (X k) o)) (V k))) ≤
      θ + Real.log (Fintype.card (Θ k)) := by
    intro k
    have hProjIndep : Indep (fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 (X k) o)) (V k) :=
      (hIndepXV k).mono (hiv k) fun _ _ h => h
    rw [(partitionElement_pair_of_indep (W := w.W) hProjIndep).1]
    rw [GramBoxIdentities.gram_box_of_indep2 w.toLocalExpansionData (hIndepXV k) (hXSpec k) ⟨partitionElement_fixedByStabilizer (hLocProj k) |>.mono (hiv k), polar_partitionElement (hLocProj k)⟩
      ⟨partitionElement_fixedByStabilizer (hLocV k), polar_partitionElement (hLocV k)⟩ ⟨partitionElement_fixedByStabilizer (hLocV k), polar_partitionElement (hLocV k)⟩]
    rw [GramBoxIdentities.inner_self, normFromZero_partitionElement_sq (hLocV k)]
    exact add_le_add (hθ k) (ZeroEstimates.entropy_le_log_card (hLocV k))
  refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem Setup2.norm_sq_generator_section (hNondegPair14 : Uniform2 fun o k => (X k o, V k o)) (hDataZ : Indep (fun o k => (X k o, V k o)) Z)
    (hS : InFixedPolar S ∧ Invariant2 Z S) :
    norm2 ((w.combinedConjugateBoxSum J X ⊞₂ S) ⊞₂ partitionValue w.W (fun o k => V k o)) ^ 2 =
      norm2 (w.combinedConjugateBoxSum J X) ^ 2 + norm2 S ^ 2 + H (fun o k => V k o) := by
  rw [← w.generator_section_swap J X V Z S hNondegPair14 hDataZ hS]
  obtain ⟨hyA, hPolar6, hind, hIndepAux, hSpecAux, hLocV⟩ := w.digit_pair_fixed_polar_and_indep J X V hNondegPair14
  have hPc : Invariant2 (fun o k => (X k o, V k o)) (w.combinedConjugateBoxSum J X ⊞₂ partitionValue w.W (fun o k => V k o)) ∧
      InFixedPolar (w.combinedConjugateBoxSum J X ⊞₂ partitionValue w.W (fun o k => V k o)) :=
    (tangent_realization_stabilizer_slice2 w.toLocalExpansionData _).box _ hyA _ hPolar6
  have e1 := GramBoxIdentities.gram_box_of_indep2 w.toLocalExpansionData hDataZ hPc hPc ⟨hS.2, hS.1⟩ ⟨hS.2, hS.1⟩
  have e2 := GramBoxIdentities.gram_box_of_indep2 w.toLocalExpansionData hind hIndepAux hIndepAux hSpecAux hSpecAux
  simp only [GramBoxIdentities.inner_self] at e1 e2
  rw [e1, e2, normFromZero_partitionElement_sq hLocV]
  ring

theorem Setup2.generator_section_swap_of_indep (hNondegPair14 : Uniform2 fun o k => (X k o, V k o)) (hDataZ : Indep (fun o k => (X k o, V k o)) Z)
    (hS : InFixedPolar S ∧ Invariant2 Z S) :
    (w.combinedConjugateBoxSum J X ⊞₂ partitionValue w.W (fun o k => V k o)) ⊞₂ S = (w.combinedConjugateBoxSum J X ⊞₂ S) ⊞₂ partitionValue w.W (fun o k => V k o) :=
  w.generator_section_swap J X V Z S hNondegPair14 hDataZ hS

end ZeroEstimates.Field.Quantitative2
