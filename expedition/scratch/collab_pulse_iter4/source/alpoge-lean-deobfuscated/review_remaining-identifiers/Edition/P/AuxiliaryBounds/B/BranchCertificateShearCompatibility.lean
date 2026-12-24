/- Reading edition
Combines nondegeneracy, coordinate dependence, a renaming symmetry and independent residue
approximations to establish shear compatibility for the pair associated with a branch
certificate.
-/

module
public import P.AuxiliaryBounds.I.IdealCosetBranchCertificates
import P.AuxiliaryBounds.C.CoordinateTripleDeterminesBranchData
import P.AuxiliaryBounds.I.IndependentCouplingFromEquidistribution
import P.AuxiliaryBounds.B.BranchEnergyEquidistribution
import P.AuxiliaryBounds.N.NearResiduesCountingFacts
import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
import P.AuxiliaryBounds.P.PairVectorNondegeneracy
import P.PrimeCoordinates.M.ModularDigitCouplingsAndShears
import P.PrimeCoordinates.I.IntegerLiftsAndBoxPairsOfDigits
import P.PrimeCoordinates.I.IndependentModularCoordinateShears
import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
import P.AuxiliaryBounds.U.UniformCoordinateToolkit
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates.Field



open CoordinateTriples

namespace Setup2.BranchCertificate
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ}
  (T : w.BranchCertificate ω Y ζ)

theorem first_branch_nondegenerate (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    Uniform2 (T.firstBranchVector β N') := by
  have hM := two_le_level_modulus w hY hN
  haveI : NeZero (w.cosetFiberSize Y N') := ⟨by omega⟩
  have h : Uniform2 (pair2 (coord2 Y 0) (coord2 (w.cosetFiberSize Y N') 1)) :=
    nondegenerate_pair_iff.2 ⟨FiniteProbability.nondegenerate_coord hY 0, FiniteProbability.nondegenerate_coord hM 1, FiniteProbability.indep_coord_of_digit_index_ne (digit_index_ne_of_level_ne2 (by norm_num))⟩
  exact nondegenerate_comp_equiv h (T.energy β N')

theorem second_branch_nondegenerate (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    Uniform2 (T.secondBranchVector β N') := by
  have hM := two_le_level_modulus w hY hN
  haveI : NeZero (w.cosetFiberSize Y N') := ⟨by omega⟩
  have h : Uniform2 (pair2 (coord2 Y 0) (coord2 (w.cosetFiberSize Y N') 2)) :=
    nondegenerate_pair_iff.2 ⟨FiniteProbability.nondegenerate_coord hY 0, FiniteProbability.nondegenerate_coord hM 2, FiniteProbability.indep_coord_of_digit_index_ne (digit_index_ne_of_level_ne2 (by norm_num))⟩
  exact nondegenerate_comp_equiv h (T.energy β N')

theorem pair_index_mutual_dependence (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    determinedBy (restrictTo (w.branchIndexSet Y N')) (pair2 (T.firstBranchVector β N') (T.secondBranchVector β N')) := by
  have hM := two_le_level_modulus w hY hN
  haveI : NeZero (w.cosetFiberSize Y N') := ⟨by omega⟩
  intro o o' h
  have h1 : T.firstBranchVector β N' o = T.firstBranchVector β N' o' := congrArg Prod.fst h
  have h2 : T.secondBranchVector β N' o = T.secondBranchVector β N' o' := congrArg Prod.snd h
  have e1 : (coord2 Y 0 o, coord2 (w.cosetFiberSize Y N') 1 o) = (coord2 Y 0 o', coord2 (w.cosetFiberSize Y N') 1 o') :=
    (T.energy β N').injective h1
  have e2 : (coord2 Y 0 o, coord2 (w.cosetFiberSize Y N') 2 o) = (coord2 Y 0 o', coord2 (w.cosetFiberSize Y N') 2 o') :=
    (T.energy β N').injective h2
  simp only [Prod.mk.injEq] at e1 e2
  funext ⟨m, hm⟩
  simp only [Setup2.branchIndexSet, ZeroEstimates.sourceDigitIndices, Finset.mem_insert, Finset.mem_singleton] at hm
  show o m = o' m
  rcases hm with rfl | rfl | rfl
  · have e := e1.1
    rw [FiniteProbability.coord_eq_digit_equiv hY, FiniteProbability.coord_eq_digit_equiv hY] at e
    exact (FiniteProbability.initialNodeLabel _ _).injective e
  · have e := e1.2
    rw [FiniteProbability.coord_eq_digit_equiv hM, FiniteProbability.coord_eq_digit_equiv hM] at e
    exact (FiniteProbability.initialNodeLabel _ _).injective e
  · have e := e2.2
    rw [FiniteProbability.coord_eq_digit_equiv hM, FiniteProbability.coord_eq_digit_equiv hM] at e
    exact (FiniteProbability.initialNodeLabel _ _).injective e

theorem branch_lift_local (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (i : Fin 2) : Loc (T.V β N' i) := by
  have hU := u_determined_by_coordinate_triple T β N'
  have hU' := u_alt_determined_by_coordinate_triple T β N'
  fin_cases i
  · exact (loc_coordinate_triple Y (w.cosetFiberSize Y N')).of_determined hU
  · refine (loc_coordinate_triple Y (w.cosetFiberSize Y N')).of_determined fun o o' h => ?_
    simp only [Setup2.BranchCertificate.V, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hU o o' h, hU' o o' h]

theorem branch_label_determined_by_coords (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) : determinedBy (T.integerBranchValue β N' l) (restrictTo (w.branchIndexSet Y N')) := by
  have hf := branch_determined_by_coordinate_triple T β N' l
  intro o o' h
  refine hf o o' ?_
  have g : ∀ (q k : ℕ), digitIndex q k ∈ w.branchIndexSet Y N' → coord2 q k o = coord2 q k o' := by
    intro q k hk
    have := congrFun h ⟨digitIndex q k, hk⟩
    simp only [coord2]
    exact congrArg (fun x : Fin _ => ((x : ℕ) : ZMod q)) this
  have m0 : digitIndex Y 0 ∈ w.branchIndexSet Y N' := by simp [Setup2.branchIndexSet, ZeroEstimates.sourceDigitIndices]
  have m1 : digitIndex (w.cosetFiberSize Y N') 1 ∈ w.branchIndexSet Y N' := by simp [Setup2.branchIndexSet, ZeroEstimates.sourceDigitIndices]
  have hDigitIndexMem : digitIndex (w.cosetFiberSize Y N') 2 ∈ w.branchIndexSet Y N' := by simp [Setup2.branchIndexSet, ZeroEstimates.sourceDigitIndices]
  simp only [degree_blockSum_ge, pair2, g _ _ m0, g _ _ m1, g _ _ hDigitIndexMem]

open GrowthScaleModels.UniformCoordinates in
theorem branch_partition_norm_le {K : Type} [Field K] (W : EquivariantModel K) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N']
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (l : Bool × 𝓞 L) :
    norm2 (partitionValue W (T.integerBranchValue β N' l)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * w.cosetFiberSize Y N')) := by
  have hM := two_le_level_modulus w hY hN
  haveI : NeZero (w.cosetFiberSize Y N') := ⟨by omega⟩
  set M := w.cosetFiberSize Y N' with hMDef
  have hloc := loc_coordinate_triple Y M
  have hf := branch_determined_by_coordinate_triple T β N' l
  have hYGeOne : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hH : AuxiliaryTheory.PrimeCoordinates.H (degree_blockSum_ge Y M) ≤ 2 * Real.log ((Y : ℝ) * M) := by
    have h := entropy_le_log_card2 hloc
    have hc : (Fintype.card (ZMod Y × ZMod M × ZMod M) : ℝ) = (Y : ℝ) * M * M := by
      simp [ZMod.card, mul_assoc]
    rw [hc] at h
    have e1 : Real.log ((Y : ℝ) * M * M) = Real.log Y + Real.log M + Real.log M := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have e2 : Real.log ((Y : ℝ) * M) = Real.log Y + Real.log M :=
      Real.log_mul (by positivity) (by positivity)
    rw [e1] at h
    rw [e2]
    nlinarith [Real.log_nonneg hYGeOne, Real.log_nonneg hM1]
  have e := normFromZero_partitionElement_sq (W := W) (hloc.of_determined hf)
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact (entropy_le_of_measurable hloc hf).trans hH))

theorem exists_renaming (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    ∃ g : RenamingGroup, rename2 g (T.V β N' 0) = (fun o => T.V β N' 0 o + T.V β N' 1 o) ∧
      rename2 g (T.V β N' 1) = fun o => -T.V β N' 1 o := by
  classical
  set M := w.cosetFiberSize Y N' with hMDef
  let τ : ℕ → Equiv.Perm ℕ := fun k => if k = M - 2 then Equiv.swap 1 2 else 1
  have inv : ∀ n, permuteIndex τ (permuteIndex τ n) = n := by
    rintro ⟨a, b⟩
    by_cases h : a = M - 2
    · (simp only [permuteIndex, τ, h, ↓reduceIte, Equiv.swap_apply_self]; try rfl)
    · (simp only [permuteIndex, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have fix : ∀ n ∉ ({digitIndex M 1, digitIndex M 2} : Finset CoordSlot), permuteIndex τ n = n := by
    rintro ⟨a, b⟩ hn
    by_cases h : a = M - 2
    · subst h
      have h1 : b ≠ 1 := by rintro rfl; exact hn (Finset.mem_insert_self _ _)
      have h2 : b ≠ 2 := by
        rintro rfl; exact hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (simp only [permuteIndex, τ, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h1 h2]; try rfl)
    · (simp only [permuteIndex, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  let g : RenamingGroup := ⟨permuteSample τ, ⟨_, Locality.renaming_of_involutive_permutation inv fix⟩⟩
  have hc : ∀ (q l : ℕ) (o : SampleDomain), rename2 g (coord2 q l) o = ((o (permuteIndex τ (digitIndex q l)) : ℕ) : ZMod q) := by
    intro q l o
    simp only [rename2, Function.comp, coord2, g]
    rw [Locality.permute_sample_symm_apply]
  have e1 : permuteIndex τ (digitIndex M 1) = digitIndex M 2 := by
    (simp only [permuteIndex, digitIndex, τ, ↓reduceIte, Equiv.swap_apply_left]; try rfl)
  have e2 : permuteIndex τ (digitIndex M 2) = digitIndex M 1 := by
    (simp only [permuteIndex, digitIndex, τ, ↓reduceIte, Equiv.swap_apply_right]; try rfl)
  have e0 : permuteIndex τ (digitIndex Y 0) = digitIndex Y 0 := by
    by_cases h : Y - 2 = M - 2
    · (simp only [permuteIndex, digitIndex, τ, h, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne (by norm_num : (0 : ℕ) ≠ 1) (by norm_num : (0 : ℕ) ≠ 2)]; try rfl)
    · (simp only [permuteIndex, digitIndex, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have h1 : ∀ o, coord2 M 1 (g.1.symm o) = coord2 M 2 o := by
    intro o
    have := hc M 1 o
    rw [e1] at this
    rw [show coord2 M 1 (g.1.symm o) = rename2 g (coord2 M 1) o from rfl, this]
    rfl
  have h2 : ∀ o, coord2 M 2 (g.1.symm o) = coord2 M 1 o := by
    intro o
    have := hc M 2 o
    rw [e2] at this
    rw [show coord2 M 2 (g.1.symm o) = rename2 g (coord2 M 2) o from rfl, this]
    rfl
  have h0 : ∀ o, coord2 Y 0 (g.1.symm o) = coord2 Y 0 o := by
    intro o
    have := hc Y 0 o
    rw [e0] at this
    rw [show coord2 Y 0 (g.1.symm o) = rename2 g (coord2 Y 0) o from rfl, this]
    rfl
  have hU : ∀ o, T.U β N' (g.1.symm o) = T.U' β N' o := by
    intro o
    show lift2 (w.galoisConjugateBasis β) (T.energy β N' (coord2 Y 0 (g.1.symm o), coord2 M 1 (g.1.symm o))) =
      lift2 (w.galoisConjugateBasis β) (T.energy β N' (coord2 Y 0 o, coord2 M 2 o))
    rw [h0 o, h1 o]
  have hU' : ∀ o, T.U' β N' (g.1.symm o) = T.U β N' o := by
    intro o
    show lift2 (w.galoisConjugateBasis β) (T.energy β N' (coord2 Y 0 (g.1.symm o), coord2 M 2 (g.1.symm o))) =
      lift2 (w.galoisConjugateBasis β) (T.energy β N' (coord2 Y 0 o, coord2 M 1 o))
    rw [h0 o, h2 o]
  refine ⟨g, ?_, ?_⟩
  · funext o
    show T.V β N' 0 (g.1.symm o) = T.V β N' 0 o + T.V β N' 1 o
    simp only [Setup2.BranchCertificate.V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hU]
    ring
  · funext o
    show T.V β N' 1 (g.1.symm o) = -T.V β N' 1 o
    simp only [Setup2.BranchCertificate.V, Matrix.cons_val_one, Matrix.cons_val_fin_one, hU, hU']
    ring

theorem exists_nondegenerate_mod_approx2 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') {P : Nat.Primes}
    (hP : P ∈ w.SubFamily) (hCompatible6 : Y < (P : ℕ)) {n : ℕ} (hmN : (P : ℕ) ^ n ≤ N') :
    ∃ E : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n), Uniform2 (pair2 (E 0) (E 1)) ∧
      Indep (E 1) (pair2 (T.V β N' 0) (E 0)) ∧
      ∀ i, prob (fun o => E i o ≠ w.primePowerReduction P n (T.V β N' i o)) ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
  classical
  have hM := two_le_level_modulus w hY hN
  haveI : NeZero (w.cosetFiberSize Y N') := ⟨by omega⟩
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  set M := w.cosetFiberSize Y N' with hMDef
  obtain ⟨hChoiceLeft, hChoiceRight⟩ := (Setup2.exists_nondegenerate_mod_approx2 w hP (n := n) (β := β) (T.first_branch_nondegenerate β hY hN)).choose_spec
  set E₀ := (Setup2.exists_nondegenerate_mod_approx2 w hP (n := n) (β := β) (T.first_branch_nondegenerate β hY hN)).choose
  set R₀ : SampleDomain → ZMod ((P : ℕ) ^ n) := fun o => w.primePowerReduction P n (T.U β N' o) with hR₀
  have hRDetermined : determinedBy R₀ (degree_blockSum_ge Y M) := fun o o' h => by
    simp only [hR₀]
    rw [u_determined_by_coordinate_triple T β N' o o' h]
  have hLocR : Loc R₀ := (loc_coordinate_triple Y M).of_determined hRDetermined
  obtain ⟨standardEnv, U₁, hdis, hUSub, -, hUCard, hFiniteZero⟩ :=
    FiniteProbability.exists_independent_fresh_realization (Z := fun _ : SampleDomain => ()) hLocR hChoiceLeft (FiniteProbability.indep_const_unit hChoiceLeft.1) (w.branchIndexSet Y N')
  set W := pair2 (pair2 (coord2 Y 0) (coord2 M 1)) (restrictTo U₁) with hCast2
  have hWDependsOn : DependsOn W ((({digitIndex Y 0} ∪ {digitIndex M 1}) ∪ U₁ : Finset CoordSlot) : Set CoordSlot) :=
    Locality.pair_dependsOn_support
      (Locality.pair_dependsOn_support (FiniteProbability.coord_dependsOn_singleton Y 0) (FiniteProbability.coord_dependsOn_singleton M 1))
      (Locality.restrict_dependsOn U₁)
  have hLocW : Loc W := ⟨_, hWDependsOn⟩
  have hMDigitIndexMem : digitIndex M 2 ∈ w.branchIndexSet Y N' := by simp [Setup2.branchIndexSet, ZeroEstimates.sourceDigitIndices, hMDef]
  have h2U : digitIndex M 2 ∉ U₁ := Finset.disjoint_left.1 hdis hMDigitIndexMem
  have hCoordIndepW : Indep (coord2 M 2) W := by
    refine indep_of_disjoint_supports (FiniteProbability.coord_dependsOn_singleton M 2) hWDependsOn ?_
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨⟨digit_index_ne_of_level_ne2 (by norm_num), digit_index_ne_of_level_ne2 (by norm_num)⟩, h2U⟩
  have hRDeterminedByW : determinedBy R₀ W := fun o o' h => by
    have h0 : coord2 Y 0 o = coord2 Y 0 o' := congrArg (fun x => x.1.1) h
    have h1 : coord2 M 1 o = coord2 M 1 o' := congrArg (fun x => x.1.2) h
    show w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (T.energy β N' (coord2 Y 0 o, coord2 M 1 o))) =
      w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (T.energy β N' (coord2 Y 0 o', coord2 M 1 o')))
    rw [h0, h1]
  have hZW : determinedBy (pair2 (T.V β N' 0) standardEnv) W := fun o o' h => by
    have h0 : coord2 Y 0 o = coord2 Y 0 o' := congrArg (fun x => x.1.1) h
    have h1 : coord2 M 1 o = coord2 M 1 o' := congrArg (fun x => x.1.2) h
    have ht : restrictTo U₁ o = restrictTo U₁ o' := congrArg Prod.snd h
    have hV : T.V β N' 0 o = T.V β N' 0 o' := by
      show lift2 (w.galoisConjugateBasis β) (T.energy β N' (coord2 Y 0 o, coord2 M 1 o)) =
        lift2 (w.galoisConjugateBasis β) (T.energy β N' (coord2 Y 0 o', coord2 M 1 o'))
      rw [h0, h1]
    have hE : standardEnv o = standardEnv o' := hFiniteZero o o' (by
      show (((), R₀ o), restrictTo U₁ o) = (((), R₀ o'), restrictTo U₁ o')
      rw [hRDeterminedByW o o' h, ht])
    show (T.V β N' 0 o, standardEnv o) = (T.V β N' 0 o', standardEnv o')
    rw [hV, hE]
  let G : (ZMod Y × ZMod M) × ((m : U₁) → Fin (SizedIndex.size (m : CoordSlot))) → ZMod M → ZMod ((P : ℕ) ^ n) :=
    fun v t => w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (T.energy β N' (v.1.1, t))) - w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (T.energy β N' (v.1.1, v.1.2)))
  have hG : ∀ (v : (ZMod Y × ZMod M) × ((m : U₁) → Fin (SizedIndex.size (m : CoordSlot)))) (S : Finset (ZMod ((P : ℕ) ^ n))),
      ((Finset.univ.filter fun x => G v x ∈ S).card : ℝ) / Fintype.card (ZMod M) ≤
        (S.card : ℝ) / Fintype.card (ZMod ((P : ℕ) ^ n)) + ((P : ℕ) ^ n : ℝ) / N' := by
    intro v S
    have := EnergyEquidistribution.gatherAt_energy_equidistributed T β hY hN hP hCompatible6 v.1.1 (w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (T.energy β N' (v.1.1, v.1.2)))) S
    convert this using 4
  obtain ⟨termModelEnv, hCovPos, hCovBound, hCovSpec⟩ :=
    EnergyEquidistribution.exists_independent_coupling_of_equidistributed hLocW (FiniteProbability.nondegenerate_coord hM 2) hCoordIndepW hZW G hG
  have hGEval : ∀ o, G (W o) (coord2 M 2 o) = w.primePowerReduction P n (T.V β N' 1 o) := by
    intro o
    show w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (T.energy β N' (coord2 Y 0 o, coord2 M 2 o))) -
        w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (T.energy β N' (coord2 Y 0 o, coord2 M 1 o))) = w.primePowerReduction P n (T.U' β N' o - T.U β N' o)
    rw [map_sub]
    rfl
  have hNPos2 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hYGeOne : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hm0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
  have hPrimePowRatioLe : (((P : ℕ) ^ n : ℕ) : ℝ) / ((Y * N' : ℕ) : ℝ) ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) hNPos2]
    nlinarith [mul_nonneg hm0 hNPos2.le]
  have hb1 : ((P : ℕ) ^ n : ℝ) / N' ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
    rw [div_le_div_iff_of_pos_right hNPos2]
    linarith
  refine ⟨![standardEnv, termModelEnv], ?_, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact nondegenerate_pair_iff.2 ⟨hUSub, hCovPos, (FiniteProbability.indep_of_determined_right hCovBound (snd_factors_through_pair _ _)).symm⟩
  · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using hCovBound
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact (hUCard.trans hChoiceRight).trans hPrimePowRatioLe
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine le_trans (le_of_eq ?_) (hCovSpec.trans hb1)
      refine Locality.prob_congr fun o => ?_
      rw [hGEval o]

theorem branch_pair_condition_of_box_bound (β : L ≃ₐ[ℚ] L) {S ζ' : ℝ} {n N' : ℕ} [NeZero Y] [NeZero N'] [NeZero (Y * N')] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') (hS : 1 ≤ S) (hSPowLe2 : S ^ 5 ≤ (Y : ℝ)) (hIn : w.Support2 ω) (hBoxBound7 : ω.InDyadicRange Y ζ') (hζ : ζ' ≤ 1)
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ)) :
    w.shearCompatiblePair ω S n (T.V β N') β (Y * N') := by
  have hYPos : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hTwoLeY : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hS0 : (0 : ℝ) < S := by linarith
  refine ⟨T.branch_lift_local β, ⟨T.firstBranchVector β N', T.first_branch_nondegenerate β hY hN, rfl⟩, T.exists_renaming β hY hN, ?_⟩
  intro P hP
  obtain ⟨hCompatible6, hThinUpper⟩ := hBoxBound7 P hP
  have hPMem : P ∈ w.SubFamily := hIn hP
  have hP2 : (P : ℝ) ≤ 2 * Y := by nlinarith
  have hPNatPos : 0 < (P : ℕ) := P.2.pos
  have hPPowLeTwiceYPow : ((P : ℕ) : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) hP2 n
  have hOneLeTwiceY : (1 : ℝ) ≤ 2 * Y := by linarith
  have hCastYMulN : ((Y * N' : ℕ) : ℝ) = (Y : ℝ) * N' := by push_cast; ring
  have hN' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := hCastYMulN ▸ hq
  have hNPos : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hPowProductLeYN : (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 ≤ (Y : ℝ) * N' := by rw [← pow_add]; exact hN'
  have hmN : (P : ℕ) ^ n ≤ N' := by
    have h1 : (2 * (Y : ℝ)) ^ n * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc (Y : ℝ) ≤ 2 * Y := by linarith
        _ = (2 * (Y : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (2 * (Y : ℝ)) ^ 6 := pow_le_pow_right₀ hOneLeTwiceY (by norm_num)
    have h2 : (2 * (Y : ℝ)) ^ n ≤ N' := by
      have := h1.trans hPowProductLeYN
      nlinarith
    exact_mod_cast hPPowLeTwiceYPow.trans h2
  have hTwicePrimeRatioBound : 2 * ((P : ℕ) ^ n : ℝ) / N' ≤ tau2 S := by
    have hSPowTwentyLeYPowFive : S ^ 20 ≤ (Y : ℝ) ^ 5 := by
      calc S ^ 20 ≤ S ^ 25 := pow_le_pow_right₀ hS (by norm_num)
        _ = (S ^ 5) ^ 5 := by ring
        _ ≤ (Y : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hSPowLe2 5
    have hA : 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 ≤ N' := by
      have hTwiceYPowSixEq : (2 * (Y : ℝ)) ^ 6 = 64 * Y ^ 6 := by ring
      rw [hTwiceYPowSixEq] at hPowProductLeYN
      nlinarith [pow_pos hYPos 5, pow_pos (show (0:ℝ) < 2 * Y by linarith) n]
    rw [tau2, div_le_iff₀ hNPos]
    rw [inv_pow]
    calc 2 * ((P : ℕ) : ℝ) ^ n ≤ 2 * (2 * (Y : ℝ)) ^ n := by linarith
      _ ≤ (S ^ 20)⁻¹ * N' := by
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc 2 * (2 * (Y : ℝ)) ^ n * S ^ 20 ≤ 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 :=
              mul_le_mul_of_nonneg_left hSPowTwentyLeYPowFive (by positivity)
          _ ≤ N' := hA
  obtain ⟨E, hU, hI, he⟩ := T.exists_nondegenerate_mod_approx2 β hY hN hPMem hCompatible6 hmN
  have hE : E = ![E 0, E 1] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨E, ⟨?_, fun α => (he α).trans hTwicePrimeRatioBound⟩, hI⟩
  rw [hE]
  exact nondegenerate_vec_iff_pair.2 hU

end Setup2.BranchCertificate

end ZeroEstimates.Field.Quantitative2
