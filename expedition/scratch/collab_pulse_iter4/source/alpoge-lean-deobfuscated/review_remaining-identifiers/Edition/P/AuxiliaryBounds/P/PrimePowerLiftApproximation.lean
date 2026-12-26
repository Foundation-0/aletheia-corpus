/- Reading edition
Combines probability bounds and prime power reduction identities to construct lifted
approximation data for a pair of integer observables with controlled error.
-/

module
public import P.AuxiliaryBounds.S.ShiftedHeightResidueRescaling
public import P.AuxiliaryBounds.N.NumberFieldScaleAndDefectEstimates
public import P.AuxiliaryBounds.I.InjectiveEncodingGeneralPosition
public import P.AuxiliaryBounds.B.BranchCertificateShearCompatibility
public import P.AuxiliaryBounds.M.ModularReductionKernelSplitting
public import P.AuxiliaryBounds.B.BranchCertificateHouseBounds
public import P.AuxiliaryBounds.S.ShiftedWindowExitProbability
public import P.AuxiliaryBounds.B.BranchCertificateIdealLemmas
public import P.AuxiliaryBounds.C.CosetCountingAndErrorMonotonicity
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds
public import P.AuxiliaryBounds.G.GaloisIntegerLiftBasics

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.PrimePowerLift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

theorem prob_mono9 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B := by
  unfold prob
  exact measureReal_mono (fun o ho => h o ho)

theorem prob_le_add_of_imp_or2 {A B C : SampleDomain → Prop} (h : ∀ o, A o → B o ∨ C o) : prob A ≤ prob B + prob C := by
  unfold prob
  calc pairConsistencyIndicator.real {o | A o} ≤ pairConsistencyIndicator.real ({o | B o} ∪ {o | C o}) := measureReal_mono (fun o ho => h o ho)
    _ ≤ pairConsistencyIndicator.real {o | B o} + pairConsistencyIndicator.real {o | C o} := measureReal_union_le _ _

def weakenError {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n : ℕ} {v : ℤ} {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)}
    {I₀ : Finset CoordSlot} {L L' : SampleDomain → ℤ} {η η' : ℝ} (M : ShearLiftData W n v firstCoord secondCoord I₀ L L' η) (h : η ≤ η') :
    ShearLiftData W n v firstCoord secondCoord I₀ L L' η' :=
  { M with controlled_approx_of_same_point := M.controlled_approx_of_same_point.trans h, hApproxBound2 := M.hApproxBound2.trans h, hAdditionalBound2 := M.hAdditionalBound2.trans h }

theorem mul_p_reduced_val_eq (p n : ℕ) [NeZero p] (y : ZMod (p ^ (n + 1))) :
    (p : ZMod (p ^ (n + 1))) * ((((y.val : ℕ) : ZMod (p ^ n)).val : ℕ) : ZMod (p ^ (n + 1))) =
      (p : ZMod (p ^ (n + 1))) * y := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val y, ← Nat.mod_add_div y.val (p ^ n)]
  have h0 : (p : ZMod (p ^ (n + 1))) * ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) = 0 := by
    rw [← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
  rw [Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc, h0, zero_mul, add_zero]

theorem reduce_add_mul_sub_eq (p n : ℕ) [NeZero p] (a y : ZMod (p ^ (n + 1))) (v : ℤ) :
    (((a + (v : ZMod (p ^ (n + 1))) * y).val : ℕ) : ZMod (p ^ n)) - (v : ZMod (p ^ n)) * ((y.val : ℕ) : ZMod (p ^ n)) =
      ((a.val : ℕ) : ZMod (p ^ n)) := by
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  simp only [ZMod.natCast_val]
  rw [ZMod.cast_add hd, ZMod.cast_mul hd, ZMod.cast_intCast hd]
  ring

end ZeroEstimates.Field.Quantitative2.PrimePowerLift

namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates.Field

namespace Setup2.BranchCertificate
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ}
  (T : w.BranchCertificate ω Y ζ)


theorem nonempty_lifted_approximation (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ} {P : Nat.Primes} {n : ℕ}
    (hIn : w.Support2 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (hY : 2 ≤ Y) (hN : 2 ≤ N') (hCompatible6 : Y < (P : ℕ))
    (hPLeYAddH : (P : ℕ) ≤ 2 * Y) (hQ : (P : ℕ) ^ (n + 1) ≤ Y * N') (hS : 100 ≤ S) (hc : w.supportedSet ^ 10 ≤ S)
    (hζ : ζ ≤ S⁻¹ ^ 300) {E : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n)}
    (hE : w.Bounds5 P n (LocalEstimates10.totalLocalDefect P n N') E (T.V β N')) (hτ : w.branchResidueError S P n Y N' ≤ 1) {u : 𝓞 L}
    (hu : NumberField.house (u : L) ≤ 3 * w.supportedSet ^ 2 * w.branchBoxWidth Y S) :
    Nonempty (ShearLiftData (w.core P).W' n (T.normalizedBranchResidue P n (false, u)) (E 0) (T.rescale6 P n (E 1)) (w.branchIndexSet Y N')
      (T.integerBranchValue β N' (false, u)) (T.integerBranchValue β N' (true, u + T.u P)) (w.branchEntropyError S P n Y N')) := by
  classical
  have hPIn : P ∈ w.SubFamily := hIn hP
  have hP0 : 0 < (P : ℕ) := P.2.pos
  haveI : NeZero (P : ℕ) := ⟨hP0.ne'⟩
  have hPPowSuccPos : 0 < (P : ℕ) ^ (n + 1) := pow_pos hP0 _
  have hOneLeY : 1 ≤ Y := by omega
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = Y * N' / (P : ℕ) ^ (n + 1) := ⟨_, rfl⟩
  have hQuotientPos : 0 < c₁ := hc₁ ▸ Nat.div_pos hQ hPPowSuccPos
  haveI : NeZero c₁ := ⟨hQuotientPos.ne'⟩
  have hcle : c₁ * (P : ℕ) ^ (n + 1) ≤ Y * N' := hc₁ ▸ Nat.div_mul_le_self _ _
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.mpr (w.galoisConjugateBasis β).index_nonempty
  obtain ⟨ρ', hInt, totalDepth, iN, enc, hEncSpec⟩ := ModularSplitting.exists_splitting_of_ker_le_range w β hPIn n c₁
  obtain ⟨lowerLift, hLowerLiftDef⟩ : ∃ f : SampleDomain → 𝓞 L, f = T.affineBranchValue β N' (false, u) := ⟨_, rfl⟩
  obtain ⟨Lt, hUpperLiftDef⟩ : ∃ f : SampleDomain → 𝓞 L, f = T.affineBranchValue β N' (true, u + T.u P) := ⟨_, rfl⟩
  have hLiftExtendRestrict : ∀ (l : Bool × 𝓞 L) (o : SampleDomain),
      T.affineBranchValue β N' l (extend2 (w.branchIndexSet Y N') (restrictTo (w.branchIndexSet Y N') o)) = T.affineBranchValue β N' l o := by
    intro l o
    exact (integerRingEncoding L).injective (T.branch_label_determined_by_coords β hY hN l _ o (restrict_extend _ _))
  obtain ⟨copyMap, hCopyMapDef⟩ : ∃ f : 𝓞 L → ResidueVector w.D (c₁ * (P : ℕ) ^ (n + 1)),
      f = coordReduce (w.galoisConjugateBasis β) (c₁ * (P : ℕ) ^ (n + 1)) := ⟨_, rfl⟩
  have hiv : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.galoisConjugateBasis β).repr z j ∧
      (w.galoisConjugateBasis β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → lift2 (w.galoisConjugateBasis β) (copyMap z) = z := by
    intro z hz
    refine (w.galoisConjugateBasis β).ext_elem fun j => ?_
    rw [ZeroEstimates.Field.repr_integerLift, hCopyMapDef]
    simp only [coordReduce]
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt (hz j).1 (hz j).2
  obtain ⟨rhoCoord, hRhoCoordDef⟩ : ∃ f : 𝓞 L → ρ', f = fun z => (enc.symm (copyMap z)).2 := ⟨_, rfl⟩
  have hReprBoundsImp : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.galoisConjugateBasis β).repr z j ∧
      (w.galoisConjugateBasis β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → enc (w.primePowerReduction P (n + 1) z, rhoCoord z) = copyMap z := by
    intro z hz
    have h := hEncSpec (enc.symm (copyMap z)).1 (enc.symm (copyMap z)).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply, hiv z hz] at h
    rw [h, hRhoCoordDef]
    exact Equiv.apply_symm_apply enc (copyMap z)
  obtain ⟨dec, hDecDef⟩ : ∃ f : ZMod ((P : ℕ) ^ (n + 1)) × ρ' → ℤ,
      f = fun ar => integerRingEncoding L (lift2 (w.galoisConjugateBasis β) (enc ar)) := ⟨_, rfl⟩
  have hReprBoundsImp2 : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.galoisConjugateBasis β).repr z j ∧
      (w.galoisConjugateBasis β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → dec (w.primePowerReduction P (n + 1) z, rhoCoord z) = integerRingEncoding L z := by
    intro z hz
    rw [hDecDef]
    simp only
    rw [hReprBoundsImp z hz, hiv z hz]
  have hDecInjective : Function.Injective dec := by
    intro a b h
    rw [hDecDef] at h
    exact enc.injective (ZeroEstimates.Field.integerLift_injective (w.galoisConjugateBasis β) ((integerRingEncoding L).injective h))
  have hGatherUpperEq : ∀ o, w.primePowerReduction P (n + 1) (Lt o) = w.primePowerReduction P (n + 1) (lowerLift o) +
      ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) *
        ((((T.normalizedReducedDifference β N' P n o).val : ℕ) : ZMod ((P : ℕ) ^ n)).val : ZMod ((P : ℕ) ^ (n + 1))) := by
    intro o
    rw [PrimePowerLift.mul_p_reduced_val_eq, hUpperLiftDef, hLowerLiftDef, T.gather_branch_eq β hIn hP hn, T.gather_branch_eq β hIn hP hn, T.certificateBoxes_true_shift hIn hP hn]
    ring
  obtain ⟨good, hGoodDef⟩ : ∃ g : SampleDomain → Prop, g = fun o => ∀ j,
      (0 ≤ (w.galoisConjugateBasis β).repr (lowerLift o) j ∧ (w.galoisConjugateBasis β).repr (lowerLift o) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) ∧
      (0 ≤ (w.galoisConjugateBasis β).repr (Lt o) j ∧ (w.galoisConjugateBasis β).repr (Lt o) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) :=
    ⟨_, rfl⟩
  obtain ⟨φ, hPhiDef⟩ : ∃ f : ((m : w.branchIndexSet Y N') → Fin (SizedIndex.size (m : CoordSlot))) →
      ZMod ((P : ℕ) ^ (n + 1)) × ZMod ((P : ℕ) ^ n) × ρ' × ρ',
      f = fun x => (w.primePowerReduction P (n + 1) (lowerLift (extend2 _ x)),
        (((T.normalizedReducedDifference β N' P n (extend2 _ x)).val : ℕ) : ZMod ((P : ℕ) ^ n)),
        rhoCoord (lowerLift (extend2 _ x)), rhoCoord (Lt (extend2 _ x))) := ⟨_, rfl⟩
  obtain ⟨goodSet, hGoodSetDef⟩ : ∃ G : Set ((m : w.branchIndexSet Y N') → Fin (SizedIndex.size (m : CoordSlot))),
      G = {x | good (extend2 _ x)} := ⟨_, rfl⟩
  have hGoodReprBounds : ∀ x ∈ goodSet, ∀ j,
      (0 ≤ (w.galoisConjugateBasis β).repr (lowerLift (extend2 _ x)) j ∧
        (w.galoisConjugateBasis β).repr (lowerLift (extend2 _ x)) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) ∧
      (0 ≤ (w.galoisConjugateBasis β).repr (Lt (extend2 _ x)) j ∧
        (w.galoisConjugateBasis β).repr (Lt (extend2 _ x)) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) := by
    intro x hx
    rw [hGoodSetDef, Set.mem_setOf_eq, hGoodDef] at hx
    exact hx
  have hφ : Set.InjOn φ goodSet := by
    intro x hx x' hx' h
    have hx1 := hGoodReprBounds x hx
    have hx2 := hGoodReprBounds x' hx'
    rw [hPhiDef] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hLowerLiftEq : lowerLift (extend2 _ x) = lowerLift (extend2 _ x') := by
      apply (integerRingEncoding L).injective
      rw [← hReprBoundsImp2 _ (fun j => (hx1 j).1), ← hReprBoundsImp2 _ (fun j => (hx2 j).1), h1, h3]
    have hUpperLiftEq : Lt (extend2 _ x) = Lt (extend2 _ x') := by
      apply (integerRingEncoding L).injective
      rw [← hReprBoundsImp2 _ (fun j => (hx1 j).2), ← hReprBoundsImp2 _ (fun j => (hx2 j).2), hGatherUpperEq, hGatherUpperEq, h1, h2, h4]
    rw [hLowerLiftDef] at hLowerLiftEq
    rw [hUpperLiftDef] at hUpperLiftEq
    have := BranchCertificateLemmas.branchIndex_eq_of_degree_eq T β hY hN hP u hLowerLiftEq hUpperLiftEq
    rwa [restrict_extend, restrict_extend] at this
  obtain ⟨ℓ, hEllDef⟩ : ∃ f : ((m : w.branchIndexSet Y N') → Fin (SizedIndex.size (m : CoordSlot))) → ℤ,
      f = fun x => integerRingEncoding L (lowerLift (extend2 _ x)) := ⟨_, rfl⟩
  obtain ⟨upperCode, hUpperCodeDef⟩ : ∃ f : ((m : w.branchIndexSet Y N') → Fin (SizedIndex.size (m : CoordSlot))) → ℤ,
      f = fun x => integerRingEncoding L (Lt (extend2 _ x)) := ⟨_, rfl⟩
  have hℓ : ∀ x ∈ goodSet, ℓ x = dec ((φ x).1, (φ x).2.2.1) := by
    intro x hx
    rw [hEllDef, hPhiDef]
    exact (hReprBoundsImp2 _ fun j => (hGoodReprBounds x hx j).1).symm
  have hUpperCodeEqDec : ∀ x ∈ goodSet, upperCode x = dec ((φ x).1 + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) *
      (((φ x).2.1.val : ℕ) : ZMod ((P : ℕ) ^ (n + 1))), (φ x).2.2.2) := by
    intro x hx
    rw [hUpperCodeDef, hPhiDef]
    simp only
    rw [← hGatherUpperEq]
    exact (hReprBoundsImp2 _ fun j => (hGoodReprBounds x hx j).2).symm
  have hIndexCardBound := CountingBounds.card_digit_functions_eq w hY hN
  have hcard : Fintype.card (ZMod ((P : ℕ) ^ (n + 1)) × ZMod ((P : ℕ) ^ n) × ρ' × ρ') ≤
      Fintype.card ((m : w.branchIndexSet Y N') → Fin (SizedIndex.size (m : CoordSlot))) := by
    have hr : Fintype.card ρ' * (P : ℕ) ^ (n + 1) = (c₁ * (P : ℕ) ^ (n + 1)) ^ Fintype.card w.D := by
      have h := Fintype.card_congr enc
      rw [Fintype.card_prod, ZMod.card, Setup2.card_copy_sum] at h
      rw [mul_comm]
      exact h
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, hIndexCardBound]
    exact CountingBounds.prime_power_count_le hd hOneLeY hCompatible6 hr hcle
  have hESpec := T.bounds_digitPair β hIn hP hn hE
  have hPairNondeg : Uniform2 (pair2 (E 0) (T.rescale6 P n (E 1))) := by
    have := nondegenerate_comp_equiv hESpec.1 (piFinTwoEquiv fun _ => ZMod ((P : ℕ) ^ n))
    exact this
  have hExtendRestrictEq : ∀ (i : Fin 2) (o : SampleDomain),
      T.coordPair β N' P n i (extend2 (w.branchIndexSet Y N') (restrictTo (w.branchIndexSet Y N') o)) = T.coordPair β N' P n i o :=
    fun i o => apply_extend_restrict (T.digitPair_dependsOn β hY hN i) o
  have hPairErrorBound : prob (fun o => (E 0 o, T.rescale6 P n (E 1) o) ≠
      ((((φ (restrictTo (w.branchIndexSet Y N') o)).1.val : ℕ) : ZMod ((P : ℕ) ^ n)) -
        ((T.normalizedBranchResidue P n (false, u) : ℤ) : ZMod ((P : ℕ) ^ n)) * (φ (restrictTo (w.branchIndexSet Y N') o)).2.1,
        (φ (restrictTo (w.branchIndexSet Y N') o)).2.1)) ≤ 2 * LocalEstimates10.totalLocalDefect P n N' := by
    have h0 := hESpec.2 0
    have h1 := hESpec.2 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    calc _ ≤ prob (fun o => E 0 o ≠ project2 ((P : ℕ) ^ n) (T.coordPair β N' P n 0) o) +
          prob (fun o => T.rescale6 P n (E 1) o ≠ project2 ((P : ℕ) ^ n) (T.coordPair β N' P n 1) o) := by
          apply PrimePowerLift.prob_le_add_of_imp_or2
          intro o ho
          by_contra hNonzero
          push_neg at hNonzero
          apply ho
          rw [hNonzero.1, hNonzero.2, hPhiDef]
          simp only [project2]
          rw [← hExtendRestrictEq 0 o, ← hExtendRestrictEq 1 o]
          simp only [Setup2.BranchCertificate.coordPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Int.cast_natCast]
          rw [hLowerLiftDef, T.gather_branch_eq β hIn hP hn, PrimePowerLift.reduce_add_mul_sub_eq]
      _ ≤ LocalEstimates10.totalLocalDefect P n N' + LocalEstimates10.totalLocalDefect P n N' := add_le_add h0 h1
      _ = 2 * LocalEstimates10.totalLocalDefect P n N' := by ring
  have hOutsideGoodBound : prob (fun o => restrictTo (w.branchIndexSet Y N') o ∉ goodSet) ≤
      2 * Fintype.card w.D * (2 * (4 * w.supportedSet ^ 7 * S⁻¹ ^ 200) + ((P : ℕ) ^ (n + 1) : ℕ) / ((Y : ℝ) * N')) := by
    have hb := ShiftedWindowBounds.prob_coords_out_of_window_le T β hY hN hPPowSuccPos hQ (t := 4 * w.supportedSet ^ 7 * S⁻¹ ^ 200) (u := u)
      (u' := u + T.u P) (fun o j => BranchCertificateBounds.repr_frame_product_small T β hP hY hN hS hζ hu o j)
    rw [← hc₁] at hb
    refine le_trans (PrimePowerLift.prob_mono9 ?_) hb
    intro o ho hg
    apply ho
    rw [hGoodSetDef, Set.mem_setOf_eq, hGoodDef, hLowerLiftDef, hUpperLiftDef]
    beta_reduce
    rw [hLiftExtendRestrict, hLiftExtendRestrict]
    exact hg
  have hLocalDefectNonneg : 0 ≤ LocalEstimates10.totalLocalDefect P n N' := by unfold LocalEstimates10.totalLocalDefect; positivity
  have hCombinedErrorBound : 4 * LocalEstimates10.totalLocalDefect P n N' + 2 * prob (fun o => restrictTo (w.branchIndexSet Y N') o ∉ goodSet) ≤ w.branchResidueError S P n Y N' := by
    unfold Setup2.branchResidueError
    push_cast at hOutsideGoodBound ⊢
    nlinarith [hOutsideGoodBound]
  have hτ' : 4 * LocalEstimates10.totalLocalDefect P n N' + 2 * prob (fun o => restrictTo (w.branchIndexSet Y N') o ∉ goodSet) ≤ 1 := hCombinedErrorBound.trans hτ
  obtain ⟨M⟩ := GeneralPosition2.exists_quantitative_witness (w.core P).W' hPairNondeg φ hφ hcard ℓ upperCode dec hDecInjective hℓ hUpperCodeEqDec (T.normalizedBranchResidue P n (false, u)) hLocalDefectNonneg hPairErrorBound hτ'
  have hf1 : (fun o => ℓ (restrictTo (w.branchIndexSet Y N') o)) = T.integerBranchValue β N' (false, u) := by
    funext o
    rw [hEllDef, hLowerLiftDef]
    beta_reduce
    rw [hLiftExtendRestrict]
    rfl
  have hf2 : (fun o => upperCode (restrictTo (w.branchIndexSet Y N') o)) = T.integerBranchValue β N' (true, u + T.u P) := by
    funext o
    rw [hUpperCodeDef, hUpperLiftDef]
    beta_reduce
    rw [hLiftExtendRestrict]
    rfl
  rw [hf1, hf2] at M
  refine ⟨PrimePowerLift.weakenError M ?_⟩
  have hM1 : 1 ≤ w.cosetFiberSize Y N' := by
    unfold Setup2.cosetFiberSize
    rw [Nat.one_le_div_iff (by omega)]
    calc Y ≤ Y * N' := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ (Y * N') ^ Fintype.card w.D := Nat.le_self_pow (by omega) _
  unfold Setup2.branchEntropyError
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply CountingBounds.approximationError_mono (by have := prob_nonneg (fun o => restrictTo (w.branchIndexSet Y N') o ∉ goodSet); positivity) hCombinedErrorBound
  · have := Real.log_natCast_nonneg (Fintype.card ((m : w.branchIndexSet Y N') → Fin (SizedIndex.size (m : CoordSlot))))
    linarith
  · rw [hIndexCardBound]
    linarith [CountingBounds.log_cast_mul_sq_le hOneLeY hM1]

end Setup2.BranchCertificate

end ZeroEstimates.Field.Quantitative2
