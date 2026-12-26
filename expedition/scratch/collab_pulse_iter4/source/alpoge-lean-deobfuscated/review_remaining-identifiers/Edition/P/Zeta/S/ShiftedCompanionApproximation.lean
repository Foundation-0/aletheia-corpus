/- Reading edition
Defines a shifted companion sum and auxiliary projection for local sequence covers,
proving joint nondegeneracy, approximation to the target upper companion, and logarithmic
cardinality bounds.
-/

module

public import P.Zeta.P.PairedShiftConstructionsAndBudget
public import P.Zeta.P.PairedSetupShiftLiftDecomposition

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.ShiftedCompanionApprox

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def shiftedCompanionSum (E : ZeroDensityData2 L) {ι κ : Type} (matrixBlock : κ → ι) (r : ℕ) {q q' : ℕ} (X : κ → SampleDomain → ResidueVector E.w.D q)
    (blockPoints : ι → SampleDomain → ResidueVector E.w.D q') (k₁ : κ) : SampleDomain → ResidueVector E.w.D (E.P ^ r) :=
  fun o => E.upper_companion r (blockPoints (matrixBlock k₁)) o + E.upper_companion r (E.shiftByLift matrixBlock X blockPoints k₁) o

def outerResidues (E : ZeroDensityData2 L) {ι κ : Type} (matrixBlock : κ → ι) (r : ℕ) {q q' : ℕ} (X : κ → SampleDomain → ResidueVector E.w.D q)
    (blockPoints : ι → SampleDomain → ResidueVector E.w.D q') (k₁ : κ) :
    SampleDomain → (κ → ResidueVector E.w.D q) × ({b : ι // b ≠ matrixBlock k₁} → ResidueVector E.w.D (E.P ^ r)) :=
  fun o => (fun k => E.shiftByLift matrixBlock X blockPoints k o, fun b => E.upper_companion r (blockPoints b.1) o)

theorem initialNodeLabel (E : ZeroDensityData2 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (matrixBlock : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q)
    (blockPoints : ι → SampleDomain → ResidueVector E.w.D q') (integerShift : ℕ) (hF : E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints) (r : ℕ)
    (hr : E.P ^ r ∣ q') (hRLeZCube2 : (r : ℝ) ≤ E.Z ^ 3) (k₁ : κ) :
    Uniform2 (pair2 (shiftedCompanionSum E matrixBlock r X blockPoints k₁) (outerResidues E matrixBlock r X blockPoints k₁)) ∧
      prob (fun o => E.upper_companion r (X k₁) o ≠ shiftedCompanionSum E matrixBlock r X blockPoints k₁ o) ≤ E.sc.τ / 32 ∧
      partitionValue E.w.W (pair2 (shiftedCompanionSum E matrixBlock r X blockPoints k₁) (outerResidues E matrixBlock r X blockPoints k₁)) = E.reducedPairPartition matrixBlock (E.P ^ r) X blockPoints ∧
      Loc (E.upper_companion r (X k₁)) ∧
      Real.log (Fintype.card (ResidueVector E.w.D (E.P ^ r))) ≤ E.Z ^ 4 ∧
      Real.log (Fintype.card ((κ → ResidueVector E.w.D q) × ({b : ι // b ≠ matrixBlock k₁} → ResidueVector E.w.D (E.P ^ r)))) ≤
        2 * E.Z ^ (integerShift + 4) := by
  classical
  have hV := ZetaTheory.PairedSumDecoupling.coordinateVectors E matrixBlock m q q' X blockPoints integerShift hF
  set b₀ := matrixBlock k₁ with hb₀
  have hρ : ∀ {n : ℕ} (x : ResidueVector E.w.D n) (j : E.w.D),
      ZeroEstimates.Field.coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ r) (ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) x) j = (((x j).val : ℤ) : ZMod (E.P ^ r)) := by
    intro n x j
    show (((E.w.galoisConjugateBasis 1).repr (ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) x) j : ℤ) : ZMod (E.P ^ r)) = _
    rw [ZeroEstimates.Field.lift2, Module.Basis.repr_sum_self]
  let φ : ResidueVector E.w.D q' →+ ResidueVector E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom hr (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  have hφ : ∀ x : ResidueVector E.w.D q', ZeroEstimates.Field.coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ r) (ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) x) = φ x := by
    intro x
    funext j
    rw [hρ]
    show (((x j).val : ℤ) : ZMod (E.P ^ r)) = ZMod.castHom hr (ZMod (E.P ^ r)) (x j)
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]
  have hPhiSurj : Function.Surjective φ := by
    intro z
    have hs := ZMod.ringHom_surjective (ZMod.castHom hr (ZMod (E.P ^ r)))
    refine ⟨fun j => Classical.choose (hs (z j)), funext fun j => ?_⟩
    exact Classical.choose_spec (hs (z j))
  let h : (ι → ResidueVector E.w.D q') × (κ → ResidueVector E.w.D q) →+
      ResidueVector E.w.D (E.P ^ r) × ((κ → ResidueVector E.w.D q) × ({b : ι // b ≠ b₀} → ResidueVector E.w.D (E.P ^ r))) :=
    { toFun := fun z => (ZeroEstimates.Field.coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ r) (ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) (z.1 b₀)),
        (z.2, fun b => ZeroEstimates.Field.coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ r) (ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) (z.1 b.1))))
      map_zero' := by
        simp only [hφ, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero] <;> rfl
      map_add' := by
        intro z z'
        simp only [hφ, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Prod.mk_add_mk] <;> rfl }
  have hSurj2 : Function.Surjective h := by
    rintro ⟨e, a, w⟩
    let g := Function.surjInv hPhiSurj
    let extendedLabels : ι → ResidueVector E.w.D q' := fun b => if hb : b = b₀ then g e else g (w ⟨b, hb⟩)
    refine ⟨(extendedLabels, a), ?_⟩
    show (ZeroEstimates.Field.coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ r) (ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) (extendedLabels b₀)),
        (a, fun b => ZeroEstimates.Field.coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ r) (ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) (extendedLabels b.1)))) = (e, a, w)
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show ZeroEstimates.Field.coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ r) (ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) (extendedLabels b₀)) = e
      rw [hφ]
      simp only [extendedLabels, dif_pos rfl]
      exact Function.surjInv_eq hPhiSurj e
    · funext b
      show ZeroEstimates.Field.coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ r) (ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) (extendedLabels b.1)) = w b
      rw [hφ]
      simp only [extendedLabels, dif_neg b.2]
      exact Function.surjInv_eq hPhiSurj _
  let c : (κ → ResidueVector E.w.D q) → ResidueVector E.w.D (E.P ^ r) := fun a =>
    ZeroEstimates.Field.coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ r) (ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) (a k₁))
  let g2 : ResidueVector E.w.D (E.P ^ r) × ((κ → ResidueVector E.w.D q) × ({b : ι // b ≠ b₀} → ResidueVector E.w.D (E.P ^ r))) ≃
      ResidueVector E.w.D (E.P ^ r) × ((κ → ResidueVector E.w.D q) × ({b : ι // b ≠ b₀} → ResidueVector E.w.D (E.P ^ r))) :=
    { toFun := fun z => (z.1 + c z.2.1, z.2)
      invFun := fun z => (z.1 - c z.2.1, z.2)
      left_inv := fun z => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (sub_add_cancel _ _) rfl }
  have hNondegComp := Uniform2.comp hV.1 (uniform_fibers_surjective_add_hom h hSurj2)
  have hApplied := nondegenerate_comp_equiv hNondegComp g2
  have hPairEq : pair2 (shiftedCompanionSum E matrixBlock r X blockPoints k₁) (outerResidues E matrixBlock r X blockPoints k₁) =
      fun o => g2 (h ((fun b => blockPoints b o), fun k => E.shiftByLift matrixBlock X blockPoints k o)) := rfl
  have hNondegK1 : Uniform2 (X k₁) := (nondegenerate_family_iff.1 (nondegenerate_fst_of_pair hF.2.2.1)).1 k₁
  have hLogCard : ∀ (n : ℕ) [NeZero n], Real.log (Fintype.card (ResidueVector E.w.D n)) = Fintype.card E.w.D * Real.log n := by
    intro n _
    rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow, ZMod.card]
  have hLogPNonneg : 0 ≤ Real.log (E.P : ℝ) := Real.log_natCast_nonneg _
  have hCardLogLeZ : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have hZPos : 0 < E.Z := by linarith [E.hundred_le]
    rw [← Real.log_pow]
    have hP0 : (0 : ℝ) < E.P := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) E.primeBound)
    refine (Real.log_le_log (pow_pos hP0 _) E.pow_le).trans ?_
    exact (Real.log_le_sub_one_of_pos hZPos).trans (by linarith)
  have hLogCardLe : Real.log (Fintype.card (ResidueVector E.w.D (E.P ^ r))) ≤ E.Z ^ 4 := by
    rw [hLogCard, Nat.cast_pow, Real.log_pow]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    calc (Fintype.card E.w.D : ℝ) * (r * Real.log (E.P : ℝ)) = r * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ E.Z ^ 3 * E.Z := mul_le_mul hRLeZCube2 hCardLogLeZ (mul_nonneg (Nat.cast_nonneg _) hLogPNonneg)
          (pow_nonneg (by linarith [E.hundred_le]) 3)
      _ = E.Z ^ 4 := by ring
  refine ⟨by rw [hPairEq]; exact hApplied, (hV.2 k₁).2.2 r, ?_, hNondegK1.1.comp (fun x => ZeroEstimates.Field.coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ r) (ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) x)), hLogCardLe, ?_⟩
  ·
    unfold ZeroDensityData2.reducedPairPartition
    apply partitionElement_eq_of_refines
    · intro o o' he
      have hb := congrArg Prod.fst he
      have ha := congrArg Prod.snd he
      refine Prod.ext ?_ (Prod.ext ha ?_)
      · have h1 : E.upper_companion r (blockPoints b₀) o = E.upper_companion r (blockPoints b₀) o' := congrFun hb b₀
        have h2 : E.upper_companion r (E.shiftByLift matrixBlock X blockPoints k₁) o = E.upper_companion r (E.shiftByLift matrixBlock X blockPoints k₁) o' :=
          congrArg (fun z => ZeroEstimates.Field.coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ r) (ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) z)) (congrFun ha k₁)
        show E.upper_companion r (blockPoints b₀) o + E.upper_companion r (E.shiftByLift matrixBlock X blockPoints k₁) o =
          E.upper_companion r (blockPoints b₀) o' + E.upper_companion r (E.shiftByLift matrixBlock X blockPoints k₁) o'
        rw [h1, h2]
      · funext b
        exact congrFun hb b.1
    · intro o o' he
      have hE := congrArg Prod.fst he
      have hA := congrArg (fun z => z.2.1) he
      have hR := congrArg (fun z => z.2.2) he
      refine Prod.ext (funext fun b => ?_) hA
      by_cases hb : b = b₀
      · subst hb
        have h2 : E.upper_companion r (E.shiftByLift matrixBlock X blockPoints k₁) o = E.upper_companion r (E.shiftByLift matrixBlock X blockPoints k₁) o' :=
          congrArg (fun z => ZeroEstimates.Field.coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ r) (ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) z)) (congrFun hA k₁)
        have hSumEq : E.upper_companion r (blockPoints b₀) o + E.upper_companion r (E.shiftByLift matrixBlock X blockPoints k₁) o =
            E.upper_companion r (blockPoints b₀) o' + E.upper_companion r (E.shiftByLift matrixBlock X blockPoints k₁) o' := hE
        rw [h2] at hSumEq
        exact add_right_cancel hSumEq
      · exact congrFun hR ⟨b, hb⟩
  ·
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Fintype.card_fun (α := κ) (β := ResidueVector E.w.D q),
      Fintype.card_fun (α := {b : ι // b ≠ b₀}) (β := ResidueVector E.w.D (E.P ^ r)), Nat.cast_pow, Nat.cast_pow,
      Real.log_pow, Real.log_pow]
    have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
    have hq : (Fintype.card κ : ℝ) * Real.log (Fintype.card (ResidueVector E.w.D q)) ≤ E.Z ^ integerShift := by
      rw [hLogCard]
      have := hF.2.2.2.2.2.1
      unfold ZeroDensityData2.entropyBudget at this
      linarith [mul_assoc (Fintype.card κ : ℝ) (Fintype.card E.w.D) (Real.log q)]
    have hsub : (Fintype.card {b : ι // b ≠ b₀} : ℝ) ≤ E.Z ^ integerShift :=
      (Nat.cast_le.2 (Fintype.card_subtype_le _)).trans hF.2.2.2.1
    have hs : (Fintype.card {b : ι // b ≠ b₀} : ℝ) * Real.log (Fintype.card (ResidueVector E.w.D (E.P ^ r))) ≤
        E.Z ^ (integerShift + 4) := by
      rw [pow_add]
      exact mul_le_mul hsub hLogCardLe (Real.log_natCast_nonneg _) (by positivity)
    have h4 : E.Z ^ integerShift ≤ E.Z ^ (integerShift + 4) := pow_le_pow_right₀ hOneLeZ (by omega)
    linarith

end ZetaTheory.ShiftedCompanionApprox

end
