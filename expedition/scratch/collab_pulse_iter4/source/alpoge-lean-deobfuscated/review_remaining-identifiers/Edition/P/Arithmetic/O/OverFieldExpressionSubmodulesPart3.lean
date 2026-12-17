/- Reading edition
Sets up the polynomial submodule attached to an expression, its membership criterion and
meet behaviour, a zeroth-coordinate Witt substitution, Frobenius-fixed coefficients, and
proves a Frobenius power stage step.
-/

import P.Arithmetic.N.NullMembershipReductionStatementsPart3
import P.Arithmetic.T.TranslatedWittPowerMembershipPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.PrimeSelectionBound ConstantTuple2.IndexSet ConstantTuple2.CoverStage
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

section cmFieldPropertiesProof
variable {L V : Type} [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → ResidueClosureWittVectors p}

variable (p dep N y) in
private def satisfying (w : AuxiliaryTheory.CoordinateModels.LatticeExpression (Constraint L V)) : Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep) :=
  (expressionSubspace p dep N y w).map (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype

private theorem mem_satisfying_iff {w : AuxiliaryTheory.CoordinateModels.LatticeExpression (Constraint L V)} {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep} :
    Q ∈ satisfying p dep N y w ↔ satisfiesExpression p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

private theorem satisfying_inf (w w' : AuxiliaryTheory.CoordinateModels.LatticeExpression (Constraint L V)) :
    satisfying p dep N y (w ⊓ w') = satisfying p dep N y w ⊔ satisfying p dep N y w' :=
  Submodule.map_sup _ _ _

private theorem mem_satisfying_join_expressions {w : AuxiliaryTheory.CoordinateModels.LatticeExpression (Constraint L V)} {l : List (AuxiliaryTheory.CoordinateModels.LatticeExpression (Constraint L V))}
    {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep} (h : Q ∈ satisfying p dep N y w) (hl : ∀ x ∈ l, Q ∈ satisfying p dep N y x) :
    Q ∈ satisfying p dep N y (.joinExpressions w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := mem_satisfying_iff.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := mem_satisfying_iff.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact mem_satisfying_iff.2 ⟨h1, h2, h3⟩

private theorem mem_satisfying_translation_atom {v : V} {T : Finset L} {θ : ℝ} {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep}
    (h : Q ∈ truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N) (hQ : Q ∈ translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p) (y v) (indicatorWeight2 T) (θ * N)) :
    Q ∈ satisfying p dep N y (.atom (.t v T θ)) :=
  mem_satisfying_iff.2 ⟨h, hQ⟩
end cmFieldPropertiesProof

private theorem translate_zeroth_coord {L : Type} {dep : L → ℕ} {p : ℕ} [Fact p.Prime] (y : CoordinateFamily p L (PrimeCoordinates.PrimeFieldClosure p)) (l : L)
    (h : 0 < dep l) : translateWitt dep (PrimeCoordinates.PrimeFieldClosure p) y (X (zeroCoordIndex10 l h)) = C ((y l).coeff 0) + X (zeroCoordIndex10 l h) := by
  rw [translateWitt, ev, aeval_X]
  show ((CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep) y + wittVariables p dep (PrimeCoordinates.PrimeFieldClosure p) : CoordinateFamily p L _) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, witt_variables_coeff_zero11 l h]
  rfl

private theorem coeff_zero_pow_of_frobenius_fixed {p : ℕ} [Fact p.Prime] {w : ResidueClosureWittVectors p} (hw : WittVector.frobenius w = w) (j : ℕ) :
    w.coeff 0 ^ p ^ j = w.coeff 0 := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ← WittVector.coeff_frobenius_charP, hw]

theorem copied_frobenius_power_estimate [Size2] : CopiedFrobeniusPowerEstimate := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N i gg E A hAuxCond _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < coordinateDepth ι κ Unit (m + 1) s (.inl (pl i)) := Nat.succ_pos m
  have h0 : 0 < coordinateDepth ι κ Unit (m + 1) s (.inr (.inr (.inl (i, ())))) := Nat.one_pos
  have hPowEq21 : copyIndex (κ := κ) (φ := Unit) (s := s) p (m + 1) (wittFrobeniusSubstitution p _ _ (X (pl i))) = X (zeroCoordIndex10 _ hm0) ^ p ^ m := by
    rw [wittFrobeniusSubstitution, aeval_X, map_pow, witt_variables_coeff_zero11 (pl i) (Nat.succ_pos m), Nat.add_sub_cancel]
    exact congrArg (· ^ p ^ m) (rename_X _ _)
  rw [hPowEq21]
  have hCoordAtM := fun ω j => zero_coord_pow_pow_mem_exact_weight (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ω := ω) hm0 rfl j
  have hCoordAtZero := fun ω j => zero_coord_pow_pow_mem_exact_weight (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at hCoordAtZero
  have hXMem : (X (zeroCoordIndex10 _ h0) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit (m + 1) s)) ∈ weightAtMost p _ _ 1 k := by
    have := SevenSlotEmbedding.exactWeight_implies_upper_bound (hCoordAtZero 1 1)
    rw [pow_one] at this
    exact weightAtMost_mono5 (by simpa using hk) this
  have hXPowMem : (X (zeroCoordIndex10 _ hm0) ^ p ^ m : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit (m + 1) s)) ∈ weightAtMost p _ _ 1 k := by
    have := SevenSlotEmbedding.exactWeight_implies_upper_bound (hCoordAtM 1 1)
    rw [pow_one] at this
    exact weightAtMost_mono5 (by simpa using hk) this
  have iU : ∀ g : ι → Fin (vertexInputBound ι (m + 1) s k + 1), translateWitt (coordinateDepth ι κ Unit (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p)
      (vertexWittFamily (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
      (X (zeroCoordIndex10 _ hm0) ^ p ^ m - X (zeroCoordIndex10 _ h0)) ∈ weightAtLeast p _ _ (indicatorWeight2 (stageSlots2 κ i)) 1 := fun g => by
    have hPlCoordEq : vertexWittFamily (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inl (pl i)) =
        ((g (pl i) : ℕ) : ResidueClosureWittVectors p) := by
      show (⇑WittVector.frobenius)^[m + 1 - (m + 1)] _ = _
      rw [Nat.sub_self]
      rfl
    have hUnitCoordEq : vertexWittFamily (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inl (i, ())))) =
        ((g (pl i) : ℕ) : ResidueClosureWittVectors p) :=
      Function.iterate_fixed (map_natCast _ _) _
    have hw : WittVector.frobenius ((g (pl i) : ℕ) : ResidueClosureWittVectors p) = ((g (pl i) : ℕ) : ResidueClosureWittVectors p) := map_natCast _ _
    rw [map_sub, map_pow, translate_zeroth_coord, translate_zeroth_coord, hPlCoordEq, hUnitCoordEq, add_pow_char_pow, ← map_pow, coeff_zero_pow_of_frobenius_fixed hw,
      add_sub_add_left_eq_sub]
    have h1 := SevenSlotEmbedding.mem_weightAtLeast_of_exact (hCoordAtM (indicatorWeight2 (stageSlots2 κ i)) 1)
    have h2 := SevenSlotEmbedding.mem_weightAtLeast_of_exact (hCoordAtZero (indicatorWeight2 (stageSlots2 κ i)) 1)
    rw [pow_one, Nat.cast_one, one_mul, indicatorWeight2, ite_eq_left (by simp [stageSlots2])] at h1 h2
    exact Submodule.sub_mem _ h1 h2
  have hLeftCoordZero : vertexWittFamily (s := s) (k := k) (m + 1) z ρ pl (.inl ()) = 0 :=
    funext fun _ => Function.iterate_fixed (map_zero _) _
  generalize (X (zeroCoordIndex10 _ hm0) ^ p ^ m : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit (m + 1) s)) = U at hXPowMem iU ⊢
  generalize (X (zeroCoordIndex10 _ h0) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit (m + 1) s)) = π at hCoordAtZero hXMem iU ⊢
  refine mem_satisfying_iff.1 ?_
  have hPowEq21 : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [satisfying_inf, hPowEq21, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjLeE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hProductMem : π ^ j * (U - π) ^ (E - j) * A ∈ truncatedSpace p (coordinateDepth ι κ Unit (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) N :=
    SevenSlotEmbedding.mem_weightBelow_of_atMost (mul_mem_weightAtMost (mul_mem_weightAtMost (pow_mem_weight_le hXMem j) (pow_mem_weight_le (Submodule.sub_mem _ hXPowMem hXMem) _)) hA) (by
      rw [Nat.cast_sub hjLeE]
      linarith)
  by_cases hj' : (gg + errorThreshold2 k s) * N < j
  · refine Submodule.mem_sup_right (mem_satisfying_translation_atom hProductMem ?_)
    rw [hLeftCoordZero, vanishing_space_zero, mul_assoc]
    refine SevenSlotEmbedding.mul_mem_weightAbove (SevenSlotEmbedding.indicatorWeight_nonneg _)
      (SevenSlotEmbedding.mem_weightAbove_of_atLeast (SevenSlotEmbedding.mem_weightAtLeast_of_exact (hCoordAtZero _ j)) ?_) _
    rwa [indicatorWeight2, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  · have hProductMemForall : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ satisfying p _ N (vertexWittFamily (s := s) (k := k) (m + 1) z ρ pl)
        (.atom (.t (.inr (.inr (i, g))) (stageSlots2 κ i) (2 * errorThreshold2 k s))) := fun g =>
      mem_satisfying_translation_atom hProductMem (mul_pow_mem_translatedWeightAbove (SevenSlotEmbedding.indicatorWeight_nonneg _) (iU g) (by
        rw [Nat.cast_sub hjLeE]
        linarith) _ _)
    refine Submodule.mem_sup_left (mem_satisfying_join_expressions (hProductMemForall _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hProductMemForall _

end ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
