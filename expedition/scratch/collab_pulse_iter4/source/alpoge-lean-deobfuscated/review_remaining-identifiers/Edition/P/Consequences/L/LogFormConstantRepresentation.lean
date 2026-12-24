/- Reading edition
Defines linear combinations of log form values as linear functionals on derivations and
shows that combinations killed by derivations over a constant field can be written as sums
of constant multiples of derivatives of constants.
-/

module
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.FormCombinationDescent
open Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace exists_constant_field_representation

def linearCombinationOfLogForms (ω : importedLogForms ρ) {E K : Type} [Field E] [Field K] [Algebra k K] [Algebra E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (lam : Fin ω.g → E) : Derivation E K K →ₗ[K] K where
  toFun D := ∑ a, lam a • ω.value2 a o ξ D
  map_add' D D' := by
    simp only [importedLogForms.value2, Derivation.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, smul_add]
  map_smul' c D := by
    simp only [importedLogForms.value2, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
      mul_smul_comm, mul_left_comm]

theorem logFormCombo_apply (ω : importedLogForms ρ) {E K : Type} [Field E] [Field K] [Algebra k K] [Algebra E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (lam : Fin ω.g → E) (D : Derivation E K K) :
    linearCombinationOfLogForms ω o ξ lam D = ∑ a, lam a • ω.value2 a o ξ D := rfl

end exists_constant_field_representation

open exists_constant_field_representation in
theorem exists_constant_field_representation [CharZero k] (ω : importedLogForms ρ) (hω : ω.Closed2)
    {E C K : Type} [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hξ : ω.InChart2 o ξ)
    (hK : IntermediateField.adjoin E (Set.range ξ) = ⊤)
    (hC : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin ω.g → E) (hLamLowerBound : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value2 a o ξ v = 0) :
    ∃ (m : ℕ) (y : Fin m → C) (t : Fin p → Fin m → C), ∀ (D : Derivation E K K) i,
      ∑ a, lam i a • ω.value2 a o ξ D = ∑ j, algebraMap C K (t i j) * D (algebraMap C K (y j)) := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E C x, IsScalarTower.algebraMap_apply k E K x,
      IsScalarTower.algebraMap_apply E C K]
  obtain ⟨m, y, hy⟩ := FieldDerivations.exists_finite_transcendence_basis (C := C) hK
  have hAlgIndep : AlgebraicIndependent E (algebraMap C K ∘ y) :=
    hy.1.map' (f := IsScalarTower.toAlgHom E C K) (algebraMap C K).injective
  choose coeffElems hDiffAux2 using fun j =>
    FieldDerivations.exists_derivation_of_independent (C := K) (K := K) hAlgIndep fun l => if l = j then (1 : K) else 0
  have hLevelExp : ∀ j l, coeffElems j (algebraMap C K (y l)) = if l = j then 1 else 0 := hDiffAux2
  have hDerivZero : ∀ d : Derivation E K K, (∀ l, d (algebraMap C K (y l)) = 0) → ∀ i, linearCombinationOfLogForms ω o ξ (lam i) d = 0 := by
    intro d hd i
    have hdBase : ∀ f : C, d (algebraMap C K f) = 0 := fun f =>
      FieldDerivations.derivation_zero_of_algebraic_adjoin (d.compAlgebraMap C) (S := Set.range y)
        (by rintro _ ⟨l, rfl⟩; exact hd l) (hy.isAlgebraic_field.isAlgebraic f)
    obtain ⟨v, hvApply⟩ := FieldDerivations.exists_derivation_over_of_vanishes d hdBase
    have hvEqD : (⇑v : K → K) = ⇑d := funext hvApply
    have h := hLamLowerBound v i
    rw [hvEqD] at h
    exact h
  have hconst : ∀ i j, ∃ c : C, algebraMap C K c = linearCombinationOfLogForms ω o ξ (lam i) (coeffElems j) := by
    intro i j
    refine RingHom.mem_range.mp (hC _ fun v => ?_)
    set v' : Derivation k K K := v.restrictScalars k
    set D' : Derivation k K K := (coeffElems j).restrictScalars k
    have hOmega := fun a => hω K o ξ hξ a v' D'
    obtain ⟨w, hw⟩ := FieldDerivations.exists_derivation_over_of_vanishes (E := k) (C := E) (K := K) ⁅v', D'⁆ fun f => by
      rw [Derivation.commutator_apply]
      simp only [v', D', Derivation.restrictScalars_apply]
      rw [(coeffElems j).map_algebraMap, map_zero, IsScalarTower.algebraMap_apply E C K, v.map_algebraMap, map_zero,
        sub_zero]
    have hw0 := hDerivZero w (fun l => by
      rw [hw, Derivation.commutator_apply]
      simp only [v', D', Derivation.restrictScalars_apply]
      rw [hLevelExp, v.map_algebraMap, map_zero, sub_zero]
      split_ifs <;> simp) i
    have hBracketEq : (⇑w : K → K) = ⇑(⁅v', D'⁆ : Derivation k K K) := funext hw
    have hSum := hLamLowerBound v i
    calc v (linearCombinationOfLogForms ω o ξ (lam i) (coeffElems j)) = ∑ a, lam i a • v (ω.value2 a o ξ (coeffElems j)) := by
          rw [logFormCombo_apply, map_sum]
          exact Finset.sum_congr rfl fun a _ => v.map_smul_of_tower _ _
      _ = ∑ a, lam i a • (coeffElems j (ω.value2 a o ξ v) + ω.value2 a o ξ w) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hBracketEq, ← hOmega a]
          simp only [v', D', Derivation.coe_restrictScalars]
          ring_nf
      _ = coeffElems j (∑ a, lam i a • ω.value2 a o ξ v) + linearCombinationOfLogForms ω o ξ (lam i) w := by
          rw [logFormCombo_apply, map_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by rw [smul_add, (coeffElems j).map_smul]
      _ = 0 := by rw [hSum, map_zero, hw0, zero_add]
  choose t ht using hconst
  refine ⟨m, y, t, fun D i => ?_⟩
  have happ : ∀ x, (∑ j, D (algebraMap C K (y j)) • coeffElems j) x = ∑ j, D (algebraMap C K (y j)) * coeffElems j x := by
    intro x
    change Derivation.coeFnAddMonoidHom (∑ j, D (algebraMap C K (y j)) • coeffElems j) x = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have hd := hDerivZero (D - ∑ j, D (algebraMap C K (y j)) • coeffElems j) (fun l => by
    rw [Derivation.sub_apply, happ]
    simp [hLevelExp, Finset.sum_ite_eq]) i
  rw [map_sub, map_sum, sub_eq_zero] at hd
  simp only [map_smul, smul_eq_mul] at hd
  rw [← logFormCombo_apply, hd]
  exact Finset.sum_congr rfl fun j _ => by rw [ht, mul_comm]

end ArithmeticResults.LogCotangent2.FormCombinationDescent
