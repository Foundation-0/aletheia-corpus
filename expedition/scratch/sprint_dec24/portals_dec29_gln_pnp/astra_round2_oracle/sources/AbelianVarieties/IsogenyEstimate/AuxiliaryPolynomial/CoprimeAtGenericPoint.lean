import Mathlib
import AbelianVarieties.IsogenyEstimate.Elimination.Statements
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Statements
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.LeadingCoefficientCoprime

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.IntegralOfPrimeValuations

open Polynomial IsogenyEstimate.E

abbrev Sv (z : ℕ) : Type := {i : Fin 10 // i.val < z}

abbrev Sv' (z : ℕ) : Type := {i : Sv z // i.1.val + 1 < z}

noncomputable def evS {Kf : Type} [Field Kf] (z : ℕ) (η : Fin 10 → Kf) :
    MvPolynomial (Sv z) ℤ →ₐ[ℤ] Kf :=
  MvPolynomial.aeval fun i => η i.1

noncomputable def FewerVariablesSubring (z : ℕ) : Subring (MvPolynomial (Sv z) ℤ) :=
  (MvPolynomial.rename (R := ℤ) (Subtype.val : Sv' z → Sv z)).range.toSubring

theorem aeval_mem_of {R Kf ι' S : Type} [CommRing R] [Field Kf] [Algebra R Kf] [SetLike S Kf]
    [SubringClass S Kf] (T : S)
    (x : ι' → Kf) (hx : ∀ i, x i ∈ T) (p : MvPolynomial ι' R)
    (hC : ∀ r : R, algebraMap R Kf r ∈ T) : MvPolynomial.aeval x p ∈ T := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.aeval_C]; exact hC r
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (hx i)

theorem freeVariableEval_injective {Kf : Type} [Field Kf] [CharZero Kf] (z : ℕ) (η : Fin 10 → Kf)
    (hAI : AlgebraicIndependent ℚ (fun i : Sv z => η i.1)) : Function.Injective (evS z η) := by
  intro a b hab
  have h1 := (algebraicIndependent_iff_injective_aeval.1 hAI)
  have h2 : ∀ p : MvPolynomial (Sv z) ℤ,
      evS z η p = MvPolynomial.aeval (fun i : Sv z => η i.1)
        (MvPolynomial.map (algebraMap ℤ ℚ) p) := fun p => by
    rw [MvPolynomial.aeval_map_algebraMap]; rfl
  rw [h2, h2] at hab
  exact MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (h1 hab)

theorem coord_mem_baseField {Kf : Type} [Field Kf] [CharZero Kf] (z : ℕ) (η : Fin 10 → Kf) (i : Fin 10)
    (hi : i.val + 1 < z) : η i ∈ initialCoordinateField z η :=
  IntermediateField.subset_adjoin ℚ _ ⟨i, hi, rfl⟩

theorem freeVariableEval_mem_adjoin {Kf : Type} [Field Kf] [CharZero Kf] (z : ℕ) (η : Fin 10 → Kf)
    (w : Fin 10) (hw : w.val + 1 = z) (x : MvPolynomial (Sv z) ℤ) :
    evS z η x ∈ Algebra.adjoin (initialCoordinateField z η) {η w} := by
  refine aeval_mem_of (R := ℤ) (Algebra.adjoin (initialCoordinateField z η) {η w}) _ (fun i => ?_) x
    (fun r => by rw [eq_intCast]; exact intCast_mem _ r)
  by_cases hi : i.1.val + 1 < z
  · exact Subalgebra.algebraMap_mem _ (⟨η i.1, coord_mem_baseField z η i.1 hi⟩ : initialCoordinateField z η)
  · have : i.1 = w := Fin.ext (by have := i.2; omega)
    rw [this]; exact Algebra.self_mem_adjoin_singleton _ _

theorem freeVariableEval_mem_baseField {Kf : Type} [Field Kf] [CharZero Kf] (z : ℕ) (η : Fin 10 → Kf)
    (d : MvPolynomial (Sv z) ℤ) (hd : d ∈ FewerVariablesSubring z) : evS z η d ∈ initialCoordinateField z η := by
  have hd' : d ∈ (MvPolynomial.rename (R := ℤ) (Subtype.val : Sv' z → Sv z)).range := hd
  obtain ⟨d', rfl⟩ := hd'
  rw [evS, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_rename]
  have h1 : ∀ i : Sv' z, ((fun i : Sv z => η i.1) ∘ Subtype.val) i ∈ initialCoordinateField z η :=
    fun i => coord_mem_baseField z η i.1.1 i.2
  have h2 : ∀ r : ℤ, algebraMap ℤ Kf r ∈ initialCoordinateField z η := fun r => by
    rw [eq_intCast]; exact intCast_mem _ r
  exact aeval_mem_of (R := ℤ) (S := IntermediateField ℚ Kf) (initialCoordinateField z η) _ h1 d' h2

def fracSet {Kf : Type} [Field Kf] [CharZero Kf] (z : ℕ) (η : Fin 10 → Kf) : Set Kf :=
  {k | ∃ d ∈ FewerVariablesSubring z, ∃ x ∈ FewerVariablesSubring z, evS z η d ≠ 0 ∧ evS z η x = evS z η d * k}

noncomputable def fracField {Kf : Type} [Field Kf] [CharZero Kf] (z : ℕ) (η : Fin 10 → Kf) :
    IntermediateField ℚ Kf where
  carrier := fracSet z η
  mul_mem' := by
    rintro a b ⟨d1, hd1, x1, hx1, hd10, h1⟩ ⟨d2, hd2, x2, hx2, hd20, h2⟩
    refine ⟨d1 * d2, (FewerVariablesSubring z).mul_mem hd1 hd2, x1 * x2, (FewerVariablesSubring z).mul_mem hx1 hx2, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hd10 hd20
    · rw [map_mul, map_mul, h1, h2]; ring
  one_mem' := ⟨1, (FewerVariablesSubring z).one_mem, 1, (FewerVariablesSubring z).one_mem, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨d1, hd1, x1, hx1, hd10, h1⟩ ⟨d2, hd2, x2, hx2, hd20, h2⟩
    refine ⟨d1 * d2, (FewerVariablesSubring z).mul_mem hd1 hd2, x1 * d2 + x2 * d1,
      (FewerVariablesSubring z).add_mem ((FewerVariablesSubring z).mul_mem hx1 hd2) ((FewerVariablesSubring z).mul_mem hx2 hd1), ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hd10 hd20
    · rw [map_add, map_mul, map_mul, map_mul, h1, h2]; ring
  zero_mem' := ⟨1, (FewerVariablesSubring z).one_mem, 0, (FewerVariablesSubring z).zero_mem, by simp, by simp⟩
  algebraMap_mem' := by
    intro r
    refine ⟨(r.den : MvPolynomial (Sv z) ℤ), natCast_mem (FewerVariablesSubring z) _,
      (r.num : MvPolynomial (Sv z) ℤ), intCast_mem (FewerVariablesSubring z) _, ?_, ?_⟩
    · rw [map_natCast]; exact_mod_cast r.den_nz
    · rw [map_natCast, map_intCast, eq_ratCast]
      have hd : (r.den : Kf) ≠ 0 := by exact_mod_cast r.den_nz
      rw [Rat.cast_def]
      field_simp
  inv_mem' := by
    rintro k ⟨d, hd, x, hx, hd0, h⟩
    by_cases hk : k = 0
    · rw [hk, inv_zero]; exact ⟨1, (FewerVariablesSubring z).one_mem, 0, (FewerVariablesSubring z).zero_mem, by simp, by simp⟩
    · refine ⟨x, hx, d, hd, ?_, ?_⟩
      · rw [h]; exact mul_ne_zero hd0 hk
      · rw [h]; field_simp

theorem kap_lift {Kf : Type} [Field Kf] [CharZero Kf] (z : ℕ) (η : Fin 10 → Kf)
    (k : Kf) (hk : k ∈ initialCoordinateField z η) :
    ∃ d ∈ FewerVariablesSubring z, ∃ x ∈ FewerVariablesSubring z, evS z η d ≠ 0 ∧ evS z η x = evS z η d * k := by
  have hle : initialCoordinateField z η ≤ fracField z η := by
    rw [initialCoordinateField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i.val + 1 < z := hi
    refine ⟨1, (FewerVariablesSubring z).one_mem, MvPolynomial.rename Subtype.val
      (MvPolynomial.X (⟨⟨i, by omega⟩, hi'⟩ : Sv' z)), ⟨_, rfl⟩, by simp, ?_⟩
    simp [evS]
  exact hle hk

theorem fin_adjoin {Kf : Type} [Field Kf] [CharZero Kf] (z : ℕ) (η : Fin 10 → Kf)
    (w : Fin 10) (hw : w.val + 1 = z) (hfin : FiniteDimensional (sField z η) Kf) :
    FiniteDimensional (IntermediateField.adjoin (initialCoordinateField z η) {η w}) Kf := by
  set E := IntermediateField.adjoin (initialCoordinateField z η) {η w}
  have hle : sField z η ≤ E.restrictScalars ℚ := by
    rw [sField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    change η i ∈ E
    by_cases hi' : i.val + 1 < z
    · exact E.algebraMap_mem (⟨η i, coord_mem_baseField z η i hi'⟩ : initialCoordinateField z η)
    · have : i = w := Fin.ext (by simp [sSet] at hi; omega)
      rw [this]; exact IntermediateField.mem_adjoin_simple_self _ _
  let _ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower (sField z η) (E.restrictScalars ℚ) Kf := .of_algebraMap_eq' rfl
  have h2 : FiniteDimensional (E.restrictScalars ℚ) Kf :=
    Module.Finite.of_restrictScalars_finite (sField z η) _ Kf
  exact h2


open scoped IntermediateField.algebraAdjoinAdjoin in
theorem coprimeS_of_irreducible {Kf : Type} [Field Kf] [CharZero Kf] (z : ℕ) (η : Fin 10 → Kf)
    (w : Fin 10) (hw : w.val + 1 = z)
    (hAI : AlgebraicIndependent ℚ (fun i : Sv z => η i.1))
    (hfin : FiniteDimensional (sField z η) Kf)
    (P : (MvPolynomial (Sv z) ℤ)[X]) (hP : Irreducible P) (hdeg : 1 ≤ P.natDegree) (φ : Kf)
    (hφ : (P.map (evS z η).toRingHom).eval φ = 0) (N : MvPolynomial (Sv z) ℤ)
    (hN : ∀ (v : AddValuation Kf (WithTop ℤ)) (π : Kf),
      IsogenyEstimate.G.IsPrimeVal (κ := initialCoordinateField z η) (η w) v π → 0 < v (evS z η N) → 0 ≤ v φ) :
    CoprimeS z (MvPolynomial.rename Subtype.val N)
      (MvPolynomial.rename Subtype.val P.leadingCoeff) := by
  classical
  let ι : MvPolynomial (Sv z) ℤ →+* Algebra.adjoin (initialCoordinateField z η) {η w} :=
    (evS z η).toRingHom.codRestrict _ (freeVariableEval_mem_adjoin z η w hw)
  have hιcoe : ∀ x, ((ι x : Algebra.adjoin (initialCoordinateField z η) {η w}) : Kf) = evS z η x := fun x => rfl
  have hι : Function.Injective ι := fun a b h =>
    freeVariableEval_injective z η hAI (by rw [← hιcoe, ← hιcoe, h])
  have hZ : ∀ d ∈ (FewerVariablesSubring z).toSubmonoid, d ≠ 0 → IsUnit (ι d) := by
    intro d hd hd0
    have hmem := freeVariableEval_mem_baseField z η d hd
    let k : initialCoordinateField z η := ⟨evS z η d, hmem⟩
    have hk : k ≠ 0 := fun h => hd0 (freeVariableEval_injective z η hAI (by
      rw [map_zero]; exact congrArg Subtype.val h))
    refine isUnit_iff_exists_inv.2 ⟨algebraMap (initialCoordinateField z η) _ k⁻¹, ?_⟩
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hιcoe, Subalgebra.coe_algebraMap, Subalgebra.coe_one]
    have e : evS z η d = algebraMap (initialCoordinateField z η) Kf k := rfl
    rw [e, ← map_mul, mul_inv_cancel₀ hk, map_one]
  have hlift : ∀ a : Algebra.adjoin (initialCoordinateField z η) {η w},
      ∃ d ∈ (FewerVariablesSubring z).toSubmonoid, d ≠ 0 ∧ ∃ x, ι x = ι d * a := by
    have key : ∀ p : Polynomial (initialCoordinateField z η), ∃ d ∈ FewerVariablesSubring z, d ≠ 0 ∧ ∃ x,
        evS z η x = evS z η d * Polynomial.aeval (η w) p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add f g hf hg =>
        obtain ⟨d1, hd1Z, hd1, x1, hx1⟩ := hf
        obtain ⟨d2, hd2Z, hd2, x2, hx2⟩ := hg
        refine ⟨d1 * d2, (FewerVariablesSubring z).mul_mem hd1Z hd2Z, mul_ne_zero hd1 hd2, x1 * d2 + x2 * d1, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, hx1, hx2, map_add]; ring
      | monomial n k =>
        obtain ⟨d, hd, x, hx, hd0, h⟩ := kap_lift z η k k.2
        refine ⟨d, hd, fun h0 => hd0 (by rw [h0, map_zero]),
          x * MvPolynomial.X ⟨w, by omega⟩ ^ n, ?_⟩
        rw [map_mul, map_pow, h, Polynomial.aeval_monomial]
        simp only [evS, MvPolynomial.aeval_X]
        rw [IntermediateField.algebraMap_apply]
        ring
    rintro ⟨a, ha⟩
    have ha' := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, hp⟩ := ha'
    obtain ⟨d, hd, hd0, x, hx⟩ := key p
    refine ⟨d, hd, hd0, x, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, hιcoe, hιcoe, hx]
    exact congrArg _ hp
  have hK := fin_adjoin z η w hw hfin
  have hφ' : Polynomial.aeval φ (P.map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rw [Polynomial.eval_map] at hφ
    exact hφ
  obtain ⟨x, y, d, hdZ, hd0, hxy⟩ := coprime_of_irreducible hK _ rfl ι hι (FewerVariablesSubring z).toSubmonoid hZ
    hlift P hP hdeg φ hφ' N (fun v π hv hvN => hN v π hv hvN)
  have hvars : ∀ p : MvPolynomial (Sv z) ℤ, (MvPolynomial.rename Subtype.val p).vars ⊆ sVars z := by
    intro p i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ p hi)
    simp [sVars, j.2]
  refine ⟨MvPolynomial.rename Subtype.val x, MvPolynomial.rename Subtype.val y, hvars x, hvars y, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, ← map_add, hxy]
    exact fun h => hd0 (MvPolynomial.rename_injective _ Subtype.val_injective (by rw [h, map_zero]))
  · rw [← map_mul, ← map_mul, ← map_add, hxy]
    have hd' : d ∈ (MvPolynomial.rename (R := ℤ) (Subtype.val : Sv' z → Sv z)).range := hdZ
    obtain ⟨d', rfl⟩ := hd'
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ d' hi)
    simp only [sVars, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
    have := j.2; omega

end IsogenyEstimate.X.IntegralOfPrimeValuations
