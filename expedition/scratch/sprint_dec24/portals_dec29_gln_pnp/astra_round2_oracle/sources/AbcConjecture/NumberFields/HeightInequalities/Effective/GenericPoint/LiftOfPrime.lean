module

public import AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Effective.SharpAdjoin
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffSharp

namespace LiftOfPrime

theorem lift_mk'_eq_div {R L E : Type*} [CommRing R] [CommRing L] [Field E] {M : Submonoid R} [Algebra R L]
    [IsLocalization M L] {f : R →+* E} (hf : ∀ s : M, IsUnit (f s)) (a : R) (s : M) :
    IsLocalization.lift hf (IsLocalization.mk' L a s) = f a / f s := by
  rw [IsLocalization.lift_mk', div_eq_mul_inv]
  congr 1
  simp [Units.val_inv_eq_inv_val, IsUnit.coe_liftRight]

variable {K F ι : Type} [Field K] [Field F] (z : Point K F) (x : ι → F) (q : Ideal (MvPolynomial ι z.A))

def toFrac : MvPolynomial ι z.A →+* FractionRing (MvPolynomial ι z.A ⧸ q) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk q)

theorem toFrac_eq_zero (r : MvPolynomial ι z.A) : toFrac z q r = 0 ↔ r ∈ q := by
  simp [toFrac, Ideal.Quotient.eq_zero_iff_mem]

theorem isFractionRing (hK : Subfield.closure (z.A : Set K) = ⊤) : IsFractionRing z.A K := by
  refine IsFractionRing.of_field z.A K fun k => ?_
  have hk : k ∈ Subfield.closure (z.A : Set K) := hK ▸ Subfield.mem_top k
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hk
  rw [Subring.closure_eq] at ha hb
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

variable {z q} in
theorem injective_toFrac_C {T : Finset ι} (hT : ∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) :
    Function.Injective ((toFrac z q).comp C) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := hT (C a) (by rw [rename_C]; exact (toFrac_eq_zero z q _).mp ha)
  exact C_eq_zero.mp h

variable [q.IsPrime]

section Field

variable [IsFractionRing z.A K] (hC : Function.Injective ((toFrac z q).comp C))

def fieldMap : K →+* FractionRing (MvPolynomial ι z.A ⧸ q) := IsFractionRing.lift hC

theorem fieldMap_coe (a : z.A) : fieldMap z q hC a = toFrac z q (C a) :=
  IsFractionRing.lift_algebraMap hC a

theorem eval₂_fieldMap (r : MvPolynomial ι z.A) :
    eval₂ ((fieldMap z q hC).comp z.A.subtype) (fun i => toFrac z q (X i)) r = toFrac z q r := by
  rw [← coe_eval₂Hom]
  exact RingHom.congr_fun (ringHom_ext (fun a => by simp [fieldMap_coe]) fun i => by simp) r

end Field

abbrev evalKer : Ideal (MvPolynomial ι z.A) := RingHom.ker (eval₂Hom z.φ x)

instance : (evalKer z x).IsPrime := RingHom.ker_isPrime _

variable {x q}

theorem isUnit_toFrac (hq : q ≤ evalKer z x) (s : (evalKer z x).primeCompl) : IsUnit (toFrac z q s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (hq ((toFrac_eq_zero z q _).mp h))

variable (x) in
theorem isUnit_eval (s : (evalKer z x).primeCompl) : IsUnit (eval₂Hom z.φ x s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (RingHom.mem_ker.mpr h)

def localMap (hq : q ≤ evalKer z x) : Localization.AtPrime (evalKer z x) →+* FractionRing (MvPolynomial ι z.A ⧸ q) :=
  IsLocalization.lift (isUnit_toFrac z hq)

variable (x) in
def localEval : Localization.AtPrime (evalKer z x) →+* F :=
  IsLocalization.lift (isUnit_eval z x)

theorem ker_localMap_le (hq : q ≤ evalKer z x) : RingHom.ker (localMap z hq) ≤ RingHom.ker (localEval z x) := by
  intro l hl
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (evalKer z x).primeCompl l
  rw [RingHom.mem_ker, localMap, lift_mk'_eq_div, div_eq_zero_iff] at hl
  have ha : eval₂Hom z.φ x a = 0 := by
    rcases hl with h | h
    · exact RingHom.mem_ker.mp (hq ((toFrac_eq_zero z q a).mp h))
    · exact absurd h (isUnit_toFrac z hq s).ne_zero
  rw [RingHom.mem_ker, localEval, lift_mk'_eq_div, ha, zero_div]

def liftPoint (hq : q ≤ evalKer z x) : Point (FractionRing (MvPolynomial ι z.A ⧸ q)) F where
  A := (localMap z hq).range
  φ := (Ideal.Quotient.lift _ (localEval z x) fun _ h => RingHom.mem_ker.mp (ker_localMap_le z hq h)).comp
    (RingHom.quotientKerEquivRange (localMap z hq)).symm.toRingHom

theorem localMap_mem (hq : q ≤ evalKer z x) (l : Localization.AtPrime (evalKer z x)) : localMap z hq l ∈ (liftPoint z hq).A :=
  ⟨l, rfl⟩

theorem val_localMap (hq : q ≤ evalKer z x) (l : Localization.AtPrime (evalKer z x)) :
    (liftPoint z hq).val (localMap z hq l) = localEval z x l := by
  simp only [Point.val, localMap_mem z hq l, ↓reduceDIte]
  have h : (RingHom.quotientKerEquivRange (localMap z hq)).symm ⟨localMap z hq l, localMap_mem z hq l⟩ =
      Ideal.Quotient.mk _ l := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.lift _ (localEval z x) (fun _ h => RingHom.mem_ker.mp (ker_localMap_le z hq h))
    ((RingHom.quotientKerEquivRange (localMap z hq)).symm ⟨localMap z hq l, _⟩) = _
  rw [h]
  exact Ideal.Quotient.lift_mk _ _ _

theorem isLocal_liftPoint (hq : q ≤ evalKer z x) : IsLocal (liftPoint z hq) := by
  rintro _ ⟨l, rfl⟩ hv
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (evalKer z x).primeCompl l
  rw [val_localMap, localEval, lift_mk'_eq_div, div_ne_zero_iff] at hv
  have ha : a ∈ (evalKer z x).primeCompl := fun h => hv.1 (RingHom.mem_ker.mp h)
  refine ⟨IsLocalization.mk' _ (s : MvPolynomial ι z.A) ⟨a, ha⟩, ?_⟩
  simp only [localMap, lift_mk'_eq_div, inv_div]

end LiftOfPrime

open LiftOfPrime in
theorem liftOfPrime : LiftOfPrime := by
  intro K F ι _ _ _ _ _ z T x q hq hK hqP hT
  have := hq
  have := isFractionRing z hK
  have hC := injective_toFrac_C hT
  let _ : Algebra K (FractionRing (MvPolynomial ι z.A ⧸ q)) := (fieldMap z q hC).toAlgebra
  have hev : ∀ r, eval₂ ((algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype)
      (fun i => toFrac z q (X i)) r = toFrac z q r := eval₂_fieldMap z q hC
  refine ⟨FractionRing (MvPolynomial ι z.A ⧸ q), inferInstance, (fieldMap z q hC).toAlgebra,
    fun i => toFrac z q (X i), liftPoint z hqP, isLocal_liftPoint z hqP, fun f hf => ?_, fun i => ?_,
    fun r hr => by rw [hev, toFrac_eq_zero]; exact hr, ?_, ?_⟩
  · have e : algebraMap K _ f = localMap z hqP
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (evalKer z x)) (C ⟨f, hf⟩)) := by
      rw [localMap, IsLocalization.lift_eq]
      exact fieldMap_coe z q hC ⟨f, hf⟩
    rw [e]
    refine ⟨localMap_mem z hqP _, ?_⟩
    rw [val_localMap, localEval, IsLocalization.lift_eq]
    simp [Point.val, hf]
  · have e : toFrac z q (X i) = localMap z hqP
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (evalKer z x)) (X i)) := by
      rw [localMap, IsLocalization.lift_eq]
    change toFrac z q (X i) ∈ (liftPoint z hqP).A ∧ (liftPoint z hqP).val (toFrac z q (X i)) = x i
    rw [e]
    refine ⟨localMap_mem z hqP _, ?_⟩
    rw [val_localMap, localEval, IsLocalization.lift_eq]
    simp
  · have tower : IsScalarTower z.A K (FractionRing (MvPolynomial ι z.A ⧸ q)) :=
      IsScalarTower.of_algebraMap_eq fun a => by
        rw [RingHom.algebraMap_toAlgebra, show algebraMap z.A K a = a from rfl, fieldMap_coe,
          IsScalarTower.algebraMap_apply z.A (MvPolynomial ι z.A ⧸ q)]
        rfl
    have halg : algebraMap z.A (FractionRing (MvPolynomial ι z.A ⧸ q)) =
        (algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype :=
      IsScalarTower.algebraMap_eq z.A K _
    have : Algebra.IsAlgebraic z.A K :=
      (IsFractionRing.comap_isAlgebraic_iff (A := z.A) (K := K) (C := K)).mpr inferInstance
    refine AlgebraicIndependent.extendScalars (R := z.A) K ?_
    rw [algebraicIndependent_iff]
    intro p hp
    refine hT p ((toFrac_eq_zero z q _).mp ?_)
    rw [← hp, ← hev, show (fun t : T => toFrac z q (X (t : ι))) = (fun i => toFrac z q (X i)) ∘ Subtype.val
      from rfl, ← aeval_rename, aeval_def, halg]
  · have hmem : ∀ r, toFrac z q r ∈ IntermediateField.adjoin K (Set.range fun i => toFrac z q (X i)) := by
      intro r
      rw [← hev]
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add p p' h h' => rw [eval₂_add]; exact add_mem h h'
      | mul_X p i h =>
        rw [eval₂_mul, eval₂_X]
        exact mul_mem h (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    rw [eq_top_iff]
    intro y _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι z.A ⧸ q) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (hmem a) (hmem b)

end AbcNumberFields.Extra.Effective.SharpAdjoin
