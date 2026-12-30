import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace PCurvatureTheory.Monodromy.Variety
open Function

def Fits (F A B : Type) [Field F] [CommRing A] [CommRing B] [Algebra F A] [Algebra F B] : Prop :=
  ∃ (ν : ℕ) (ζ : A →ₐ[F] Matrix (Fin ν) (Fin ν) B), Injective ζ

variable {F A B D σ : Type} [Field F] [CommRing A] [CommRing B] [CommRing D] [Algebra F A] [Algebra F B] [Algebra F D]

theorem Fits.trans (h : Fits F A B) (h' : Fits F B D) : Fits F A D := by
  obtain ⟨m, f, hf⟩ := h
  obtain ⟨n, g, hg⟩ := h'
  let e := (Matrix.compAlgEquiv (Fin m) (Fin n) D F).trans (Matrix.reindexAlgEquiv F D finProdFinEquiv)
  exact ⟨m * n, e.toAlgHom.comp (g.mapMatrix.comp f), e.injective.comp ((Matrix.map_injective hg).comp hf)⟩

theorem Fits.of_injective (h : Fits F B D) (f : A →ₐ[F] B) (hf : Injective f) : Fits F A D :=
  let ⟨n, g, hg⟩ := h
  ⟨n, g.comp f, hg.comp hf⟩

variable (F A B) in
theorem fits_free [Nontrivial B] [Algebra B A] [IsScalarTower F B A] [Module.Free B A] [Module.Finite B A] : Fits F A B :=
  let b := Module.finBasis B A
  ⟨Module.finrank B A, (Algebra.leftMulMatrix b).restrictScalars F, by exact Algebra.leftMulMatrix_injective b⟩

open Polynomial in
theorem fits_away [Infinite F] {h : MvPolynomial σ F} (h0 : h ≠ 0) : Fits F (Localization.Away h) (MvPolynomial σ F) := by
  obtain ⟨c, hc⟩ : ∃ c, MvPolynomial.eval c h ≠ 0 := by
    by_contra! H
    exact h0 (MvPolynomial.funext (by simpa using H))
  let s : MvPolynomial σ F →ₐ[F] (MvPolynomial σ F)[X] := MvPolynomial.aeval fun i => C (.C (c i)) + X * C (.X i)
  let g := X ^ ((s h).natDegree + 1) - s h
  have hg : g.Monic := monic_X_pow_sub (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))
  have := hg.free_adjoinRoot
  have := hg.finite_adjoinRoot
  let f : MvPolynomial σ F →ₐ[F] AdjoinRoot g := ((AdjoinRoot.mkₐ g).restrictScalars F).comp s
  have hf : f h = AdjoinRoot.root g ^ ((s h).natDegree + 1) := by
    rw [← AdjoinRoot.mk_X, ← map_pow]
    exact (AdjoinRoot.mk_eq_mk.2 dvd_rfl).symm
  have hu : IsUnit (f h) := by
    have e (p : MvPolynomial σ F) : (s p).coeff 0 = .C (MvPolynomial.eval c p) := by
      induction p using MvPolynomial.induction_on <;> simp_all [s]
    have := map_dvd (AdjoinRoot.mk g) (X_dvd_sub_C (p := s h))
    rw [map_sub, e, AdjoinRoot.mk_X, show AdjoinRoot.mk g (s h) = _ from hf, dvd_sub_right (dvd_pow_self _ (by omega))] at this
    exact hf ▸ (isUnit_of_dvd_unit this (((hc.isUnit.map _).map _).map _)).pow _
  have hi : Injective f := by
    obtain ⟨L, _, _, j, hj⟩ : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (j : MvPolynomial σ F →+* L), Injective j :=
      let Q := FractionRing (MvPolynomial σ F)
      ⟨AlgebraicClosure Q, inferInstance, inferInstance, (algebraMap Q _).comp (algebraMap _ Q),
        (algebraMap Q (AlgebraicClosure Q)).injective.comp (IsFractionRing.injective (MvPolynomial σ F) Q)⟩
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (j h) (s h).natDegree.succ_pos
    have v0 : v ≠ 0 := by
      rintro rfl
      exact h0 (hj (by simpa using hv.symm))
    let y : MvPolynomial σ F →+* L := MvPolynomial.eval₂Hom (j.comp MvPolynomial.C) fun i => (j (.X i) - j (.C (c i))) / v
    have e : (eval₂RingHom y v).comp s.toRingHom = j := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_ <;> simp [s, y, v0]
    replace e (p) : (s p).eval₂ y v = j p := congr($e p)
    refine .of_comp (f := AdjoinRoot.lift y v (f := g) (by simp [g, e, ← hv])) ?_
    convert hj
    exact funext fun p => (AdjoinRoot.lift_mk _ _).trans (e p)
  refine (fits_free F (AdjoinRoot g) (MvPolynomial σ F)).of_injective (IsLocalization.Away.liftAlgHom h hu) ?_
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (.powers h) x
  have := congrArg (IsLocalization.Away.liftAlgHom h hu) e
  rw [map_mul, hx, zero_mul] at this
  obtain rfl : a = 0 := hi (by simpa using this.symm)
  exact (IsLocalization.map_units _ b).mul_left_eq_zero.1 (e.trans (map_zero _))

open TensorProduct in
theorem fits_finite [Infinite F] [Finite σ] [IsDomain A] (g : MvPolynomial σ F →ₐ[F] A) (hg : Injective g) (fin : g.Finite) :
    Fits F A (MvPolynomial σ F) := by
  let P := MvPolynomial σ F
  let _ : Algebra P A := g.toAlgebra
  have : IsScalarTower F P A := .of_algHom g
  have : Module.Finite P A := fin
  have := Module.finitePresentation_of_finite P A
  obtain ⟨h, h0, _, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers (nonZeroDivisors P)
    (LocalizedModule.mkLinearMap (nonZeroDivisors P) A) (FractionRing P)
  replace h0 := nonZeroDivisors.ne_zero h0
  have := Module.Free.of_equiv (LocalizedModule.equivTensorProduct (.powers h) A)
  have := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  refine ((fits_free F (Localization.Away h ⊗[P] A) (Localization.Away h)).trans (fits_away h0)).of_injective
    (Algebra.TensorProduct.includeRight.restrictScalars F) fun a b e => ?_
  obtain ⟨⟨_, n, rfl⟩, e⟩ := IsLocalizedModule.exists_of_eq (S := .powers h) (f := TensorProduct.mk P (Localization.Away h) A 1) e
  exact mul_left_cancel₀ ((map_ne_zero_iff g hg).2 (pow_ne_zero n h0)) e

end PCurvatureTheory.Monodromy.Variety
