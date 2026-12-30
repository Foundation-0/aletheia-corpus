import PCurvature.Statement
import PCurvature.ReductionToIrreducible.RankInduction
import PCurvature.ReductionToIrreducible.AlgebraicBasis
import PCurvature.ReductionToIrreducible.SolutionsModuloPrime
import Mathlib.FieldTheory.RatFunc.AsPolynomial

namespace PCurvatureTheory
open Polynomial NumberField
open scoped PowerSeries

def FieldForm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (q : (𝓞 K)[X]) (A : Matrix (Fin r) (Fin r) (𝓞 K)[X]), q ≠ 0 →
    (∃ p₀, ∀ p ≥ p₀, p.Prime → ZeroCurvature q A p) →
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : Algebra (RatFunc K) F) (_ : IsScalarTower K (RatFunc K) F) (_ : FiniteDimensional (RatFunc K) F)
      (D : Derivation K F F) (Y : Matrix (Fin r) (Fin r) F),
      let x := algebraMap (RatFunc K) F RatFunc.X
      D x = 1 ∧ IsUnit Y ∧ aeval x q • Y.map D = A.map (aeval x) * Y

def ReductionForm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (q : (𝓞 K)[X]) (A : Matrix (Fin r) (Fin r) (𝓞 K)[X]), q ≠ 0 →
    (∀ᶠ P : Ideal (𝓞 K) in .cofinite, P.IsMaximal → ∃ Y : Matrix (Fin r) (Fin r) (𝓞 K ⧸ P)[X], Y.det ≠ 0 ∧
      q.map (Ideal.Quotient.mk P) • Y.map derivative = A.map (map (Ideal.Quotient.mk P)) * Y) →
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : Algebra (RatFunc K) F) (_ : IsScalarTower K (RatFunc K) F) (_ : FiniteDimensional (RatFunc K) F)
      (D : Derivation K F F) (Y : Matrix (Fin r) (Fin r) F),
      let x := algebraMap (RatFunc K) F RatFunc.X
      D x = 1 ∧ IsUnit Y ∧ aeval x q • Y.map D = A.map (aeval x) * Y

def ScalarForm : Prop :=
  ∀ (r : ℕ) (a : ℕ → ℤ[X]), a r ≠ 0 →
    (∃ p₀, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin r → (ZMod p)[X],
      (LinearIndependent (Algebra.adjoin (ZMod p) {(X : (ZMod p)[X]) ^ p}) y ∨ (Matrix.of fun i j : Fin r => derivative^[i] (y j)).det ≠ 0) ∧
        ∀ j, ∑ i ∈ .range (r + 1), (a i).map (Int.castRingHom (ZMod p)) * derivative^[i] (y j) = 0) →
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ .range (r + 1), (taylor s ((a i).map (Int.castRingHom L)) : L[X]) * PowerSeries.derivative^[i] y = 0 → IsAlgebraic L[X] y

open Reduce

theorem Grothendieck.fieldForm (h : Grothendieck) : FieldForm := by
  intro K _ _ r q A hq hp
  obtain ⟨a, S, -, hY⟩ := exists_flat hq hp
  obtain ⟨F, _, _, _, D, Y, hD, hd, hY⟩ := algebraicBasis_of_series (A := A.map (map (algebraMap _ K))) a ((Matrix.isUnit_iff_isUnit_det _).1 S.isUnit_fund).ne_zero
    (fun i k => h K r q A hq hp K a (S.fund · k) (hY · k) i) hY
  obtain ⟨_, _⟩ : ∃ _ : Algebra K F, IsScalarTower K (RatFunc K) F :=
    let i := ((algebraMap (RatFunc K) F).comp (algebraMap K _)).toAlgebra
    ⟨i, .of_algebraMap_eq' rfl⟩
  have hj (f : K[X]) : (algebraMap (RatFunc K) F).comp (algebraMap K[X] _) f = aeval (algebraMap (RatFunc K) F RatFunc.X) f := by
    rw [aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap, RingHom.comp_apply]
  simp only [funext hj] at hD hY
  have hC (c : K) : D (algebraMap K F c) = 0 := by simpa using hD (C c)
  refine ⟨F, _, _, _, ‹_›, ‹_›, .mk' ⟨⟨D, map_add D⟩, fun c z => by simp [Algebra.smul_def, hC]⟩ D.leibniz, Y, ?_, (Matrix.isUnit_iff_isUnit_det Y).2 hd.isUnit, ?_⟩
  · exact show D _ = 1 by simpa using hD X
  · simp only [Matrix.map_map, Function.comp_def, aeval_map_algebraMap] at hY
    exact hY

theorem Grothendieck.reductionForm (h : Grothendieck) : ReductionForm :=
  fun K _ _ r q A hq hP => h.fieldForm K r q A hq (zeroCurvature_of_solutions hP)

theorem Grothendieck.scalarForm (h : Grothendieck) : ScalarForm := by
  intro r a ha ⟨p₀, H⟩ L _ _ s y hy
  obtain rfl | hr := r.eq_zero_or_pos
  · obtain rfl : y = 0 := by simpa [Polynomial.map_eq_zero_iff (Int.castRingHom L).injective_int, ha] using hy
    exact isAlgebraic_zero
  refine h ℚ r ((a r).map (Int.castRingHom _)) ((companion r a).map (map (Int.castRingHom _))) ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 ha)
    ⟨p₀, fun p hle hp i j n => ?_⟩ L s (fun i => PowerSeries.derivative^[i] y) ?_ ⟨0, hr⟩
  · have := Fact.mk hp
    obtain ⟨z, hw, hz⟩ := H p hle hp
    have := higher_eq_zero hp.pos (Int.castRingHom (ZMod p)) (q := a r) (A := companion r a) (hw.elim (wronskian_ne_zero hp.pos) id)
      (Matrix.ext fun i j => companion_solves (mapRingHom (Int.castRingHom (ZMod p))) derivative (hz j) i) i j n
    rw [higher_map, Matrix.map_apply, coeff_map]
    simpa using map_dvd (Int.castRingHom (𝓞 ℚ)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this)
  · simp only [Matrix.map_apply, map_map, RingHom.eq_intCast' (RingHom.comp _ _)]
    exact companion_solves (coeToPowerSeries.ringHom.comp ((taylorAlgHom s).toRingHom.comp (mapRingHom (Int.castRingHom L)))) PowerSeries.derivative hy

end PCurvatureTheory
