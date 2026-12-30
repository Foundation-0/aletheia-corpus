import PCurvature.Basic.ZeroCurvature
import PCurvature.EquivalentForms.EtaleDerivative
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.FieldTheory.RatFunc.AsPolynomial

namespace PCurvatureTheory
open Polynomial NumberField
variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

attribute [local instance] Polynomial.algebra in
theorem converse {L : Type*} [Field L] [Algebra K L] [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L] [Algebra.IsAlgebraic (RatFunc K) L]
    (D : Derivation K L L) {x : L} (hx : x = algebraMap (RatFunc K) L RatFunc.X) (hD : D x = 1)
    {q : (𝓞 K)[X]} {A : Matrix ι ι (𝓞 K)[X]} {Y : Matrix ι ι L} (hY : IsUnit Y) (h : aeval x q • Y.map D = A.map (aeval x) * Y) :
    ∃ p₀, ∀ p ≥ p₀, p.Prime → ZeroCurvature q A p := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let _ : Algebra K[X] L := (aeval (R := K) x).toAlgebra
  let _ : Algebra (𝓞 K)[X] L := (aeval (R := 𝓞 K) x).toAlgebra
  have : IsScalarTower (𝓞 K)[X] K[X] L := .of_algebraMap_eq fun f => (aeval_map_algebraMap K x f).symm
  have : IsScalarTower K[X] (RatFunc K) L := .of_algebraMap_eq fun f => show aeval x f = _ by
    rw [hx, aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]
  have := IsLocalization.isAlgebraic (RatFunc K) (nonZeroDivisors K[X])
  have := Algebra.IsAlgebraic.trans K[X] (RatFunc K) L
  have := IsLocalization.isAlgebraic K (nonZeroDivisors (𝓞 K))
  have := Algebra.IsAlgebraic.trans (𝓞 K)[X] K[X] L
  have := FaithfulSMul.trans K[X] (RatFunc K) L
  have := FaithfulSMul.trans (𝓞 K)[X] K[X] L
  refine Converse.zeroCurvature D.toAddMonoidHom D.leibniz (FaithfulSMul.algebraMap_injective _ _) (fun f => ?_) hY h
  change D (aeval x f) = aeval x (derivative f)
  simpa [hD] using D.map_aeval (f.map (algebraMap (𝓞 K) K)) x

theorem Sys.Algebraic.flat {S : Sys K ι} (h : S.Algebraic) : S.Flat :=
  Sys.flat_iff.2 ⟨S.arithmetic, fun i j => (eisenstein (h i j)).imp fun M hM => ⟨hM.1, fun n => by
    convert (hM.2 n).nsmul (thin n) using 1
    push_cast; ring⟩⟩

theorem zeroCurvature_binomial {R : Type*} [CommRing R] (n k : ℤ) {p : ℕ} (hp : p.Prime) (hn : ¬ (p : ℤ) ∣ n) :
    ZeroCurvature ((n : R[X]) * (1 - X)) !![(k : R[X])] p := by
  have e (m : ℕ) : higher ((n : R[X]) * (1 - X)) !![(k : R[X])] m 0 0 = (∏ j ∈ Finset.range m, (k + j * n) : ℤ) := by
    induction m with
    | zero => simp [higher]
    | succ m ih => rw [Finset.prod_range_succ]; simp [higher, Matrix.mul_apply, ih, -Int.cast_prod]; ring
  have := Fact.mk hp
  obtain ⟨c, hc⟩ : (p : ℤ) ∣ ∏ j ∈ Finset.range p, (k + j * n) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hn ⊢
    push_cast
    exact Finset.prod_eq_zero (Finset.mem_range.2 (-k / n : ZMod p).val_lt) (by simp [hn])
  simp [ZeroCurvature, e, hc, apply_ite]

theorem not_zeroCurvature_exp {p : ℕ} (hp : p.Prime) : ¬ ZeroCurvature (1 : (𝓞 K)[X]) !![1] p := fun h => by
  have e (m : ℕ) : higher (1 : (𝓞 K)[X]) !![1] m 0 0 = 1 := by
    induction m <;> simp [higher, Matrix.mul_apply, *]
  have : IsUnit (algebraMap ℤ (𝓞 K) p) := by simpa [e, isUnit_iff_dvd_one] using h 0 0 0
  exact (Nat.prime_iff_prime_int.1 hp).not_isUnit (isUnit_of_map_unit _ _ this)

end PCurvatureTheory
