/- Reading edition
Proves that for a function field of transcendence degree one, dt is nonzero for
transcendental t and every Kähler differential is a multiple of dt, via a basis built from
polynomial differentials.
-/

module
public import P.Arithmetic.I.IntegralBasisStatements
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.FieldTheory.Perfect

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
namespace DifferentialsRankOne

open Polynomial

def polynomialDifferentialBasis {k : Type} [Field k] : Module.Basis Unit k[X] Ω[k[X]⁄k] :=
  (Module.Basis.singleton Unit k[X]).map (KaehlerDifferential.polynomialEquiv k).symm

theorem polynomialDifferentialBasis_apply {k : Type} [Field k] (u : Unit) :
    polynomialDifferentialBasis (k := k) u = KaehlerDifferential.D k k[X] X := by
  simp [polynomialDifferentialBasis, KaehlerDifferential.polynomialEquiv_symm]

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem exists_pair_det_eq_vanishingProduct (hAlg21 : Algebra.trdeg k K = 1) (t : K) (ht : Transcendental k t) :
    ∃ b : Module.Basis Unit K Ω[K⁄k], b () = KaehlerDifferential.D k K t := by
  let _ : Algebra k[X] K := (aeval t).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap k[X] K) := (transcendental_iff_injective).1 ht
  let _ : Algebra (FractionRing k[X]) K := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower k[X] (FractionRing k[X]) K :=
    IsScalarTower.of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap hinj p).symm
  have : IsScalarTower k k[X] K := IsScalarTower.of_algebraMap_eq fun c => (aeval_C t c).symm
  have : IsScalarTower k (FractionRing k[X]) K := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k k[X] (FractionRing k[X]),
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hbasis : IsTranscendenceBasis k (fun _ : Unit => t) :=
    AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
      ((algebraicIndependent_singleton_iff ()).2 ht) (by simp [hAlg21])
  have : Algebra.IsAlgebraic (FractionRing k[X]) K := by
    refine (hbasis.isAlgebraic_iff).2 fun _ => ?_
    have : t = algebraMap (FractionRing k[X]) K (algebraMap k[X] (FractionRing k[X]) X) := by
      rw [← IsScalarTower.algebraMap_apply]; exact (aeval_X t).symm
    rw [this]; exact isAlgebraic_algebraMap _
  have : Algebra.IsSeparable (FractionRing k[X]) K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale (FractionRing k[X]) K := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale k[X] (FractionRing k[X]) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors k[X])
  have : Algebra.FormallyEtale k[X] K := Algebra.FormallyEtale.comp k[X] (FractionRing k[X]) K
  refine ⟨(Algebra.TensorProduct.basis K polynomialDifferentialBasis).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] K), ?_⟩
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, polynomialDifferentialBasis_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply, KaehlerDifferential.mapBaseChange_tmul,
    one_smul, KaehlerDifferential.map_D]
  congr 1
  exact aeval_X t

end DifferentialsRankOne

open DifferentialsRankOne in
theorem differentials_spanned_by_dt : DifferentialsRankOne := by
  intro k K _ _ _ _ hK t ht
  obtain ⟨b, hb⟩ := exists_pair_det_eq_vanishingProduct hK.trdeg t ht
  refine ⟨hb ▸ b.ne_zero (), fun w => ⟨b.repr w (), ?_⟩⟩
  rw [← hb]
  conv_lhs => rw [← b.sum_repr w]
  simp

end ArithmeticCore.HankelDeterminantsAndCurves
