import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.Statement

open scoped ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA.Volume
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer PP PP.Sub

namespace TauAtSmul
variable (A : Host) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem relIndex_pow_map_eq_mul_length (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (hker : A.B.bar ℓ (S ⊓ comap (intCastMatrix₂ A.F t) (⊥ : A.M.Sub κ)) = A.B.bar ℓ S ⊓ comap t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.B.bar ℓ S).map t) ((A.pl ℓ).T.pw ϑ ((A.B.bar ℓ S).map t)) =
      ENNReal.ofReal (ϑ * FiniteLengthSystem.lg (S.map (intCastMatrix₂ A.F t))) := by
  have e := PlaceTorsion.rel_piPow_map_add t (A.B.bar_pure ℓ S).1 (hker ▸ (A.B.bar_pure ℓ _).1) h
  rw [← hker, (A.B.bar_pure ℓ S).2, (A.B.bar_pure ℓ _).2, FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (FiniteLengthSystem.length_nonneg₃ _)) (mul_nonneg h (FiniteLengthSystem.length_nonneg₃ _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e

end TauAtSmul

theorem tauAtSmul (bar : BarBasics) : TauAtSmul := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : intCastMatrix₂ A.F (q • t) = (q : A.F) • intCastMatrix₂ A.F t := by
    ext
    simp [intCastMatrix₂]
  have hC := (A.pl ℓ).T.map_mem'' t _ (A.B.bar_pure ℓ S).1.1
  have e' : (A.B.bar ℓ S).map (q • t) = (A.pl ℓ).T.pw (padicValInt ℓ q) ((A.B.bar ℓ S).map t) := by
    rw [← A.B.ell ℓ _ hC q hq, Sub.map_map, Matrix.smul_mul, Matrix.one_mul]
  rw [ArithOver.tauAtE, e, map_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit,
    (A.pl ℓ).T.rel_add (map_smul_le q t _) (bar A ℓ t S).2.2.2, e',
    TauAtSmul.relIndex_pow_map_eq_mul_length A ℓ t S (bar A ℓ t S).2.2.1 (Nat.cast_nonneg _), ArithOver.tauAtE]

end AbcNumberFields.DegreeFree.Laws.CurveA.Volume
