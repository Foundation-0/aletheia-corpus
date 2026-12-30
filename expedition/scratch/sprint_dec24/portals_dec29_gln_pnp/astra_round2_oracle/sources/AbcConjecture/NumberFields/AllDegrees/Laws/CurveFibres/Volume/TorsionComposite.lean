import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.Statement

open scoped ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA.Volume
open AbcFoundations AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace TauAtMul
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem intMatrixCast_mul (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    intCastMatrix₂ R (s * t) = intCastMatrix₂ R s * intCastMatrix₂ R t :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem map_inf_ker (A : Host) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ PP.Sub.comap (intCastMatrix₂ A.F (s * t)) (⊥ : A.M.Sub μ)).map (intCastMatrix₂ A.F t) =
      S.map (intCastMatrix₂ A.F t) ⊓ PP.Sub.comap (intCastMatrix₂ A.F s) ⊥ := by
  rw [intMatrixCast_mul, ← PP.Sub.comap_comap, PP.Sub.map_inf_comap]

end TauAtMul

open TauAtMul in
theorem tauAtMul (bar : BarBasics) : TauAtMul := by
  intro A ℓ ι κ μ _ _ _ s t S
  have hXY := (bar A ℓ t S).2.2.2
  have hK : A.B.bar ℓ (S.map (intCastMatrix₂ A.F t)) ⊓ PP.Sub.comap s ⊥ ⊓ (A.B.bar ℓ S).map t =
      (A.B.bar ℓ S ⊓ PP.Sub.comap (s * t) ⊥).map t := by
    rw [← PP.Sub.comap_comap, PP.Sub.map_inf_comap, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.B.tauAtE ℓ (s * t) S = A.B.tauAtE ℓ s (S.map (intCastMatrix₂ A.F t)) +
      (A.B.pl ℓ).T.rel ((A.B.bar ℓ (S.map (intCastMatrix₂ A.F t))).map s) (((A.B.bar ℓ S).map t).map s) := by
    rw [ArithOver.tauAtE, intMatrixCast_mul, ← PP.Sub.map_map, ← PP.Sub.map_map]
    exact (A.B.pl ℓ).T.rel_add (PP.Sub.map_mono s hXY) (bar A ℓ s (S.map (intCastMatrix₂ A.F t))).2.2.2
  have h₂ := (A.B.pl ℓ).T.rel_eq_map_add_ker s hXY
  rw [← (A.B.pl ℓ).T.rel_inf (_ ⊓ _), hK] at h₂
  have h₃ : A.B.tauAtE ℓ t (S ⊓ PP.Sub.comap (intCastMatrix₂ A.F (s * t)) (⊥ : A.M.Sub μ)) =
      (A.B.pl ℓ).T.rel (A.B.bar ℓ (S.map (intCastMatrix₂ A.F t)) ⊓ PP.Sub.comap s ⊥)
        ((A.B.bar ℓ S ⊓ PP.Sub.comap (s * t) ⊥).map t) := by
    rw [ArithOver.tauAtE, map_inf_ker, (bar A ℓ s (S.map (intCastMatrix₂ A.F t))).2.2.1, (bar A ℓ (s * t) S).2.2.1]
  rw [h₁, h₃, add_assoc, ← h₂]
  rfl

end AbcNumberFields.DegreeFree.Laws.CurveA.Volume
