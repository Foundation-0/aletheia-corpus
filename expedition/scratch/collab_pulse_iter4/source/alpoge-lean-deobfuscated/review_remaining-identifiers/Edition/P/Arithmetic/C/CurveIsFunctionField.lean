/- Reading edition
Proves a curve with finite extension over F(t) is a finitely generated field of
transcendence degree one with algebraically closed constants, by exhibiting t as a
transcendence basis.
-/

module
public import P.Arithmetic.U.UniformityCountingStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open IntermediateField

namespace CurveFieldIsOneVar
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem fg_top_of_finite_dimensional_adjoin (t : K) [FiniteDimensional F⟮t⟯ K] :
    (⊤ : IntermediateField F K).FG := by
  have : Algebra.EssFiniteType F F⟮t⟯ :=
    IntermediateField.essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_singleton t))
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.comp F F⟮t⟯ K
  exact fg_top F K

theorem trdeg_eq_one_of_finite (t : K) (ht : Transcendental F t) [FiniteDimensional F⟮t⟯ K] :
    Algebra.trdeg F K = 1 := by
  have hb : IsTranscendenceBasis F ![t] := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_iff_transcendental.mpr ht, ?_⟩
    have hr : Set.range ![t] = {t} := by simp
    rw [hr, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  simpa using hb.cardinalMk_eq_trdeg.symm

end CurveFieldIsOneVar

open CurveFieldIsOneVar in
theorem curve_is_function_field : CurveFieldIsOneVar := by
  intro F K _ _ _ h
  obtain ⟨⟨t, ht, hfin⟩, hclosed⟩ := h
  exact ⟨fg_top_of_finite_dimensional_adjoin t, trdeg_eq_one_of_finite t ht, fun x hx => hclosed x hx⟩

end ArithmeticCore.HankelDeterminantsAndCurves
