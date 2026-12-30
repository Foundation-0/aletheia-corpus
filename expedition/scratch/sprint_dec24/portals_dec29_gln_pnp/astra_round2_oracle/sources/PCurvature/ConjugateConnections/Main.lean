import PCurvature.ConjugateConnections.CommonNumberField

namespace PCurvatureTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem exists_conjugates (K : Hull.TheoremK) {S : Sys ℂ ι} (hG : S.IsG) (hI : S.Irred) (hT : S.Tame) (hA : S.AlgebraicMonodromy) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F) (e : F →+* ℂ) (T : (F ≃ₐ[ℚ] F) → Sys F ι),
      ((T 1).map e).fund = S.fund ∧ Conjugates T := Conjugate.exists_family K hG hI hT hA

end PCurvatureTheory
