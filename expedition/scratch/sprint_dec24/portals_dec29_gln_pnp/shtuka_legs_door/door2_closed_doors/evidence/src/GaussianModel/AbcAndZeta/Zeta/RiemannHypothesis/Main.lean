import ForMathlib.LFunction.Artin.OneSidedBound
import ForMathlib.NumberField.Place.ValuationRing
import GaussianModel.AbcAndZeta.Zeta.CastelnuovoSeveri
import GaussianModel.AbcAndZeta.Zeta.RiemannHypothesis.ErrorTerms
later_mathlib

theorem NumberField.riemannHypothesis (K : Type) [Field K] [NumberField K] :
    RiemannHypothesis K := by
  obtain ⟨L, _, _, _, _, ⟨i⟩⟩ := exists_isGalois_isSquare K
  obtain ⟨q, hq, Q, hQ, inequality⟩ := ExplicitFormula.exists_castelnuovoSeveri L
  exact .of_hasOneSidedPrimeBound i hq hQ
    (inequality.exists_primeError_le_linear hq (frobeniusVonMangoldt_nonneg L) hQ)
