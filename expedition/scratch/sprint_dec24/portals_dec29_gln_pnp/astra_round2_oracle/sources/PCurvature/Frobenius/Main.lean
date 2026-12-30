import PCurvature.Basic.BaseChange
import PCurvature.ConjugateConnections.Main
import PCurvature.StepanovMethod.Main
import PCurvature.Frobenius.UnitRoots
import PCurvature.Frobenius.Kronecker.Main
import PCurvature.Frobenius.Lengths.Main
import PCurvature.Frobenius.FramedModels.Main
import PCurvature.TraceFormula.Main

namespace PCurvatureTheory
open Frob Filter
variable {F ι : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Fintype ι] [DecidableEq ι]

theorem Conjugates.algebraic (U : Units) {V : (F ≃ₐ[ℚ] F) → Sys F ι} (hV : Conjugates V) (flat : (V 1).Flat) : (V 1).Algebraic := by
  have hq (σ τ) : (V σ).q = (V τ).q := (hV.q_eq σ).trans (hV.q_eq τ).symm
  obtain ⟨𝓜⟩ := nonempty_model hV.tame hq
  obtain ⟨N, pos, order⟩ := exists_order ι (F ≃ₐ[ℚ] F)
  refine (hV.irred 1).algebraic_of_torsion (C := (𝓜.b + 1) * (2 * 𝓜.b + 1)) pos fun p₀ => ?_
  have U := AtSplitPrimes.all fun σ => U F ι (V σ) (hV.isG σ) (hV.irred σ) (hV.tame σ)
  have P := AtSplitPrimes.all fun σ => AtSplitPrimes.all fun τ =>
    purity F ι (V σ) (V τ) (hq τ σ) (hV.isG σ) (hV.irred σ) (hV.tame σ) (hV.isG τ) (hV.irred τ) (hV.tame τ)
  obtain ⟨p, _, f, e, ⟨l, U, P⟩, he, h⟩ := 𝓜.conjugates_are_unit_root_crystals hV flat ((AtSplitPrimes.of_eventually (eventually_ge_atTop p₀)).and (U.and P))
  choose Φ G hG hg using h
  exact ⟨p, l, _, exists_reduction (he 1) (Φ 1) (hG 1) (hg 1) <| order p _ Φ (fun σ τ => congrArg (Polynomial.map f) (𝓜.q_eq σ τ))
    (fun σ _ hn _ hα => ⟨_, (𝓜.T σ).m_pos, det_frob_pow (Φ σ) hn hα⟩) (fun σ => U σ e _ (he σ) (Φ σ))
    (fun σ τ => P σ τ e _ _ (he σ) (he τ) (Φ σ) (Φ τ)) (exists_conj hV he Φ) 1⟩

theorem Sys.AlgebraicMonodromy.algebraic (K : Hull.TheoremK) (U : Units) [Nonempty ι] {S : Sys ℂ ι}
    (flat : S.Flat) (irr : S.Irred) (tame : S.Tame) (h : S.AlgebraicMonodromy) : S.Algebraic := by
  obtain ⟨F, _, _, _, e, V, eq, hV⟩ := exists_conjugates K flat.isG irr tame h
  have flat : ((V 1).map e).Flat := Sys.flat_iff.2 ⟨(Sys.arithmetic_map e).2 (V 1).arithmetic, eq ▸ (Sys.flat_iff.1 flat).2⟩
  simpa only [Sys.Algebraic, eq] using (Sys.algebraic_map e).2 (hV.algebraic U ((Sys.flat_map e).1 flat))

end PCurvatureTheory
