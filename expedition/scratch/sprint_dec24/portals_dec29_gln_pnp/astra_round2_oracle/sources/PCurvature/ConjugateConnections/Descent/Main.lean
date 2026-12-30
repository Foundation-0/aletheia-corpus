import PCurvature.ConjugateConnections.Descent.Equivalences
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace PCurvatureTheory.Conjugate

open Polynomial Matrix Filter Topology Descent
open scoped PowerSeries Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S T : Sys ℂ ι} {q : ℂ[X]}

namespace Descent

noncomputable def copies (S : Sys ℂ ι) : Sys ℂ (ι × ι) := ⟨S.q, S.A ⊗ₖ 1, S.unit⟩

theorem fund_copies (S : Sys ℂ ι) : (copies S).fund = S.fund ⊗ₖ 1 := by
  let O : Sys ℂ ι := ⟨1, 0, by simp⟩
  have h : O.Solves (1 : Matrix ι ι ℂ⟦X⟧) := Sys.solves_iff.2 fun i j => by by_cases e : i = j <;> simp [O, one_apply, e]
  rw [Sys.Solves.eq_fund h (Matrix.map_one _ (map_zero _) (map_one _)), ← Sys.fund_tensor]
  simp [copies, Sys.tensor, O]

theorem det_coe (G : Matrix ι ι ℂ[X]) : (G.map fun a : ℂ[X] => (a : ℂ⟦X⟧)).det = (G.det : ℂ[X]) :=
  ((coeToPowerSeries.ringHom (R := ℂ)).map_det G).symm

theorem exists_block {G d} (g : Sys.Gauge (copies S) (copies T) G d) (hI : S.Irred) : ∃ B, Sys.Gauge S T B d := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, by simp, g.2.1, Subsingleton.elim _ _⟩
  obtain ⟨⟨a, k⟩, ⟨b, l⟩, hG⟩ : ∃ i j, G i j ≠ 0 := by
    by_contra! h
    exact g.1 (det_eq_zero_of_row_eq_zero (Classical.arbitrary _) (h _))
  obtain ⟨c, -, hc⟩ := g.exists_fund
  let B := G.submatrix (·, k) (·, l)
  obtain ⟨c, hc⟩ : ∃ c : Matrix ι ι ℂ, (d : ℂ⟦X⟧) • (T.fund * c.map (PowerSeries.C (R := ℂ))) = B.map (fun a : ℂ[X] => (a : ℂ⟦X⟧)) * S.fund :=
    ⟨c.submatrix (·, k) (·, l), Matrix.ext fun i j => by
      simpa [B, fund_copies, mul_apply, Fintype.sum_prod_type, one_apply] using congrFun₂ hc (i, k) (j, l)⟩
  refine ⟨B, fun h0 => ?_, g.2.1, Matrix.ext fun i j => by
    simpa [B, copies, mul_apply, Fintype.sum_prod_type, one_apply] using congrFun₂ g.2.2 (i, k) (j, l)⟩
  have h1 : (c.map (PowerSeries.C (R := ℂ))).det = PowerSeries.C c.det := (RingHom.map_det _ _).symm
  obtain ⟨v, hv, h2⟩ := (exists_mulVec_eq_zero_iff (M := c)).2 (by
    simpa [det_coe, h0, h1, g.2.1, ((isUnit_iff_isUnit_det _).1 T.isUnit_fund).ne_zero] using congrArg det hc)
  have h3 : c.map (PowerSeries.C (R := ℂ)) *ᵥ (PowerSeries.C (R := ℂ) ∘ v) = 0 := funext fun i => by simp [← RingHom.map_mulVec, h2]
  have h4 := congrArg (· *ᵥ (PowerSeries.C (R := ℂ) ∘ v)) hc.symm
  simp only [smul_mulVec, ← mulVec_mulVec, h3, mulVec_zero, smul_zero] at h4
  have h5 := hI (.of fun i j => B a i * C (v j)) (by
    simpa [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, mul_right_comm] using congrFun h4 a)
  exact hv (funext fun j => by simpa [B, hG] using congrFun₂ h5 b j)

theorem exists_regular {G d} (g : Sys.Gauge S T G d) : ∃ G d, Sys.Gauge S T G d ∧ d.eval 0 ≠ 0 ∧ G.det.eval 0 ≠ 0 := by
  obtain ⟨c, hu, hc⟩ := g.exists_fund
  obtain ⟨U, hU, h⟩ : ∃ U, IsUnit U ∧ G.map (fun a : ℂ[X] => (a : ℂ⟦X⟧)) = (d : ℂ⟦X⟧) • U := by
    obtain ⟨F, hF⟩ := S.isUnit_fund
    refine ⟨_, (T.isUnit_fund.mul (hu.map (PowerSeries.C (R := ℂ)).mapMatrix)).mul F⁻¹.isUnit, ?_⟩
    rw [← Matrix.smul_mul, RingHom.mapMatrix_apply, hc, ← hF, F.mul_inv_cancel_right]
  obtain ⟨d', e, hd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd d g.2.1 0
  generalize rootMultiplicity 0 d = n at e
  rw [C_0, sub_zero] at e hd
  rw [X_dvd_iff] at hd
  subst e
  have dvd (i j) : X ^ n ∣ G i j := by
    have : PowerSeries.X ^ n ∣ (G i j : ℂ⟦X⟧) := ⟨d' * U i j, by simpa [mul_assoc] using congrFun₂ h i j⟩
    simpa [X_pow_dvd_iff, PowerSeries.X_pow_dvd_iff] using this
  obtain ⟨G, rfl⟩ : ∃ G', G = (X ^ n : ℂ[X]) • G' := ⟨.of fun i j => (dvd i j).choose, Matrix.ext fun i j => (dvd i j).choose_spec⟩
  replace h : G.map (fun a : ℂ[X] => (a : ℂ⟦X⟧)) = (d' : ℂ⟦X⟧) • U :=
    Matrix.ext fun i j => by simpa [mul_assoc, PowerSeries.X_ne_zero] using congrFun₂ h i j
  have h1 : IsUnit ((G.det : ℂ[X]) : ℂ⟦X⟧) := by
    rw [← det_coe, h, det_smul]
    exact ((PowerSeries.isUnit_iff_constantCoeff.2 (by simpa using hd)).pow _).mul ((isUnit_iff_isUnit_det _).1 hU)
  refine ⟨G, d', ?_, by rwa [← coeff_zero_eq_eval_zero], by simpa [PowerSeries.isUnit_iff_constantCoeff, coeff_zero_eq_eval_zero] using h1⟩
  simpa [gauge_iff, defect_smul] using g

end Descent

theorem Equivalent.exists_isG {A} (h : Equivalent S.q (S.A ⊗ₖ (1 : Matrix ι ι ℂ[X])) q A) (hI : S.Irred) (hG : Galochkin q A) :
    ∃ (T : Sys ℂ ι) (G d : _), T.IsG ∧ Sys.Gauge S T G d := by
  obtain ⟨T, hT, h'⟩ := exists_arithmetic h hG.2.1
  obtain ⟨G, d, g⟩ := exists_gauge (S := copies S) (T := copies T) hG.1 h h'
  obtain ⟨B, g⟩ := exists_block g hI
  have h1 : (copies T).IsG := isG_of_equivalent (T := copies T) h' (fun k => ⟨(hT k).1, fun i j => by
    by_cases e : i.2 = j.2 <;> simp [copies, one_apply, e, (hT k).2, isAlgebraic_zero]⟩) hG
  exact ⟨T, B, d, ⟨hT, fun i j => by simpa [fund_copies] using h1.2 (i, i) (j, i)⟩, g⟩

theorem Has.gauge {c G d} (h : Has S q c) (g : Sys.Gauge S T G d) : ∃ q', Has T q' c := by
  obtain ⟨G, d, g, hd, hG⟩ := exists_regular g
  obtain ⟨h0, Y, hY, hS⟩ := h
  have hT : T.q.eval 0 ≠ 0 := coeff_zero_eq_eval_zero T.q ▸ T.unit.ne_zero
  refine ⟨q * T.q * d * G.det, by simp [h0, hT, hd, hG], fun a x => (d.eval x)⁻¹ • (G.map (eval x) * Y a x), ?_, ?_⟩ <;> intro a ha <;>
    obtain ⟨⟨⟨hq, hT⟩, hd⟩, hG⟩ := by simpa only [eval_mul, mul_ne_zero_iff] using ha
  all_goals obtain ⟨h1, h2, h3⟩ := hY a hq
  · have an (p : ℂ[X]) : AnalyticAt ℂ (p.eval ·) a := AnalyticOnNhd.eval_polynomial p a trivial
    refine ⟨fun i j => ((an d).inv hd).mul (Finset.analyticAt_fun_sum _ fun k _ => (an (G i k)).mul (h1 k j)), ?_,
      h3.mono fun z h => h.mono fun x h => by simp only [h, Matrix.smul_mul, Matrix.mul_assoc]⟩
    have e : (G.map (eval a)).det = G.det.eval a := ((evalRingHom a).map_det G).symm
    simpa [isUnit_iff_isUnit_det, e, hd, hG] using h2
  · refine ⟨hT, ?_⟩
    filter_upwards [(hS a hq).2, S.q.continuousAt.eventually_ne (hS a hq).1, d.continuousAt.eventually_ne hd,
      eventually_all.2 fun i => eventually_all.2 fun j => (h1 i j).eventually_analyticAt] with x hx hq hd h1 i j
    have h2 (i) : HasDerivAt (Y a · i j) (((S.q.eval x)⁻¹ • (S.A.map (eval x) * Y a x)) i j) x := by
      simpa [← hx, hq] using (h1 i j).differentiableAt.hasDerivAt
    have h3 : HasDerivAt (fun x => (G.map (eval x) * Y a x) i j)
        (((G.map derivative).map (eval x) * Y a x) i j + (G.map (eval x) * ((S.q.eval x)⁻¹ • (S.A.map (eval x) * Y a x))) i j) x :=
      (HasDerivAt.fun_sum fun k _ => ((G i k).hasDerivAt x).fun_mul (h2 k)).congr_deriv Finset.sum_add_distrib
    have h4 := congrArg (fun M : Matrix ι ι ℂ => (M * Y a x) i j) (g.map_eq (evalRingHom x))
    simp only [coe_evalRingHom, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, smul_eq_mul] at h3 h4 ⊢
    rw [(((d.hasDerivAt x).fun_inv hd).fun_mul h3).deriv]
    field_simp
    linear_combination h4

end PCurvatureTheory.Conjugate
