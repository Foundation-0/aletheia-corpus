import PCurvature.TraceFormula.PadicCrystal
import PCurvature.TraceFormula.RankinPurity

namespace PCurvatureTheory
open Trace Trace.Padic

theorem purity : Purity := by
  intro F _ _ ι _ _ S S' hq _ irred tame _ irred' tame'
  obtain ⟨p₀, large⟩ := Filter.eventually_atTop.1 (eventually_apart S.q_ne_zero tame.1)
  refine ⟨p₀, 1, one_ne_zero, fun p _ hp _ f T T' hT hT' Φ Φ' j conj n hn α hα a ha b hb => ?_⟩
  have good {S₁ : Sys F ι} {T : Sys ℤ_[p] ι} (hq : S₁.q = S.q) (irred : S₁.Irred) (tame : S₁.Tame) (hT : T.map (algebraMap ℤ_[p] ℚ_[p]) = S₁.map f)
      (Φ : Crystal T) : IsCrystal (T.map incl) p (lift Φ) ∧ (T.map incl).Irred := by
    have e : T.map incl = (S₁.map f).map (algebraMap ℚ_[p] ℂ_[p]) := by
      rw [← hT]
      simp only [Sys.map, Polynomial.map_map, Matrix.map_map, Function.comp_def]; rfl
    have tame₁ := (Sys.tame_map f tame.1).2 tame
    refine ⟨isCrystal Φ ?_ (e ▸ (Sys.tame_map _ tame₁.1).2 tame₁), by rwa [e, Sys.irred_map, Sys.irred_map]⟩
    change Apart (T.map incl).q
    rw [e]
    simpa only [Sys.map, hq, Polynomial.map_map] using large p hp f
  have same : T'.q = T.q := Polynomial.map_injective (algebraMap ℤ_[p] ℚ_[p]) Subtype.coe_injective
    ((congrArg Sys.q hT').trans ((congrArg (Polynomial.map f) hq).trans (congrArg Sys.q hT).symm))
  have zero {n} (hn : 0 < n) : 0 ∈ T.points n :=
    ⟨zero_pow (NeZero.ne _), by rw [← Polynomial.coeff_zero_eq_aeval_zero', norm_incl, PadicInt.isUnit_iff.1 T.unit]⟩
  have lift' {n α} (hn : 0 < n) (hα : α ∈ T.points n) : frobAt (T.q.map incl) p (lift Φ') α n = Φ'.frob n α := by
    rw [← same]; exact frobAt_lift Φ' hn (by rwa [Sys.points, same])
  have h := good rfl irred tame hT Φ
  have h' := good hq irred' tame' hT' Φ'
  rw [← frobAt_lift Φ hn hα] at ha
  rw [← frobAt_lift Φ hn (zero hn)] at hb
  refine Rankin.purity (q := T.q.map incl) (S := ![T.map incl, T'.map incl]) (g := ![lift Φ, lift Φ']) j.toRingHom
    (Fin.forall_fin_two.2 ⟨rfl, congrArg (Polynomial.map incl) same⟩) (Fin.forall_fin_two.2 ⟨h.1, h'.1⟩) (Fin.forall_fin_two.2 ⟨h.2, h'.2⟩)
    (Fin.forall_fin_two.2 ⟨det_lift Φ, det_lift Φ'⟩) (fun n hn α hα => ?_) 0 hn ((mem_points_iff hn).2 hα) ha hb
  rw [mem_points_iff hn] at hα
  suffices (j (Φ.trace n α + Φ'.trace n α)).im = 0 by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, frobAt_lift Φ hn hα, frobAt_lift Φ hn (zero hn), lift' hn hα,
      lift' hn (zero hn), Crystal.trace, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using this
  simp [conj n hn α hα]

end PCurvatureTheory
