import Mathlib
import ZilberPink.ModularCurves.LocalBranches.Statements
import ZilberPink.ModularCurves.LocalBranches.Germs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology Polynomial
open scoped ContDiff

namespace ZilberPinkModularCurves.P.AnalyticGerms

open ZilberPinkModularCurves.P

theorem isInvertible_smulRight {c : ℂ} (hc : c ≠ 0) :
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c⁻¹) ?_ ?_ <;>
  · apply ContinuousLinearMap.ext_ring
    simp [hc]

theorem p1_main (F : Polynomial O) (y0 : ℂ) (hF : (F.map ev).rootMultiplicity y0 = 1) :
    ∃ y : O, ev y = y0 ∧ F.IsRoot y := by
  set p := F.map ev with hpdef
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, rootMultiplicity_zero] at hF
    exact absurd hF (by norm_num)
  have hroot : p.IsRoot y0 := (rootMultiplicity_pos hp0).mp (by omega)
  have hder : (derivative p).eval y0 ≠ 0 := fun h => by
    have := (one_lt_rootMultiplicity_iff_isRoot hp0).mpr ⟨hroot, h⟩
    omega
  choose g hg hgF using fun j => (F.coeff j).2
  set d := F.natDegree
  set G : ℂ × ℂ → ℂ := fun v => ∑ j ∈ Finset.range (d + 1), g j v.1 * v.2 ^ j with hGdef
  have hGa : AnalyticAt ℂ G (0, y0) := by
    have h := Finset.analyticAt_sum (𝕜 := ℂ) (c := ((0 : ℂ), y0))
      (f := fun j (v : ℂ × ℂ) => g j v.1 * v.2 ^ j) (Finset.range (d + 1))
      (fun j _ => by
        have hfst : AnalyticAt ℂ (fun v : ℂ × ℂ => v.1) ((0 : ℂ), y0) := analyticAt_fst
        exact ((hg j).comp_of_eq hfst rfl).mul (analyticAt_snd.pow j))
    convert h using 1
    funext v
    simp [G, Finset.sum_apply]
  have hgv : ∀ j, g j 0 = ev (F.coeff j) := fun j => by
    have hv : ev (F.coeff j) = Germ.valueRingHom ((F.coeff j : O) : G0) := rfl
    rw [hv, ← hgF j]
    rfl
  have hG0 : ∀ y, G (0, y) = p.eval y := by
    intro y
    rw [eval_eq_sum_range' (n := d + 1)
      (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_map, hgv j]
  have hGd : HasFDerivAt G (fderiv ℂ G (0, y0)) (0, y0) := hGa.differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (fun y => G (0, y))
      (fderiv ℂ G (0, y0) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) y0 :=
    hGd.comp y0 (hasFDerivAt_prodMk_right (0 : ℂ) y0)
  have hpd : HasFDerivAt (fun y => G (0, y))
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((derivative p).eval y0)) y0 := by
    have hfun : (fun y => G (0, y)) = fun y => p.eval y := funext hG0
    rw [hfun]
    exact (p.hasDerivAt y0).hasFDerivAt
  have hinv : (fderiv ℂ G (0, y0) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [hcomp.unique hpd]
    exact isInvertible_smulRight hder
  have hc : ContDiffAt ℂ ω G (0, y0) := hGa.contDiffAt
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set ψ := hc.implicitFunction pn hinv
  have hψa : AnalyticAt ℂ ψ 0 := (hc.contDiffAt_implicitFunction pn hinv).analyticAt
  have hψ0 : ψ 0 = y0 := hc.implicitFunction_apply_self pn hinv
  have hψeq : ∀ᶠ x in 𝓝 (0 : ℂ), G (x, ψ x) = G (0, y0) :=
    hc.eventually_apply_implicitFunction pn hinv
  have hGz : G (0, y0) = 0 := by rw [hG0]; exact hroot
  refine ⟨mk ψ hψa, hψ0, ?_⟩
  have key : ((fun x => G (x, ψ x) : ℂ → ℂ) : G0) = 0 := by
    refine Germ.coe_eq.mpr ?_
    filter_upwards [hψeq] with x hx
    rw [hx, hGz]
  have hexp : ((fun x => G (x, ψ x) : ℂ → ℂ) : G0) =
      ∑ j ∈ Finset.range (d + 1), ((g j : ℂ → ℂ) : G0) * ((ψ : ℂ → ℂ) : G0) ^ j := by
    have h := map_sum (Germ.coeRingHom (𝓝 (0 : ℂ))) (fun j => g j * ψ ^ j) (Finset.range (d + 1))
    simp only [map_mul, map_pow] at h
    refine Eq.trans ?_ h
    show ((fun x => G (x, ψ x) : ℂ → ℂ) : G0) = (((∑ j ∈ Finset.range (d + 1), g j * ψ ^ j) : ℂ → ℂ) : G0)
    congr 1
    funext x
    simp [G, Finset.sum_apply]
  show eval (mk ψ hψa) F = 0
  rw [eval_eq_sum_range]
  apply Subtype.ext
  show O.subtype (∑ j ∈ Finset.range (d + 1), F.coeff j * mk ψ hψa ^ j) = O.subtype 0
  rw [map_sum, map_zero, ← key, hexp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, hgF j]
  rfl

end ZilberPinkModularCurves.P.AnalyticGerms

namespace ZilberPinkModularCurves.P

theorem P1_holds : P1 := AnalyticGerms.p1_main

end ZilberPinkModularCurves.P
