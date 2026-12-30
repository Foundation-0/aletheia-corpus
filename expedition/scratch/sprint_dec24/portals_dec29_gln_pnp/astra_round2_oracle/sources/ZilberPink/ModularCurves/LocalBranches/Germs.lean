import Mathlib
import ZilberPink.ModularCurves.LocalBranches.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology

namespace ZilberPinkModularCurves.P.AnalyticGerms

open ZilberPinkModularCurves.P

theorem ram_ram (e e' : ℕ+) (f : O) : ram e (ram e' f) = ram (e * e') f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  apply Subtype.ext
  show (((g ∘ fun t : ℂ => t ^ (e' : ℕ)) ∘ fun t : ℂ => t ^ (e : ℕ) : ℂ → ℂ) : G0) =
    ((g ∘ fun t : ℂ => t ^ ((e * e' : ℕ+) : ℕ) : ℂ → ℂ) : G0)
  congr 1
  funext t
  simp only [Function.comp, PNat.mul_coe, ← pow_mul]

theorem eventually_ne_of_analytic {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), h z ≠ 0 :=
  hh.continuousAt.eventually_ne h0

noncomputable def mk (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) : O := ⟨(h : G0), h, hh, rfl⟩

theorem isUnit_mk {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0) : IsUnit (mk h hh) := by
  refine isUnit_iff_exists_inv.mpr ⟨mk h⁻¹ (hh.inv h0), ?_⟩
  apply Subtype.ext
  show ((h * h⁻¹ : ℂ → ℂ) : G0) = ((fun _ => (1 : ℂ) : ℂ → ℂ) : G0)
  refine Germ.coe_eq.mpr ?_
  filter_upwards [eventually_ne_of_analytic hh h0] with z hz
  simp [hz]

theorem factor (f : O) (hf : f ≠ 0) : ∃ (k : ℕ) (u : O), IsUnit u ∧ f = tG ^ k * u := by
  obtain ⟨_, g, hg, rfl⟩ := f
  cases hord : analyticOrderAt g 0 with
  | top =>
    exact absurd (Subtype.ext (Germ.coe_eq.mpr (analyticOrderAt_eq_top.mp hord))) hf
  | coe n =>
    obtain ⟨h, hh, h0, hfac⟩ := hg.analyticOrderAt_eq_natCast.mp hord
    refine ⟨n, mk h hh, isUnit_mk hh h0, ?_⟩
    apply Subtype.ext
    show ((g : ℂ → ℂ) : G0) = ((fun t : ℂ => t : ℂ → ℂ) : G0) ^ n * (h : G0)
    rw [← Germ.coe_pow, ← Germ.coe_mul, Germ.coe_eq]
    filter_upwards [hfac] with z hz
    simp [hz]

theorem unit_exp (u : O) (hu : IsUnit u) : ∃ g : O, (u : G0) = Germ.map Complex.exp (g : G0) := by
  obtain ⟨_, h, hh, rfl⟩ := u
  have h0 : h 0 ≠ 0 := (hu.map ev).ne_zero
  set c := Complex.log (h 0)
  have ha : AnalyticAt ℂ (fun t => c + Complex.log (h t / h 0)) 0 := by
    refine analyticAt_const.add ?_
    refine (analyticAt_clog ?_).comp (hh.div_const)
    simp [h0, Complex.one_mem_slitPlane]
  refine ⟨mk _ ha, ?_⟩
  show ((h : ℂ → ℂ) : G0) = ((Complex.exp ∘ fun t => c + Complex.log (h t / h 0) : ℂ → ℂ) : G0)
  refine Germ.coe_eq.mpr ?_
  filter_upwards [eventually_ne_of_analytic hh h0] with z hz
  simp only [Function.comp, Complex.exp_add, c, Complex.exp_log h0,
    Complex.exp_log (div_ne_zero hz h0)]
  field_simp

instance nontrivialO : Nontrivial O := ⟨⟨tG, 0, localParameter_ne_zero⟩⟩

instance noZeroDivisorsO : NoZeroDivisors O := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨_, g, hg, rfl⟩ := a
  obtain ⟨_, k, hk, rfl⟩ := b
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
  · exact Or.inl (Subtype.ext (Germ.coe_eq.mpr h1))
  rcases hk.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
  · exact Or.inr (Subtype.ext (Germ.coe_eq.mpr h2))
  exfalso
  have h3 : ((g * k : ℂ → ℂ) : G0) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : G0) := congrArg Subtype.val hab
  have h4 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z * k z = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h3)
  obtain ⟨z, hz1, hz2, hz3⟩ := (h1.and (h2.and h4)).exists
  exact mul_ne_zero hz1 hz2 hz3

end ZilberPinkModularCurves.P.AnalyticGerms

namespace ZilberPinkModularCurves.P

theorem P0_holds : P0 :=
  ⟨AnalyticGerms.ram_ram, AnalyticGerms.factor, AnalyticGerms.unit_exp,
    NoZeroDivisors.to_isDomain O⟩

end ZilberPinkModularCurves.P
