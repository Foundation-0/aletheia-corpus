import Mathlib
import ZilberPink.ModularCurves.LocalBranches.Statements
import ZilberPink.ModularCurves.LocalBranches.Germs
import ZilberPink.ModularCurves.LocalBranches.ImplicitFunction
import ZilberPink.ModularCurves.LocalBranches.Root

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.P
namespace SplitRootGerms

open Polynomial Filter Topology

noncomputable section

theorem exists_ram_map_eq_prod_of_natDegree (n : ℕ) : ∀ F : O[X], F.Monic → F.natDegree = n →
    ∃ (e : ℕ+) (m : Multiset O), F.map (ram e) = (m.map fun a => X - C a).prod := by
  induction n with
  | zero =>
    intro F hF hn
    refine ⟨1, 0, ?_⟩
    rw [Multiset.map_zero, Multiset.prod_zero, eq_one_of_monic_natDegree_zero hF hn,
      Polynomial.map_one]
  | succ n ih =>
    intro F hF hn
    have hFm : (F.map ev).Monic := hF.map ev
    have hdeg : (F.map ev).natDegree = n + 1 := by rw [hF.natDegree_map, hn]
    have hF0 : F.map ev ≠ 0 := hFm.ne_zero
    obtain ⟨y0, hy0⟩ := IsAlgClosed.exists_root (F.map ev) (by
      rw [degree_eq_natDegree hF0, hdeg]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨e, y, -, hy⟩ := root_lifts_after_ramification F y0 hF0 hy0
    have hFe : (F.map (ram e)).Monic := hF.map _
    have hQ := mul_divByMonic_eq_iff_isRoot.mpr hy
    have hQm : (F.map (ram e) /ₘ (X - C y)).Monic :=
      (monic_X_sub_C y).of_mul_monic_left (by rw [hQ]; exact hFe)
    have hQd : (F.map (ram e) /ₘ (X - C y)).natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C y), hF.natDegree_map, hn, natDegree_X_sub_C]
      omega
    obtain ⟨e2, m2, hm2⟩ := ih _ hQm hQd
    refine ⟨e2 * e, ram e2 y ::ₘ m2, ?_⟩
    rw [← ram_comp P0_holds, ← Polynomial.map_map, ← hQ, Polynomial.map_mul, hm2,
      Multiset.map_cons, Multiset.prod_cons, Polynomial.map_sub, map_X, map_C]

def germConstPolyHom : G0 →+* Germ (𝓝 (0 : ℂ)) ℂ[X] where
  toFun f := Germ.map (fun z : ℂ => C z) f
  map_one' := by
    show Germ.map _ ((fun _ => (1 : ℂ) : ℂ → ℂ) : G0) = ((fun _ => (1 : ℂ[X]) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
    rw [Germ.map_coe]
    congr 1
  map_mul' f g := Germ.inductionOn₂ f g fun f g => by
    show Germ.map _ ((f * g : ℂ → ℂ) : G0) = Germ.map _ (f : G0) * Germ.map _ (g : G0)
    rw [Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_mul]
    congr 1
    try (funext z; simp)
  map_zero' := by
    show Germ.map _ ((fun _ => (0 : ℂ) : ℂ → ℂ) : G0) = ((fun _ => (0 : ℂ[X]) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
    rw [Germ.map_coe]
    congr 1
    try (funext z; simp)
  map_add' f g := Germ.inductionOn₂ f g fun f g => by
    show Germ.map _ ((f + g : ℂ → ℂ) : G0) = Germ.map _ (f : G0) + Germ.map _ (g : G0)
    rw [Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_add]
    congr 1
    try (funext z; simp)

def analyticGermConstPolyHom : O →+* Germ (𝓝 (0 : ℂ)) ℂ[X] := germConstPolyHom.comp O.subtype

theorem analyticGermConstPolyHom_apply (b : O) :
    analyticGermConstPolyHom b = ((fun s => C (fn b s) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  show Germ.map _ (b : G0) = _
  rw [← fn_germ b, Germ.map_coe]
  rfl

theorem analyticGermConstPolyHom_ram_apply (e : ℕ+) (b : O) :
    analyticGermConstPolyHom (ram e b) = ((fun s => C (fn b (s ^ (e : ℕ))) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  show Germ.map _ ((b : G0).compTendsto (fun t : ℂ => t ^ (e : ℕ)) (tendsto_pow_zero e)) = _
  rw [← fn_germ b, Germ.coe_compTendsto, Germ.map_coe]
  rfl

theorem eval₂_germ (φ : O →+* Germ (𝓝 (0 : ℂ)) ℂ[X]) (g : O → ℂ → ℂ)
    (hφ : ∀ b, φ b = ((fun s => C (g b s) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])) (F : O[X]) :
    F.eval₂ φ ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) =
      ((fun s => ∑ j ∈ Finset.range (F.natDegree + 1), C (g (F.coeff j) s) * X ^ j :
        ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  rw [eval₂_eq_sum_range]
  calc ∑ j ∈ Finset.range (F.natDegree + 1), φ (F.coeff j) * ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) ^ j
      = ∑ j ∈ Finset.range (F.natDegree + 1),
          Germ.coeRingHom (𝓝 (0 : ℂ)) (fun s => C (g (F.coeff j) s) * X ^ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hφ]
        rfl
    _ = Germ.coeRingHom (𝓝 (0 : ℂ))
          (∑ j ∈ Finset.range (F.natDegree + 1), fun s => C (g (F.coeff j) s) * X ^ j) :=
        (map_sum _ _ _).symm
    _ = _ := by
        rw [Finset.sum_fn]
        rfl

theorem prod_germ (m : Multiset O) (h : O → ℂ → ℂ[X]) :
    (m.map fun y => ((h y : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])).prod =
      ((fun s => (m.map fun y => h y s).prod : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  induction m using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rfl
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rfl

theorem fn_pow_ne (a : O) (ha : a ≠ 0) (e : ℕ+) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), fn a (s ^ (e : ℕ)) ≠ 0 := by
  obtain ⟨g, hg, hfg⟩ := fn_spec a
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), fn a z ≠ 0 := by
    rcases hg.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      apply ha
      apply Subtype.ext
      rw [← fn_germ a]
      show ((fn a : ℂ → ℂ) : G0) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : G0)
      exact Germ.coe_eq.mpr (hfg.trans (h.mono fun z hz => hz))
    · filter_upwards [h, hfg.filter_mono nhdsWithin_le_nhds] with z hz hz'
      rw [hz']
      exact hz
  have ht : Tendsto (fun s : ℂ => s ^ (e : ℕ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(tendsto_pow_zero e).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_ne_zero _ hs
  exact ht.eventually h1


theorem roots_after_ramification_finite_aux : P2c := by
  classical
  intro F hF
  have hA := fn_pow_ne F.leadingCoeff (leadingCoeff_ne_zero.mpr hF)
  by_cases hd : F.natDegree = 0
  · refine ⟨1, 0, ?_⟩
    filter_upwards [hA 1] with s hs w hw
    exfalso
    have h2 : (evaluationAux F (s ^ ((1 : ℕ+) : ℕ))).eval w = fn F.leadingCoeff (s ^ ((1 : ℕ+) : ℕ)) := by
      simp [evaluationAux, hd, leadingCoeff]
    exact hs (h2.symm.trans hw.eq_zero)
  have hd1 : 1 ≤ F.natDegree := Nat.one_le_iff_ne_zero.mpr hd
  obtain ⟨e, m, hm⟩ := exists_ram_map_eq_prod_of_natDegree _ _ (monic_integralNormalization hF) rfl
  refine ⟨e, m, ?_⟩
  have key := integralNormalization_eval₂_leadingCoeff_mul hd1 (analyticGermConstPolyHom.comp (ram e))
    ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
  rw [← eval₂_map, hm, eval₂_multiset_prod, Multiset.map_map,
    eval₂_germ (analyticGermConstPolyHom.comp (ram e)) (fun b s => fn b (s ^ (e : ℕ)))
      (fun b => analyticGermConstPolyHom_ram_apply e b)] at key
  have hprod : (m.map ((eval₂ analyticGermConstPolyHom ((analyticGermConstPolyHom.comp (ram e)) F.leadingCoeff *
        ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]))) ∘ fun a => X - C a)) =
      m.map fun y => ((fun s => C (fn F.leadingCoeff (s ^ (e : ℕ))) * X - C (fn y s) :
        ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
    refine Multiset.map_congr rfl fun y _ => ?_
    simp only [Function.comp_apply, eval₂_sub, eval₂_X, eval₂_C, RingHom.comp_apply]
    rw [analyticGermConstPolyHom_ram_apply, analyticGermConstPolyHom_apply]
    rfl
  rw [hprod, prod_germ, RingHom.comp_apply, analyticGermConstPolyHom_ram_apply] at key
  have hev := Germ.coe_eq.mp key
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, hA e] with s hs hAs w hw
  have h2 := congrArg (eval w) hs
  simp only [eval_multiset_prod, Multiset.map_map] at h2
  have h3 : eval w ((C (fn F.leadingCoeff (s ^ (e : ℕ))) ^ (F.natDegree - 1) *
      ∑ j ∈ Finset.range (F.natDegree + 1), C (fn (F.coeff j) (s ^ (e : ℕ))) * X ^ j)) = 0 := by
    rw [eval_mul]
    have h4 : eval w (∑ j ∈ Finset.range (F.natDegree + 1),
        C (fn (F.coeff j) (s ^ (e : ℕ))) * X ^ j) = 0 := hw.eq_zero
    rw [h4, mul_zero]
  have h5 := h2.trans h3
  obtain ⟨v, hv, hv0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h5)
  refine ⟨v, hv, ?_⟩
  simp only [Function.comp_apply, eval_sub, eval_mul, eval_C, eval_X] at hv0
  rw [eq_div_iff hAs]
  linear_combination hv0

end

end SplitRootGerms

theorem monic_splits_after_ramification : P2b := fun F hF => SplitRootGerms.exists_ram_map_eq_prod_of_natDegree _ F hF rfl

theorem roots_after_ramification_finite : P2c := SplitRootGerms.roots_after_ramification_finite_aux

theorem P2_holds : P2 := ⟨root_lifts_after_ramification, monic_splits_after_ramification, roots_after_ramification_finite⟩

end ZilberPinkModularCurves.P
