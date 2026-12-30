import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part01

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.UniformisationDescent

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U IsogenyEstimate.V.VeluTranslates

noncomputable section

section Scale

variable (L : PeriodPair) (β : ℂ) (hβ : β ≠ 0)

def scaleP : PeriodPair where
  ω₁ := β⁻¹ * L.ω₁
  ω₂ := β⁻¹ * L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h' : s • L.ω₁ + t • L.ω₂ = 0 := by
      have := congrArg (fun x => β * x) h
      simp only [Complex.real_smul, mul_zero] at this ⊢
      rw [← this]; field_simp
    exact LinearIndependent.pair_iff.mp L.indep s t h'

theorem mem_scaleP (z : ℂ) : z ∈ (scaleP L β hβ).lattice ↔ β * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, scaleP]
  constructor
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by rw [← h]; field_simp⟩
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by
      have : z = β⁻¹ * (β * z) := by field_simp
      rw [this, ← h]; ring⟩

def scaleEquiv : L.lattice ≃ (scaleP L β hβ).lattice where
  toFun u := ⟨β⁻¹ * u, (mem_scaleP L β hβ _).mpr (by rw [← mul_assoc, mul_inv_cancel₀ hβ, one_mul]; exact u.2)⟩
  invFun w := ⟨β * w, (mem_scaleP L β hβ _).mp w.2⟩
  left_inv u := by ext; simp only; field_simp
  right_inv w := by ext; simp only; field_simp

theorem wp_scale (z : ℂ) :
    PeriodPair.weierstrassP L (β * z) = β⁻¹ ^ 2 * PeriodPair.weierstrassP (scaleP L β hβ) z := by
  unfold PeriodPair.weierstrassP
  rw [← tsum_mul_left, ← (scaleEquiv L β hβ).tsum_eq]
  congr 1
  funext u
  simp only [scaleEquiv, Equiv.coe_fn_mk]
  have e : β * z - u = β * (z - β⁻¹ * u) := by field_simp
  rw [e]
  generalize z - β⁻¹ * ↑u = w
  simp only [one_div, mul_pow, mul_inv, inv_pow, inv_inv]
  have hb : β ^ 2 * (β ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hβ)
  linear_combination ((↑u : ℂ) ^ 2)⁻¹ * hb

theorem derivWeierstrassP_scale (z : ℂ) :
    PeriodPair.derivWeierstrassP L (β * z) =
      β⁻¹ ^ 3 * PeriodPair.derivWeierstrassP (scaleP L β hβ) z := by
  unfold PeriodPair.derivWeierstrassP
  rw [mul_neg, ← tsum_mul_left, ← (scaleEquiv L β hβ).tsum_eq]
  congr 2
  funext u
  simp only [scaleEquiv, Equiv.coe_fn_mk]
  have e : β * z - u = β * (z - β⁻¹ * u) := by field_simp
  rw [e]
  generalize z - β⁻¹ * ↑u = w
  ring

theorem le_scaleP (h : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : L.lattice ≤ (scaleP L β hβ).lattice :=
  fun z hz => (mem_scaleP L β hβ z).mpr (h z hz)

end Scale

end

end IsogenyEstimate.TranscendenceArgument.UniformisationDescent

namespace IsogenyEstimate.TranscendenceArgument.UniformisationDescent

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U IsogenyEstimate.V.VeluTranslates

noncomputable section

section CM

variable (l : ℂ) (L : PeriodPair) (hf : shiftedWeierstrassCubic L (a2 l) = f l) (β : ℂ)

def phiFun (P : (Leg l).toAffine.Point) : (Leg l).toAffine.Point :=
  weierstrassParametrisation L (a2 l) (Leg l) (β * ((u2_leg l L hf).2.2 P).choose)

theorem phiFun_psi (hβL : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (z : ℂ) :
    phiFun l L hf β (weierstrassParametrisation L (a2 l) (Leg l) z) = weierstrassParametrisation L (a2 l) (Leg l) (β * z) := by
  obtain ⟨hadd, hker, hsurj⟩ := u2_leg l L hf
  have hc := (hsurj (weierstrassParametrisation L (a2 l) (Leg l) z)).choose_spec
  unfold phiFun
  rw [psi_eq_of_sub_mem l L hadd hker] at hc ⊢
  rw [← mul_sub]
  exact hβL _ hc

def phi (hβL : ∀ z ∈ L.lattice, β * z ∈ L.lattice) :
    (Leg l).toAffine.Point →+ (Leg l).toAffine.Point :=
  AddMonoidHom.mk' (phiFun l L hf β) (by
    intro P Q
    obtain ⟨hadd, hker, hsurj⟩ := u2_leg l L hf
    obtain ⟨p, rfl⟩ := hsurj P
    obtain ⟨q, rfl⟩ := hsurj Q
    rw [← hadd, phiFun_psi l L hf β hβL, phiFun_psi l L hf β hβL, phiFun_psi l L hf β hβL, mul_add,
      hadd])

theorem phi_psi (hβL : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (z : ℂ) :
    phi l L hf β hβL (weierstrassParametrisation L (a2 l) (Leg l) z) = weierstrassParametrisation L (a2 l) (Leg l) (β * z) :=
  phiFun_psi l L hf β hβL z

end CM

end

end IsogenyEstimate.TranscendenceArgument.UniformisationDescent

namespace IsogenyEstimate.TranscendenceArgument

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U IsogenyEstimate.TranscendenceArgument.UniformisationDescent IsogenyEstimate.V.VeluTranslates

theorem U4b_holds : IsogenyEstimate.TranscendenceArgument.U.EndomorphismOfLatticeMultiplier := by
  intro l L hf β hβ hβL
  obtain ⟨hadd, hker, hsurj⟩ := u2_leg l L hf
  obtain ⟨hl0, hl1⟩ := l_ne l L hadd hker
  set L' := scaleP L β hβ with hL'
  have hLL := le_scaleP L β hβ hβL
  have hfin := finite_latticeImage l L L' hadd hker hLL
  set Cg := latticeImageSubgroup L L' (a2 l) (Leg l) with hCg
  refine ⟨phi l L hf β hβL, phi_psi l L hf β hβL, ?_⟩
  set R : RatFunc ℂ := algebraMap ℂ (RatFunc ℂ) (β⁻¹ ^ 2) *
      (IsogenyEstimate.V.VeluX₂ l Cg + algebraMap ℂ (RatFunc ℂ) (a2 l / 3)) - algebraMap ℂ (RatFunc ℂ) (a2 l / 3) with hR
  set D : ℂ[X] := ∏ T ∈ (cstar_finite l Cg).toFinset, (X - C (xc T)) with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun T _ => X_sub_C_ne_zero _)
  refine ⟨R.num * D, R.denom * D, mul_ne_zero (RatFunc.denom_ne_zero R) hD0, ?_⟩
  intro x y h hb
  rw [eval_mul] at hb
  obtain ⟨hdx, hDx⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨z, hz⟩ := hsurj (.some x y h)
  have hzL : z ∉ L.lattice := by
    intro hm
    rw [(hker z).mpr hm] at hz
    cases hz
  obtain ⟨h1, e1⟩ := psi_some l L hker z hzL
  rw [e1] at hz
  simp only [Point.some.injEq] at hz
  obtain ⟨rfl, rfl⟩ := hz
  have hzL' : z ∉ L'.lattice := by
    intro hm
    apply hDx
    rw [hD, eval_prod]
    apply Finset.prod_eq_zero (i := weierstrassParametrisation L (a2 l) (Leg l) z)
    · rw [mem_cstar_fin]
      refine ⟨(mem_latticeImage_iff l L L' hadd _).mpr ⟨z, hm, rfl⟩, ?_⟩
      intro h0; exact hzL ((hker z).mp h0)
    · rw [e1]; simp only [eval_sub, eval_X, eval_C]; exact sub_self _
  have hβz : β * z ∉ L.lattice := fun hm => hzL' ((mem_scaleP L β hβ z).mpr hm)
  obtain ⟨h2, e2⟩ := psi_some l L hker (β * z) hβz
  have hSC : ∀ T ∈ Cg, weierstrassParametrisation L (a2 l) (Leg l) z ≠ IsogenyEstimate.V.bc l ℂ T := by
    intro T hT he
    rw [pointBaseChange_self] at he
    obtain ⟨w, hw, rfl⟩ := (mem_latticeImage_iff l L L' hadd T).mp hT
    have := (psi_eq_of_sub_mem l L hadd hker z w).mp he
    exact hzL' (by have h3 := L'.lattice.add_mem (hLL this) hw; rwa [sub_add_cancel] at h3)
  obtain ⟨-, hkey⟩ := setting l Cg (weierstrassParametrisation L (a2 l) (Leg l) z) hSC
  have hrep := repAt_veluX l Cg (xc (weierstrassParametrisation L (a2 l) (Leg l) z)) (fun T hT => (hkey T hT).1)
  simp only [Algebra.algebraMap_self] at hrep
  have hev := hrep.eval_eq.1
  obtain ⟨p, q, hq, hXv, hv, -⟩ := hrep
  rw [e1] at hq hv hev
  simp only [xc] at hq hv hev
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hRq : R = algebraMap ℂ[X] (RatFunc ℂ)
      (C (β⁻¹ ^ 2) * (p + C (a2 l / 3) * q) - C (a2 l / 3) * q) / algebraMap ℂ[X] (RatFunc ℂ) q := by
    rw [hR, hXv]
    have := am_ne hq0
    simp only [map_sub, map_mul, map_add, RatFunc.algebraMap_C]
    field_simp
    simp only [RatFunc.algebraMap_eq_C]
    try ring
  have hevR := eval_div_of_ne (RingHom.id ℂ) (xL L (a2 l) z)
    (C (β⁻¹ ^ 2) * (p + C (a2 l / 3) * q) - C (a2 l / 3) * q) q hq
  rw [← hRq] at hevR
  have ha := (U3a_holds l L L' hf hLL).2 z hzL'
  have exl : xL L (a2 l) (β * z) =
      (R.num * D).eval (xL L (a2 l) z) / (R.denom * D).eval (xL L (a2 l) z) := by
    rw [eval_mul, eval_mul, mul_div_mul_right _ _ hDx]
    have e3 : RatFunc.eval (RingHom.id ℂ) (xL L (a2 l) z) R =
        R.num.eval (xL L (a2 l) z) / R.denom.eval (xL L (a2 l) z) := rfl
    rw [← e3, hevR]
    rw [← hCg, hev, hv] at ha
    simp only [Polynomial.eval₂_id, eval_sub, eval_mul, eval_add, eval_C] at ha hq ⊢
    rw [show xL L (a2 l) (β * z) = PeriodPair.weierstrassP L (β * z) - a2 l / 3 from rfl,
      wp_scale L β hβ z, ← hL']
    generalize eval (xL L (a2 l) z) p = P0 at *
    generalize eval (xL L (a2 l) z) q = Q0 at *
    generalize PeriodPair.weierstrassP L' z = W at *
    have hW : W = P0 / Q0 + a2 l / 3 := by rw [← ha]; ring
    rw [hW]
    field_simp
  refine ⟨yL L (β * z), exl ▸ h2, ?_⟩
  have e1' : weierstrassParametrisation L (a2 l) (Leg l) z = Point.some _ _ h := e1
  rw [← e1', phi_psi l L hf β hβL, e2]
  simp only [Point.some.injEq, and_true]
  exact exl

end IsogenyEstimate.TranscendenceArgument
