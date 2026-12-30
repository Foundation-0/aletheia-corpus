import Mathlib
import ZilberPink.ModularCurves.JInvariant.InvariantsDetermineLattice
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Existence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.J.InvariantsDetermineLattice

open UpperHalfPlane ModularForm
open scoped MatrixGroups

noncomputable section

theorem alpha_beta : (60 * (2 * riemannZeta 4)) ^ 3 = 27 * (140 * (2 * riemannZeta 6)) ^ 2 ∧
    140 * (2 * riemannZeta 6) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [riemannZeta_four, IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.riemannZeta_six_eq]
    ring
  · rw [IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.riemannZeta_six_eq]
    have hπ : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (div_ne_zero (pow_ne_zero 6 hπ) (by norm_num)))

theorem unit_facts (τ : ℍ) (h : 0 < ((τ : ℂ) / 1).im) :
    (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ h).g₂ ^ 3 - 27 * (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ h).g₃ ^ 2 ≠ 0 ∧
      ZilberPinkModularCurves.P.latticeJInvariant (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ h) = ZilberPinkModularCurves.modularJ τ := by
  obtain ⟨hα, hβ⟩ := alpha_beta
  set α : ℂ := 60 * (2 * riemannZeta 4) with hαdef
  set β : ℂ := 140 * (2 * riemannZeta 6) with hβdef
  have hG := IsogenyEstimate.TranscendenceArgument.U1G_holds (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ h) τ rfl rfl
  have hA : (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ h).g₂ = α * E₄ τ := by
    rw [PeriodPair.g₂, hG.1, hαdef]
    ring
  have hB : (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ h).g₃ = β * E₆ τ := by
    rw [PeriodPair.g₃, hG.2, hβdef]
    ring
  have h6 : E₆ τ ^ 2 = E₄ τ ^ 3 - 1728 * discriminant τ := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hΔ := discriminant_ne_zero τ
  have hd : (α * E₄ τ) ^ 3 - 27 * (β * E₆ τ) ^ 2 = 27 * 1728 * β ^ 2 * discriminant τ := by
    linear_combination E₄ τ ^ 3 * hα - 27 * β ^ 2 * h6
  have hd0 : 27 * 1728 * β ^ 2 * discriminant τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ)) hΔ
  refine ⟨by rw [hA, hB, hd]; exact hd0, ?_⟩
  rw [ZilberPinkModularCurves.P.latticeJInvariant, hA, hB, hd, ZilberPinkModularCurves.modularJ, div_eq_div_iff hd0 hΔ]
  linear_combination 1728 * E₄ τ ^ 3 * discriminant τ * hα

theorem scale_facts (L L' : PeriodPair) (s : ℂ) (hs : s ≠ 0) (h1 : L'.ω₁ = s * L.ω₁)
    (h2 : L'.ω₂ = s * L.ω₂) :
    L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2 = s⁻¹ ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ∧
      ZilberPinkModularCurves.P.latticeJInvariant L' = ZilberPinkModularCurves.P.latticeJInvariant L := by
  obtain ⟨e2, e3⟩ := IsogenyEstimate.TranscendenceArgument.U1scale_holds L L' s hs h1 h2
  have hu : s⁻¹ ^ 12 ≠ 0 := pow_ne_zero _ (inv_ne_zero hs)
  refine ⟨by rw [e2, e3]; ring, ?_⟩
  rw [ZilberPinkModularCurves.P.latticeJInvariant, ZilberPinkModularCurves.P.latticeJInvariant, e2, e3,
    show 1728 * (s⁻¹ ^ 4 * L.g₂) ^ 3 = s⁻¹ ^ 12 * (1728 * L.g₂ ^ 3) by ring,
    show (s⁻¹ ^ 4 * L.g₂) ^ 3 - 27 * (s⁻¹ ^ 6 * L.g₃) ^ 2 =
      s⁻¹ ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) by ring,
    mul_div_mul_left _ _ hu]

theorem pos_facts (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 ∧ ZilberPinkModularCurves.P.latticeJInvariant L = ZilberPinkModularCurves.modularJComplex₂ (L.ω₂ / L.ω₁) := by
  have h1 := IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.ω₁_ne_zero L
  let τ : ℍ := ⟨L.ω₂ / L.ω₁, h⟩
  have hτ : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  obtain ⟨hd, hj⟩ := unit_facts τ hτ
  obtain ⟨sd, sj⟩ := scale_facts (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ hτ) L L.ω₁ h1
    (show L.ω₁ = L.ω₁ * 1 by ring) (show L.ω₂ = L.ω₁ * (L.ω₂ / L.ω₁) by field_simp)
  refine ⟨by rw [sd]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h1)) hd, ?_⟩
  rw [sj, hj]
  exact (ZilberPinkModularCurves.jC_coe_eq_jF τ).symm

theorem g_congr (L L' : PeriodPair) (h : L.lattice = L'.lattice) : L.g₂ = L'.g₂ ∧ L.g₃ = L'.g₃ := by
  refine ⟨?_, ?_⟩
  · rw [PeriodPair.g₂, PeriodPair.g₂, IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.G_congr L L' h]
  · rw [PeriodPair.g₃, PeriodPair.g₃, IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.G_congr L L' h]

theorem disc_ne (L : PeriodPair) : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  obtain ⟨L', hL, hpos⟩ := IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.exists_pos L
  obtain ⟨e2, e3⟩ := g_congr L L' hL.symm
  rw [e2, e3]
  exact (pos_facts L' hpos).1

theorem leg_facts (L : PeriodPair) (l : ℂ) (h : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l) :
    ZilberPinkModularCurves.P.latticeJInvariant L = (IsogenyEstimate.Leg l).c₄ ^ 3 / (IsogenyEstimate.Leg l).Δ := by
  rw [← IsogenyEstimate.TranscendenceArgument.U.latticeCubicCurve_eq_leg L l h]
  have hc : (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L (IsogenyEstimate.a2 l)).c₄ = 12 * L.g₂ := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve]
    ring
  have hD : (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L (IsogenyEstimate.a2 l)).Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve]
    ring
  rw [hc, hD, ZilberPinkModularCurves.P.latticeJInvariant]
  ring

theorem homothety (L L' : PeriodPair) (hj : ZilberPinkModularCurves.P.latticeJInvariant L = ZilberPinkModularCurves.P.latticeJInvariant L') :
    ∃ s : ℂ, s ≠ 0 ∧ (L'.lattice : Set ℂ) = (fun z => s * z) '' (L.lattice : Set ℂ) := by
  obtain ⟨L1, hL1, hpos⟩ := IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.exists_pos L
  obtain ⟨e2, e3⟩ := g_congr L L1 hL1.symm
  have hA := disc_ne L1
  have ha := disc_ne L'
  have hr : L1.g₂ ^ 3 * L'.g₃ ^ 2 = L'.g₂ ^ 3 * L1.g₃ ^ 2 := by
    have h0 := hj
    rw [ZilberPinkModularCurves.P.latticeJInvariant, ZilberPinkModularCurves.P.latticeJInvariant, e2, e3, div_eq_div_iff hA ha] at h0
    linear_combination (-1 / 46656 : ℂ) * h0
  obtain ⟨s, hs, hs2, hs3⟩ := IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.scale_exists _ _ _ _
    (fun h => hA (sub_eq_zero.mpr h)) (fun h => ha (sub_eq_zero.mpr h)) hr
  have hp : 0 < ((s * L1.ω₂) / (s * L1.ω₁)).im := by
    rw [mul_div_mul_left _ _ hs]
    exact hpos
  obtain ⟨f2, f3⟩ := IsogenyEstimate.TranscendenceArgument.U1scale_holds L1 (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair _ _ hp) s hs rfl rfl
  have hlat : (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair _ _ hp).lattice = L'.lattice :=
    ZilberPinkModularCurves.J.invariantsDetermineLattice_holds _ L' (by rw [f2, hs2]) (by rw [f3, hs3])
  refine ⟨s, hs, ?_⟩
  rw [← hlat, ← hL1]
  have hmap : (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair _ _ hp).lattice =
      L1.lattice.map (LinearMap.mulLeft ℤ s) := by
    rw [PeriodPair.lattice, PeriodPair.lattice, Submodule.map_span, Set.image_pair]
    rfl
  rw [hmap, Submodule.map_coe]
  rfl

theorem int_indep (τ : ℍ) {a b : ℤ} (h : (a : ℂ) * (τ : ℂ) + b = 0) : a = 0 ∧ b = 0 := by
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at him
  have ha : a = 0 := by
    rcases mul_eq_zero.mp him with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 (ne_of_gt τ.im_pos)
  refine ⟨ha, ?_⟩
  rw [ha] at h
  simpa using h

theorem J3c_main : ZilberPinkModularCurves.P.J3c := by
  intro τ τ' hj
  have hτ : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  have hτ' : 0 < ((τ' : ℂ) / 1).im := by
    rw [div_one]
    exact τ'.im_pos
  obtain ⟨s, hs, hL⟩ := homothety (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ hτ)
    (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ' hτ') (by rw [(unit_facts τ hτ).2, (unit_facts τ' hτ').2, hj])
  have m1 : (1 : ℂ) ∈ (fun z => s * z) '' ((IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ hτ).lattice : Set ℂ) := by
    rw [← hL]
    exact PeriodPair.ω₁_mem_lattice _
  have m2 : (τ' : ℂ) ∈ (fun z => s * z) '' ((IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ hτ).lattice : Set ℂ) := by
    rw [← hL]
    exact PeriodPair.ω₂_mem_lattice _
  have m3 : s ∈ ((IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ' hτ').lattice : Set ℂ) := by
    rw [hL]
    exact ⟨1, PeriodPair.ω₁_mem_lattice _, mul_one s⟩
  have m4 : s * (τ : ℂ) ∈ ((IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ' hτ').lattice : Set ℂ) := by
    rw [hL]
    exact ⟨τ, PeriodPair.ω₂_mem_lattice _, rfl⟩
  obtain ⟨x1, hx1, e1⟩ := m1
  obtain ⟨x2, hx2, e2⟩ := m2
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp hx1
  obtain ⟨r, t, hrt⟩ := PeriodPair.mem_lattice.mp hx2
  obtain ⟨m1', n1, h3⟩ := PeriodPair.mem_lattice.mp m3
  obtain ⟨m2', n2, h4⟩ := PeriodPair.mem_lattice.mp m4
  change (p : ℂ) * 1 + q * τ = x1 at hpq
  change (r : ℂ) * 1 + t * τ = x2 at hrt
  change (m1' : ℂ) * 1 + n1 * τ' = s at h3
  change (m2' : ℂ) * 1 + n2 * τ' = s * τ at h4
  have E1 : s * ((p : ℂ) + q * τ) = 1 := by rw [← e1, ← hpq, mul_one]
  have E2 : s * ((r : ℂ) + t * τ) = τ' := by rw [← e2, ← hrt, mul_one]
  have i1 := int_indep τ' (a := r * n1 + t * n2 - 1) (b := r * m1' + t * m2') (by
    push_cast
    linear_combination (r : ℂ) * h3 + (t : ℂ) * h4 + E2)
  have i2 := int_indep τ' (a := p * n1 + q * n2) (b := p * m1' + q * m2' - 1) (by
    push_cast
    linear_combination (p : ℂ) * h3 + (q : ℂ) * h4 + E1)
  have hdet : (t * p - r * q) * (n2 * m1' - m2' * n1) = 1 := by
    have ha : r * n1 + t * n2 = 1 := by linarith [i1.1]
    have hb : r * m1' + t * m2' = 0 := i1.2
    have hc : p * n1 + q * n2 = 0 := i2.1
    have hd : p * m1' + q * m2' = 1 := by linarith [i2.2]
    linear_combination (p * m1' + q * m2') * ha + hd - (r * m1' + t * m2') * hc
  have hpm : t * p - r * q = 1 ∨ t * p - r * q = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one hdet
  have key : (τ' : ℂ) * ((p : ℂ) + q * τ) = r + t * τ := by
    linear_combination ((r : ℂ) + t * τ) * E1 - ((p : ℂ) + q * τ) * E2
  have kre := congrArg Complex.re key
  have kim := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im] at kre kim
  have hsq : τ'.im * (((p : ℝ) + q * τ.re) ^ 2 + (q * τ.im) ^ 2) = ((t : ℝ) * p - r * q) * τ.im := by
    linear_combination ((p : ℝ) + q * τ.re) * kim - (q : ℝ) * τ.im * kre
  have hdet1 : t * p - r * q = 1 := by
    rcases hpm with h | h
    · exact h
    · exfalso
      have hr : ((t : ℝ) * p - r * q) = -1 := by exact_mod_cast h
      rw [hr] at hsq
      have := τ.im_pos
      have := τ'.im_pos
      nlinarith [sq_nonneg ((p : ℝ) + q * τ.re), sq_nonneg ((q : ℝ) * τ.im)]
  have hw : (p : ℂ) + q * τ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at E1
    exact zero_ne_one E1
  let γ : SL(2, ℤ) := ⟨!![t, r; q, p], by rw [Matrix.det_fin_two_of]; exact hdet1⟩
  refine ⟨γ, UpperHalfPlane.ext ?_⟩
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [γ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast,
    Complex.ofReal_intCast]
  rw [eq_div_iff (by rw [add_comm]; exact hw)]
  linear_combination key

theorem latticeJInvariant_aux : ZilberPinkModularCurves.P.J3b :=
  ⟨fun L h => (pos_facts L h).2, leg_facts, homothety⟩

end

end ZilberPinkModularCurves.J.InvariantsDetermineLattice

namespace ZilberPinkModularCurves.J

theorem latticeJInvariant_holds : ZilberPinkModularCurves.P.J3b := InvariantsDetermineLattice.latticeJInvariant_aux

theorem J3c_holds : ZilberPinkModularCurves.P.J3c := InvariantsDetermineLattice.J3c_main

theorem J3_holds : ZilberPinkModularCurves.P.J3 := ⟨invariantsDetermineLattice_holds, latticeJInvariant_holds, J3c_holds⟩

end ZilberPinkModularCurves.J
