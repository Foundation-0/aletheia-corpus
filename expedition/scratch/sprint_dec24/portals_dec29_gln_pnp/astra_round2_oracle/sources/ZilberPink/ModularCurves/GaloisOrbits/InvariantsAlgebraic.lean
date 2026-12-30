import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.InvariantsTransport
import ZilberPink.ModularCurves.GaloisOrbits.ModularRelationTransport
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part02
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part01
import AbelianVarieties.IsogenyEstimate.Assembly.VeluMap
import AbelianVarieties.IsogenyEstimate.LegendreCurve.FieldMapOnPoints

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem leg_map (l0 : algebraicClosure ℚ ℂ) :
    (IsogenyEstimate.Leg l0).map (algebraMap (algebraicClosure ℚ ℂ) ℂ) =
      IsogenyEstimate.Leg (algebraMap (algebraicClosure ℚ ℂ) ℂ l0) := by
  ext <;> simp [IsogenyEstimate.Leg, IsogenyEstimate.a2]

theorem invariantsAlgebraic_aux : ZilberPinkModularCurves.G.G1c := by
  intro l L hl hc w N hN hw L' hL'
  obtain ⟨l0, rfl⟩ : ∃ l0 : algebraicClosure ℚ ℂ, algebraMap (algebraicClosure ℚ ℂ) ℂ l0 = l :=
    ⟨⟨l, mem_algebraicClosure_iff.2 hl⟩, rfl⟩
  set ι := algebraMap (algebraicClosure ℚ ℂ) ℂ with hιdef
  obtain ⟨m, hminj, hmsome⟩ := IsogenyEstimate.C.legendre_fieldMap_injective_addHom (algebraicClosure ℚ ℂ) ℂ ι l0
  have hfin := fin_psi (ι l0) L hc w N hN hw
  have hT0 : ∃ T0 : (IsogenyEstimate.Leg l0).toAffine.Point, m T0 = psiL L (ι l0) w := by
    cases hT : psiL L (ι l0) w with
    | zero => exact ⟨0, map_zero m⟩
    | some x y h =>
      have hord : addOrderOf (Point.some x y h : (IsogenyEstimate.Leg (ι l0)).toAffine.Point) ≠ 0 := by
        rw [← hT]
        exact (addOrderOf_pos_iff.2 hfin).ne'
      obtain ⟨hx, hy⟩ := IsogenyEstimate.TranscendenceArgument.U4c_holds (ι l0) hl x y h hord
      obtain ⟨x0, rfl⟩ : ∃ x0 : algebraicClosure ℚ ℂ, ι x0 = x :=
        ⟨⟨x, mem_algebraicClosure_iff.2 hx⟩, rfl⟩
      obtain ⟨y0, rfl⟩ : ∃ y0 : algebraicClosure ℚ ℂ, ι y0 = y :=
        ⟨⟨y, mem_algebraicClosure_iff.2 hy⟩, rfl⟩
      have h0 : (IsogenyEstimate.Leg l0).toAffine.Nonsingular x0 y0 := by
        refine (WeierstrassCurve.Affine.map_nonsingular (IsogenyEstimate.Leg l0).toAffine ι.injective x0 y0).1 ?_
        convert h using 2
        exact leg_map l0
      obtain ⟨h', e⟩ := hmsome x0 y0 h0
      exact ⟨_, e⟩
  obtain ⟨T0, hT0⟩ := hT0
  have hfin0 : IsOfFinAddOrder T0 := by
    rw [← addOrderOf_pos_iff, ← addOrderOf_injective m hminj, hT0, addOrderOf_pos_iff]
    exact hfin
  have : Finite (AddSubgroup.zmultiples T0) := hfin0.finite_zmultiples
  have hv := (IsogenyEstimate.F.veluDataCommutesFieldMap_holds (algebraicClosure ℚ ℂ) ℂ ι l0 m hmsome
    (AddSubgroup.zmultiples T0)).2.2.2.2
  rw [AddMonoidHom.map_zmultiples, hT0] at hv
  have hLL' : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h1 := IsogenyEstimate.TranscendenceArgument.U3c_holds (ι l0) L L' hc hLL'
  rw [image_adjoin_eq_zmultiples (ι l0) L L' hc w hL'] at h1
  have hcub : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L' (IsogenyEstimate.a2 (ι l0)) = (IsogenyEstimate.g l0 (AddSubgroup.zmultiples T0)).map ι := by
    rw [h1]
    convert hv using 2
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) hcub
  have c0 := congrArg (fun p : ℂ[X] => p.coeff 0) hcub
  simp only [coeff_map, (cub_coeff_one_and_coeff_zero L' _).1, (cub_coeff_one_and_coeff_zero L' _).2] at c1 c0
  have ha : IsogenyEstimate.a2 (ι l0) = ι (IsogenyEstimate.a2 l0) := by simp [IsogenyEstimate.a2]
  rw [ha] at c1 c0
  set q1 := (IsogenyEstimate.g l0 (AddSubgroup.zmultiples T0)).coeff 1
  set q0 := (IsogenyEstimate.g l0 (AddSubgroup.zmultiples T0)).coeff 0
  have hg2 : L'.g₂ = ι (4 * (IsogenyEstimate.a2 l0 ^ 2 / 3 - q1)) := by
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c1
  have hg3 : L'.g₃ = ι (4 * (IsogenyEstimate.a2 l0 ^ 3 / 27 - 4 * (IsogenyEstimate.a2 l0 ^ 2 / 3 - q1) * IsogenyEstimate.a2 l0 / 12 - q0)) := by
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c0 + (4 * ι (IsogenyEstimate.a2 l0) / 3) * c1
  have hK : ∀ q : algebraicClosure ℚ ℂ, IsAlgebraic ℚ (ι q) := fun q =>
    mem_algebraicClosure_iff.1 (by rw [hιdef, IntermediateField.algebraMap_apply]; exact q.2)
  rw [hg2, hg3]
  exact ⟨hK _, hK _⟩

end

end ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation

namespace ZilberPinkModularCurves.G

theorem invariantsAlgebraic_holds : G1c := EtaleDerivationAndModularRelation.invariantsAlgebraic_aux

theorem galoisTransport_holds : G1 := ⟨invariantsTransport_holds, modularRelTransport_holds, invariantsAlgebraic_holds⟩

end ZilberPinkModularCurves.G
