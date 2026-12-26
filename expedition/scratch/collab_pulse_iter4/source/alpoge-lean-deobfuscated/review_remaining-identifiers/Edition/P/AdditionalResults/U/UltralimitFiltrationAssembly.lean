/- Reading edition
Combines frame coordinates, a valuation dichotomy and a derivation valuation bound to
produce an ultralimit filtration statement, whose meaning depends on propositions defined
elsewhere.
-/

import P.AdditionalResults.M.ModPSpanWitnessesAndAnalyticLifts
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.AdditionalResults.M.MinimalDenominatorValuationInequalities
import P.AdditionalResults.F.FrameMatrixMainAssembly

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.UltralimitArgument
open DerivationHeights.Frame2.J
open DerivationHeights.Frame2 (Frame2 base_scale_input)
open Coordinates4 (Qbar)

theorem ultralimitFiltration (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hJacobianOrBasis : UniformBounds2.jacobianBoundOrAdaptedBasis) (hLocalJacobian : UniformBounds2.localJacobianBoundProperties) : UniformBounds2.ExistsGrowthSubmodule := by
  intro W R L σ _ _ _ _ _ z s r G H s0 hsNe hrMem D hD
  have fr : ∀ {z : σ → L} {D}, TranscendenceBasisWithDualDerivations (k := Qbar) z D → Frame2 (k := Qbar) z D := fun h => ⟨h.dual, h.tb.1, h.fin, h.sector_and_auxiliary_inputs⟩
  obtain ⟨M, hSmulFixed, hDepthCeil, hMinimal⟩ := exists_minimal_fg_submodule (fun M : Submodule Qbar L => DerivationHeights.ModPReduction.Good W z s G {r} (fun _ => H) M)
    (DerivationHeights.ModPReduction.localPairing DerivationHeights.ModPReduction.reductionAxioms_holds DerivationHeights.ModPReduction.residue_degree_trace_compat W R L σ z D s G {r} (fun _ => H) (fr hD) s0 hsNe fun _ => hrMem)
  refine ⟨M, hSmulFixed, hDepthCeil, fun Ω _ _ _ _ _ U fU hfU => ?_, fun O hRelDim a β hβ hy g hg => ?_⟩
  · have h := DerivationHeights.ModPReduction.cut2 W R L σ z D s G {r} (fun _ => H) (fr hD) s0 hsNe (fun _ => hrMem) M Ω U hSmulFixed fU hDepthCeil hfU
    by_contra hc
    refine hMinimal (M ⊓ U.restrictScalars Qbar) (lt_of_le_of_ne inf_le_left fun e => hc fun x hx => ?_) h
    have : x ∈ M ⊓ U.restrictScalars Qbar := by rw [e]; exact hx
    exact this.2
  rcases hJacobianOrBasis Qbar L hD.fg σ z D hD O hRelDim with h | ⟨u, i, coordWeight, un⟩
  · have := (((h 1).pow a).mul (h (g / β))).smul (g' := β) (γ' := O.valuation β) (by simp)
    rwa [mul_one, one_pow, one_mul, mul_div_cancel₀ _ hβ] at this
  obtain ⟨⟨D', hDSpec, -⟩, ch⟩ := hDualDerivations Qbar L hD.fg σ u coordWeight.1
  obtain ⟨hDz, ch⟩ := ch z D hD
  have e1 : map_log_jacobian_det D z = 1 := by
    rw [map_log_jacobian_det, ← Matrix.det_one (n := σ) (R := L)]
    exact congrArg _ (Matrix.ext fun a b => (hD.dual a b).trans Matrix.one_apply.symm)
  have e2 : base_scale_input D' z = (map_log_jacobian_det D u)⁻¹ := eq_inv_of_mul_eq_one_right ((ch D' hDSpec z).symm.trans e1)
  have hBoundFam := fun m g γ => (hLocalJacobian Qbar L hD.fg σ z D hD O hRelDim).2.1 u i m g γ coordWeight un
  have hValNe := (map_ne_zero O.valuation).2 hDz
  have hBetaValNe := (map_ne_zero O.valuation).2 hβ
  have hReduction : DerivationHeights.ModPReduction.IsUniformizingCoord Qbar O u i := ⟨hRelDim.2, coordWeight.2.1, fun P hP => by
    have := coordWeight.2.2 (MvPolynomial.rename Subtype.val P) (fun e => hP (MvPolynomial.rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))) fun m => by
      obtain ⟨j, -, hj⟩ := MvPolynomial.mem_vars_rename _ _ m
      exact j.2 hj
    rwa [MvPolynomial.aeval_rename] at this⟩
  have := DerivationHeights.ModPReduction.val Qbar DerivationHeights.ModPReduction.reductionAxioms_holds DerivationHeights.ModPReduction.residue_degree_trace_compat DerivationHeights.Frame2.exists_cartier_operator DerivationHeights.Frame2.segre_closed_of_polynomial_maps DerivationHeights.Frame2.center2 W R L σ z D s G {r} (fun _ => H) (fr hD) s0 hsNe (fun _ => hrMem)
    M O u i D' (map_log_jacobian_det D u ^ (s * a) * β ^ s) hSmulFixed hDepthCeil (fr hDSpec) hReduction (mul_ne_zero (pow_ne_zero _ hDz) (pow_ne_zero _ hβ)) ?_ g hg
  · rcases this with h | ⟨M', l, p⟩
    · rw [e2] at h
      simp only [map_mul, map_pow, map_inv₀] at h
      have h2 := un.2.2 (g * (map_log_jacobian_det D u)⁻¹ * u i / (map_log_jacobian_det D u ^ a * β)) (by
        simp only [map_mul, map_pow, map_inv₀, map_div₀]
        exact div_lt_one_of_pow_lt hValNe hBetaValNe h)
      simp only [map_mul, map_pow, map_inv₀, map_div₀] at h2
      exact (hBoundFam _ _ _).2 (hInitialBound4 hValNe hBetaValNe ((map_ne_zero O.valuation).2 un.1) h2)
    · exact (hMinimal M' l p).elim
  · rw [e2]
    simp only [map_mul, map_pow, map_inv₀]
    rcases hy with ⟨γ, l, h⟩ | ⟨h, h'⟩
    · exact .inl fun g hg => lt_pow_mul_pow_of_le hValNe l ((hBoundFam _ _ _).1 (h g hg))
    · refine .inr ⟨fun g hg => ((hBoundFam _ _ _).1 (h g hg)).trans_eq (mul_comm _ _), fun r' hr η hη => ?_⟩
      rw [Finset.mem_singleton.1 hr]
      exact pow_lt_pow_of_le hValNe hBetaValNe un.2.1 s0 ((hBoundFam _ _ _).1 (h' η hη))
end UniformBounds2.UltralimitArgument
