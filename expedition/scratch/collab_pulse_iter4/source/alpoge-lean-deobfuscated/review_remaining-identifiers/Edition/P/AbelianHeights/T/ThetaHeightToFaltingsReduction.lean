/- Reading edition
Proves an elementary real inequality for height ratios and monotonicity of theta height
bounds, then combines prior statements into the reduction from theta bounds to height
bounds.
-/

import P.AbelianHeights.T.ThetaHeightReductionStatements
import P.Periods.T.ThetaDiscriminantImpliesHeightBound
import P.AdditionalResults.U.UniformResidueFieldBounds
import P.AdditionalResults.A.AbelianPresentationExistence
import P.AdditionalResults.C.CompatibleThetaModelsForLinearFamilies
import P.AdditionalResults.E.ExplicitRootDiscriminantConstant

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open AbelianVarietyArithmetic Hypotheses Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber NumberField Module Height FieldOfDefinitionBounds PeriodLatticeRealization

namespace ThetaToHeightReduction

theorem height_ratio_bound {G ε h D x w c c' d : ℝ} (hd : 1 ≤ d) (hG : 0 ≤ G) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hw : 0 ≤ w) (hc : 0 ≤ c) (hcc : c ≤ c') (h₁ : 2 * h ≤ (G + ε) * D + c) (h₂ : D / d ≤ x + w) :
    2 * h / d ≤ (G + ε) * x + ((G + 1) * w + c') := by
  have e₁ : 2 * h / d ≤ (G + ε) * (D / d) + c / d := by
    rw [mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right h₁ (by linarith)
  have e₂ : (G + ε) * (D / d) ≤ (G + ε) * (x + w) := mul_le_mul_of_nonneg_left h₂ (by linarith)
  have e₃ : c / d ≤ c := div_le_self hc hd
  have e₄ : (G + ε) * w ≤ (G + 1) * w := mul_le_mul_of_nonneg_right (by linarith) hw
  rw [mul_add] at e₂
  linarith

theorem thetaHeightBound_mono {g R : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} {H H' : ℝ} (h : ThetaHeightBounded W R H) (le : H ≤ H') :
    ThetaHeightBounded W R H' := fun L _ _ i y hy => (h L i y hy).trans le

end ThetaToHeightReduction

open ThetaToHeightReduction in
theorem theta_to_height_holds : ThetaToHeightReduction := by
  intro hTop hInput hAlg hGroundAll hEval hTheta12 M₁ R C hC hθ hR n K _ A
  let B : AbelianVarietyGalois.AbelianVariety3 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgNumbers →+* ℂ := (IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ).toRingHom
  letI := e.toAlgebra
  obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  obtain ⟨M, _, X, π, hPi⟩ := exists_ab_presentation (g := A.dim) (model5 B) hε rfl
  obtain ⟨W, φ, l, z, lift, hLift⟩ := hInput K M (model5 B) e ε A.dim X π hPi
  obtain ⟨m, u, m0, hU, ker⟩ := hGroundAll K M A ε A.dim X π hPi
  obtain ⟨c, θ, hFinMod, -⟩ := z.extendedGroupLaw
  obtain ⟨T, hT⟩ := hEval A.dim l X.Ω W π.ker φ u.ker X.hFinMod.sg z.sg z.iso z.jet_block_map_eq_top hLift
    (fun w hw => hU.low w hw) ker
  have hAlgW : IsAlgebraicPeriod W := hAlg _ W c ε θ hFinMod
  refine ⟨e.toAlgebra, X.Ω, m, u, W, T, m0, hAlg _ X.Ω X.c ε X.θ X.hFinMod, hAlgW, hU, hT, fun S good => ?_⟩
  obtain ⟨hRPos, hRDvd, hLogHeightLe⟩ := hR A.dim n
  have hDimEq11 : AbelianVarietyGalois.dim B = A.dim := rfl
  obtain ⟨L, _, y, rfl, deg, le, hEq⟩ := exists_uniform_residue_field_bound (A := B)
    (n := A.dim + R A.dim n + finrank ℚ K) (S := S) (Nat.le_add_left _ _) (by omega) hRPos.ne' (by omega) hRDvd
    (fun w hw γ ⟨F, h⟩ k Q nd => good w hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
      ⟨F.p, F.prime, F.e, F.above, fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ k Q
        fun c => nd ((Int.cast_natCast (R := 𝓞 K) k).symm ▸ c :)) z (by omega) one_ne_zero (by omega)
    fun γ a b => lift γ ⟨b, a⟩
  obtain ⟨v, hV, -⟩ := y.exists_theta_constants_same_height hRPos.ne'
  have h₁ := (hθ (8 * A.dim) n).2 (R A.dim n) hRPos hLogHeightLe y.Ω y.siegelProof _ y.i v hV
  have h₂ := root_discr_le_explicit K L _ S le deg hEq
  have hFormNe : thetaConstant (R A.dim n) y.Ω ≠ 0 := fun h0 =>
    (hTop (8 * A.dim) (R A.dim n) hRPos y.Ω (even_iff_two_dvd.2 (dvd_trans (by norm_num) hRDvd)) hAlgW).1 0 h0
  refine thetaHeightBound_mono (hTheta12 _ _ y.Ω _ y.i v hFormNe hV) ?_
  have hd : (1 : ℝ) ≤ finrank ℚ L := Nat.one_le_cast.2 finrank_pos
  have hCBound := hC (show 8 * A.dim + n + R A.dim n + finrank ℚ L ≤
    8 * A.dim + n + R A.dim n + torsionFieldDegreeBound (A.dim + R A.dim n + finrank ℚ K) by omega)
  have e₈ : ((8 * A.dim : ℕ) : ℝ) / 2 = 4 * A.dim := by push_cast; ring
  simp only [e₈] at h₁
  have key := height_ratio_bound hd (by positivity) (by positivity)
    (div_le_self zero_le_one (le_add_of_nonneg_left n.cast_nonneg)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_le.2 hCBound) h₁ h₂
  exact key.trans_eq (by simp only [finalHeightConstant2]; push_cast; ring)

end ArithmeticCore.AbelianHeights2.Dual
