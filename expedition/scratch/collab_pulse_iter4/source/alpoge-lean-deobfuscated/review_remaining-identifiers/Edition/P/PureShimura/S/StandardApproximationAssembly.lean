/- Reading edition
Combines transfer, dimension, finiteness, boundary and field hypotheses to prove explicit
local approximation schemes and the statement that bounded forms are approximated by
modular forms.
-/

import P.PureShimura.C.CongruenceInvarianceAndUniversalExponent
import P.SpecialPoints.C.CommutedLinearApproachInstances
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.SpecialPoints.W.WeightedTensorApproximationBounds
import P.PureShimura.U.UniformisationStatementVariants
import P.PureShimura.E.ExplicitModularApproximationStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.Std
open Matrix Complex Filter Topology PureShimura2.SubdataAndModularForms
open W (norm2 realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn approxClosure FrameworkConditions isLieEmbeddingWithBasepoint UniformApproximationBound2 isIrreducibleDatum AdmissibleExtension ExponentVector SubFamily)
open EntrywiseAnalyticAt (domainActionMatrix ProjectiveThetaImageInvariance hasFamilySizeWithAdvice)
open L (hgZero2)
open L (ratMatrixToReal_mul realMatrix_one realMatrix_mul_ad_eq_ad_mul canonical_heights_holds3 cast_integral_matrix_inv_products)
open W (boundedIntegralGeneratorData)
open EntrywiseAnalyticAt.P (integral_cast_isAutomorphism arithmeticAction_mem_of_terms channelSide rebased_domain_eq)
variable {D₀ D D' : Datum2} {γ : IntGL D.n} {x y : Vec2 D.n ℝ} {l t α : SquareMatrix D.n ℚ} {B Z : ℕ}
theorem local_approx_scheme_of_eta (cn : ProjectiveThetaImageInvariance) (tr : HasPairedFlagTransfer) (gp : QuadraticFieldExtensionBound) (st : UniformApproximationBound2) (coordForm : EmbeddingConjugacy) (quarterMin : CenterConfigurationExplicitStatement) (tensor2 : ModelDimensionFormula) (sp : PureShimuraBounds2.TorusRealizesGoodSet.ZeroEstimates) {η : ℝ} (hBaseCase7 : 0 < η) :
    uniformTransferStatementTop (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 17)) (Sₜ := PureShimuraBounds2.WeightedTensor.Lower η) fun c D _ y t => ∃ c₁ ≤ c, archimedeanSum c₁ η D y fun i => realSquareMatrix (t i) := fun D₀ y₀ t₀ C n => .up (.ofA (j := 2) ((model_bound_of_growth_and_coordinates cn tr gp st coordForm quarterMin.to_combined_input hBaseCase7 D₀ y₀ t₀ C n).imp fun _ ⟨τ, h⟩ => ⟨τ, h⟩) fun R b s =>
  ⟨_, le_rfl, (), trivial, fun D ι X t a l u v => ⟨_, le_rfl, PureShimuraBounds2.WeightedTensor.EquivariantApproximation.model_bound_of_growth_and_coordinates tensor2 sp quarterMin.to_combined_input hBaseCase7 C b s D ι X t a l u v⟩⟩)
theorem approx_closure_scheme_explicit (tensor2 : ModelDimensionFormula) (nm : NumericalDomainBounds) : uniformInDimension (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 9)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D => ∀ Z x y, IsReduced2 D Z y → approxClosure D 1 x y → IsReduced2 D (2 ^ c * Z) x := fun n =>
  (nm n).imp_of_const fun c h => ⟨h.1, fun D l Z x y m k => ⟨k.1, fun a z => (m.2 a z).trans (by
    rw [Nat.cast_mul, mul_comm _ (Z : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left (((h.2 D l y m.1 x k.1).2.2.2.1 _).trans (mul_le_mul_of_nonneg_right ?_ (domainPairMatrix_nonneg k.1 _)))
      Z.cast_nonneg
    rw [← ((tensor2 D y m.1).2.2.1 x k.1).2.2.1, Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_one.2 (show domainSeparation D y x ≤ 1 from k.2.trans_eq (one_pow 2))]) c)⟩⟩
theorem approx_by_modular_form_explicit_holds (cn : ProjectiveThetaImageInvariance) (tr : HasPairedFlagTransfer) (tensor2 : ModelDimensionFormula) (gp : QuadraticFieldExtensionBound) (nm : NumericalDomainBounds) (coordForm : EmbeddingConjugacy) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (hAuxStep2 : BoundedRationalFrameApprox) (hkLe3 : SmallFixedPointApprox) (st : UniformApproximationBound2)
    (quarterMin : CenterConfigurationExplicitStatement) (sp : PureShimuraBounds2.TorusRealizesGoodSet.ZeroEstimates) : approxByModularFormExplicit := fun η hBaseCase7 D₀ y₀ t₀ C n => by
  obtain ⟨c, _, -, hFinMod⟩ := local_approx_scheme_of_eta cn tr gp st coordForm quarterMin tensor2 sp hBaseCase7 D₀ y₀ t₀ C n
  obtain ⟨b, _, -, quarterMin⟩ := quarterMin D₀ y₀ t₀ C n
  obtain ⟨w, _, -, hAuxStep2⟩ := hAuxStep2 D₀ y₀ t₀ C n
  obtain ⟨e, hkLe3⟩ := hkLe3 n
  obtain ⟨a, -, hASpec⟩ := approx_closure_scheme_explicit tensor2 nm n
  refine ⟨c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e, (), trivial, fun D ι X t s l hIndexBound hCapacityBound Γ Y B v k Z f hF p T q => ?_⟩
  obtain ⟨c₁, c1, hFinMod⟩ := hFinMod D ι X t s l hIndexBound hCapacityBound
  obtain ⟨-, ⟨hy, -⟩, -, quarterMin⟩ := quarterMin D ι X t s l hIndexBound hCapacityBound
  replace hAuxStep2 := hAuxStep2 D ι X t s l hIndexBound hCapacityBound
  replace hkLe3 := hkLe3 D X l s hIndexBound.2.2.2.2.1
  replace hASpec := hASpec D l
  obtain ⟨p1, p2, hPRelation, hPowBaseLe⟩ := admissible_of_index (X := X) (k := k) (Z := Z) (b := b) (by omega) c1 p
  have hPowBound := (Nat.pow_le_pow_left hPowBaseLe e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega)
    (Nat.le_add_left _ (c + (2 * a + 1) + (a + c + 4) * w))))
  have hKAndConstBounds : 0 < k ∧ c₁ ≤ k ∧ c₁ ≤ c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e := by omega
  generalize c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e = c' at *
  generalize reindexRat ι y₀ = y at *
  have hGammaSpec := fun γ (m : γ ∈ Γ) => congruence_mem_framework inner_frame_apply_eq_matrix_sum s (v.1 m)
  obtain ⟨-, g1, g2, -, hGroupSpec⟩ := gp D
  have hLiftIntertwiner : ∀ i l, HasCompatibleGaloisLift D B (t i) l → ∃ α ∈ FrameworkConditions D, realSquareMatrix l * α = α * realSquareMatrix (t i) ∧ α *ᵥ y ∈ IsTrivialOn D (realSquareMatrix l) := fun i l ⟨α, m, e⟩ =>
    have e' : realSquareMatrix l * realSquareMatrix α = realSquareMatrix α * realSquareMatrix (t i) := (ratMatrixToReal_mul _ _).symm.trans ((congrArg realMatrix e).trans (ratMatrixToReal_mul _ _))
    ⟨_, m.2.1, e', m.1.2.2.2 y hy, by rw [mulVec_mulVec, e', ← mulVec_mulVec, show realSquareMatrix (t i) *ᵥ y = y from (quarterMin i).2.2.1]⟩
  letI : MulAction Γ {q : Fin 2 × SquareMatrix D.n ℚ // HasCompatibleGaloisLift D B (t q.1) q.2} :=
    { smul := fun γ q => ⟨(q.1.1, queryKey γ.1 * q.1.2 * queryKey γ.1⁻¹), compatibleLift_conj gp (v.1 γ.2) (hGammaSpec _ γ.2) q.2⟩
      one_smul := fun q => Subtype.ext (Prod.ext rfl (show queryKey 1 * _ * queryKey 1⁻¹ = _ by
        rw [inv_one, show queryKey 1 = 1 from L.cast_integral_matrix_one, one_mul, mul_one]))
      mul_smul := fun γ δ q => Subtype.ext (Prod.ext rfl (show hgZero2 ℚ (γ.1 * δ.1) * _ * hgZero2 ℚ (γ.1 * δ.1)⁻¹ =
        hgZero2 ℚ γ.1 * (hgZero2 ℚ δ.1 * _ * hgZero2 ℚ δ.1⁻¹) * hgZero2 ℚ γ.1⁻¹ by simp only [_root_.mul_inv_rev, L.cast_integral_matrix_mul, mul_assoc])) }
  obtain ⟨u, u1, hUBound, hUSpec⟩ := hFinMod k hKAndConstBounds.2.1 Γ {x | IsReduced2 D (2 ^ a * Z) x} {q : Fin 2 × SquareMatrix D.n ℚ // HasCompatibleGaloisLift D B (t q.1) q.2} (·.1.1)
    (fun q => realSquareMatrix q.1.2) (fun q => f q.1.1 q.1.2)
    ⟨fun q x m => by
      obtain ⟨α, a1, a2, a3⟩ := hLiftIntertwiner _ _ q.2
      obtain ⟨z, -, hZRelation, hZBound⟩ := (hGroupSpec _ a3.1).2.2.1 x m.1
      have r := (quarterMin _).2.2.2.2 B _ q.2
      have r := (realInvolution_of_equivariant r.1 r.2.1).1
      have cm : Commute (realSquareMatrix q.1.2) (ad D.L ℝ z) := (r.1.2 z).trans (by rw [hZBound _ r m.2 a3.2])
      exact ⟨_, (g2 _ (g1 z)).2.2 α a1, by rw [← mulVec_mulVec, ← hZRelation], by rw [← mul_assoc, cm.exp_right.eq, mul_assoc, a2, mul_assoc]⟩,
    fun h h1 h2 i => by
      obtain ⟨α, ⟨a1, a2, q, q0, cartanForm_map_one, a3⟩, hAlphaSpec⟩ := hAuxStep2 _ h h1 (hasUniformSpreadGain_mono_bound h2 (Nat.le_add_right _ (c₁ * k ^ 2)))
      have d : IsUnit α.det := Ne.isUnit fun z => (g2 _ a2).1.1.1.ne_zero (((Rat.castHom ℝ).map_det α).symm.trans (by rw [z, map_zero]))
      have e := nonsing_inv_mul_cancel_right α (α * t i) d
      refine ⟨⟨(i, _), α, ⟨a1, a2, q, q0, cartanForm_map_one.trans p1, a3⟩, e⟩, rfl, _, a2, (ratMatrixToReal_mul _ _).symm.trans ((congrArg realMatrix e).trans
        (ratMatrixToReal_mul _ _)), fun v => (mul_le_mul_of_nonneg_right ?_ (domainPairMatrix_nonneg h2.1 _)).trans (hAlphaSpec v)⟩
      exact_mod_cast Nat.le_add_left _ _,
    fun h h1 h2 q cartanForm_map_one x m d => by
      have r := fun i => (quarterMin _).2.2.2.2 B _ (q i).2
      obtain ⟨x', x1, hXAuxBound, hXAuxSpec⟩ := hkLe3 ((X + B + 2) ^ b + B) (fun i => (q i).1.2) x (by omega) (fun i => ⟨(r i).1, (r i).2.2.imp
        fun _ z => ⟨z.1, z.2.1.trans (Nat.le_add_right _ _), z.2.2⟩, (m i).2⟩) (hasUniformSpreadGain_mono_bound (hASpec _ _ _ h2 d) (by omega))
      refine ⟨x', fun i => ⟨hXAuxBound.1, hXAuxSpec i⟩, ?_, hXAuxBound.1, hXAuxBound.2.trans (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le
        (Nat.cast_pos.2 hKAndConstBounds.1) (Nat.cast_le.2 (by omega))) 2)⟩
      rw [(cartanForm_map_one 0).1, (cartanForm_map_one 1).1]
      exact T.2 (fun i => (q i).1.2) x' (fun i => (cartanForm_map_one i).1.subst (motive := fun z => HasCompatibleGaloisLift D B (t z) _) (q i).2) ⟨⟨hasUniformSpreadGain_mono_bound x1.1 hPowBound, x1.2.1, x1.2.2.imp fun _ z =>
        ⟨z.1.trans hPowBound, z.2⟩⟩, hXAuxSpec, h, h1, fun i => (cartanForm_map_one i).2⟩,
    fun γ m => ⟨hGammaSpec γ m, fun _ => hasUniformSpreadGain_congruence (v.1 m), fun x n e => congrArg Subtype.val (EntrywiseAnalyticAt.P.linear_combination_not_torsion canonical_heights_holds3 dvd_rfl n ⟨γ, v.1 m⟩ e)⟩,
    fun r => (fin hy r).subset fun γ m => ⟨v.1 m.1, m.2⟩,
    fun γ q => ⟨rfl, by
      change realMatrix (queryKey γ.1 * q.1.2 * queryKey γ.1⁻¹) * _ = _
      rw [ratMatrixToReal_mul, ratMatrixToReal_mul, realMatrix_intCast, realMatrix_intCast, mul_assoc, (cast_integral_matrix_inv_products γ.1).2, mul_one]; rfl, fun x m => (T.1 _ _ q.2 x m).2 γ γ.2⟩,
    fun z => ⟨let ⟨_, _, _, m⟩ := hLiftIntertwiner _ _ z.2; (T.1 _ _ z.2 _ m).1.1, q _ _ z.2⟩⟩
  exact ⟨u, coefficientSpace_of_bounded cn u1 hUBound, fun x m => (hUBound x m).1.trans (Nat.cast_le.2 hKAndConstBounds.2.2), fun i l m x n z => hUSpec ⟨(i, l), m⟩ x n fun _ => hASpec _ _ _ z⟩
end PureShimura2.ModularFunctionBounds.Std
