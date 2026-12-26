/- Reading edition
States a weighted comparison between two chart approximations with related transported
elements and proves it from two supplied hypotheses, alongside an analogous
pair-consistency statement.
-/

import P.PureShimura.C.ChartDivisibilityAndPointUniqueness
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.E.EnvironmentLevelStructuralStatements
import P.PureShimura.L.LargePrimeQuantifierCombinators
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.centralizerSet
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2 MvPolynomial
open Lie (isAutomorphismMatrix)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
section
variable {p m : ℕ} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {U : degreeFactor2 p W m}
variable (w : IsPadicHenselRing p W)
include w
end
variable {p : ℕ} {D : Datum2} {𝒞 : D.ThetaFamilyData} [Fact p.Prime] {e : Environment D 𝒞 p} {N M : ℕ} {O : Type} [CommRing O] {a a' : LevelStructure2 e (3 * M)}
  {κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)}
def PairConsistencyAtLevelEight : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 8)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => ForAllCoprimeLevels e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ, TorsionApproximation p O →
  (pIdeal p O).IsMaximal → exponentialTransportMatrix e N a a' κ j x x' Γ → pairConsistencyIndicator e a' j x'
theorem adjusted_implies_pair_consistency2 (w : boundedFiberWitnesses) (hEtaleIdempotent : EtaleDiagonalIdempotent) (cl : SubgroupClosureAndRationality) (quarterMin : AdmissibleExtension) (auxInput5 : ThetaTruncationEstimates) (nb : UniversalChartLiftData) (mem_roots_map_of_eval_eq_zero : BaseFrameExists) : PairConsistencyAtLevelEight := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( forAllLargePrimesEnv_mp nb <| forAllLargePrimesEnv_mp mem_roots_map_of_eval_eq_zero <|
    forAllLargePrimesEnv_of_forall fun D _ p _ e _ h3 _ ⟨E₀, mem_roots_map_of_eval_eq_zero⟩ _ nb M c a m a' m' N κ O _ j x x' Γ pa q h => by
  have hLocalSpec := exists_rat_point_near w e.toLoc
  obtain ⟨B, _, i, y, hBSpec, hISpec, hYSpec, hLift⟩ := quarterMin p _ a'.R (MvPolynomial (Fin e.s.m) e.W) _ fact_prime ⟨a'.eq_one_of_pow_eq_one_of_reduction, a'.torsion_bound_of_projection_inputs⟩ (etale_coordinate_ring_properties a'.intervalProjection2)
    (MvPolynomial.map (Int.castRingHom _)) (IsRegular.of_ne_zero fun z => hLocalSpec.2.1.1.ne_zero (C_eq_zero.1 ((map_natCast C p).trans z)))
  let U : LocalChart4 e := ⟨B, i.comp C, fun l => i (X l), hBSpec, by
    rwa [show eval₂Hom (i.comp C) (fun l => i (X l)) = i from ringHom_ext (by simp) (by simp)]⟩
  obtain ⟨z, ⟨hZMem, rfl⟩, -⟩ := hLift O (eval₂Hom j fun l => x' (a'.t l)) x' pa.2 (ringHom_ext' (Subsingleton.elim _ _) (by simp))
  obtain rfl : z.comp U.j = j := RingHom.ext fun r => (DFunLike.congr_fun hZMem _).trans (eval₂Hom_C _ _ r)
  obtain ⟨s, ε, V, π, c1, c2⟩ := exists_finite_unit_cover hLocalSpec auxInput5 U
  obtain ⟨l, u⟩ := c1 O z pa q
  by_contra n
  refine q.ne_top (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 ?_) u)
  simpa using constantCoeff_compat hLocalSpec hEtaleIdempotent cl a'.intervalProjection2 (chart_point_eq_of_close_coords w m') (U := U) (x := y) (fun l => by simpa using DFunLike.congr_fun hYSpec (X l)) z pa q Empty.elim
    (fun baseHom2 _ => ∃ ξ Γ', approxChartWitness (a := a) N a' κ ξ baseHom2 Γ') 1 (fun f k => by
      have := adjusted_divisibility_transfer mem_roots_map_of_eval_eq_zero c m m' h 1 (rename (Sum.elim (.inr ∘ .inl) Empty.elim) f) fun ξ baseHom2 Γ' o => by
        rw [val, eval₂_rename, Sum.comp_elim]; exact k baseHom2 _ ⟨ξ, Γ', o⟩
      rwa [val, eval₂_rename, Sum.comp_elim, Subsingleton.elim (_ ∘ Empty.elim) Empty.elim] at this) (C (ε l)) fun v v0 _ ⟨_, _, _, _, _, t⟩ => by
      rw [eval₂_C, pow_one]
      by_contra d
      obtain ⟨v', rfl⟩ := (c2 l).2.2 _ v hLocalSpec.2.1.2 (isUnit_of_not_p_dvd hLocalSpec.2.1 hLocalSpec.2.2.1 d)
      obtain ⟨z', rfl⟩ := (c2 l).2.2 _ z pa.2 u
      obtain ⟨-, -, E, E', -, o, -⟩ := t
      refine n ⟨_, _, _, o, fun r k => (((nb M c a' m').1 r k).2 _ (V l).j ((π l).comp y) (V l).pad (c2 l).2.1).imp fun g hg => ⟨?_, ?_⟩⟩
      · exact congrArg e.ι ((DFunLike.congr_fun (((c2 l).1.comp_j_eq v').symm.trans v0) g).symm.trans (congrArg v' hg))
      · exact (congrArg z' hg).symm.trans (DFunLike.congr_fun ((c2 l).1.comp_j_eq z') g).symm)
def weightedComparisonStatement : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 27)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ForAllCoprimeLevels e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ levelCongruenceSet D p 3, ∀ κ₂ ∈ levelCongruenceSet D p 3,
  ∀ (U : LocalChart4 e) x x₂ Γ, QuasiperiodicLift a N a₂ κ₂ U x x₂ Γ → ∀ z ∈ U.coefficientSpace, ∀ x₁ Γ₁ g, IsUnit g → Γ.map z = g * Γ₁ → approxChartWitness N a₁ κ₁ (z.comp x) x₁ Γ₁ →
    exponentialTransportMatrix e 0 a₁ a₂ (κ₂ * κ₁⁻¹) (.id _) x₁ (z.comp x₂) g
theorem weighted_comparison_holds (coordForm : QuasiperiodicLiftProperties2) (on : TaggedIndexCharacterization) : weightedComparisonStatement := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( forAllLargePrimesEnv_mp coordForm <| forAllLargePrimesEnv_mp on <|
    forAllLargePrimesEnv_of_forall fun D C p _ e _ h3 _ on _ coordForm M hMCondition a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₂ Γ F₂ z s x₁ Γ₁ g u eg ⟨α, y, o, t⟩ => by
  obtain ⟨α₂, y₂, -, t₂⟩ := (coordForm M hMCondition a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (section_comp_base_eq_iota s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, hTauCondition, -, -, -, hOrbitRelation⟩ := id o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := exists_congruence_adjust_gadget (fun _ => entry_bound_one_of_mem_levelSet k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [onChart_matrix_unique h3 l v' v, RingHom.coe_comp, ← Matrix.map_map, eg, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul,
    ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _ ((on N β ⟨d, cd, hb⟩).1 α o t1 (gadget_eqv_one_mod_three l k₁ t))
    ⟨gadget_eqv_one_mod_three l k₂ t₂, M, hMCondition, a, m, a₂, m₂, U, x, x₂, _, F₂.mono_level (sameValueAt_symm s2), z, s, splitGadget_congr (sameValueAt_symm s2) t₂⟩
    M hMCondition a₁ m₁ M hMCondition a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map e.ι.mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [rational_action_mul, translate_translate_basepoint_eq hTauCondition hOrbitRelation] at v₂
  refine adjusted_of_approx_witness ⟨castMap2 γ, _, basepoint_compatible_of_congruence cd hb' k, height_of_mem_congruence k, ?_, E₁, E₂, translate_translate_basepoint_eq hTauCondition hOrbitRelation ▸ v₁, v₂, ?_⟩
  · have := congr_mul_right (congruent_one_zero_iff.1 k₁.2.2) (sameValueAt_trans (congruentMod_mul_left (fun _ => entry_bound_one_castInt γ) (sameValueAt_symm t2)) (adelic_map_mul (p := p) (castMap2 γ) α ▸ s2))
    rwa [mul_assoc, gen_mul_inv h3 k₁.1, mul_one] at this
  · have := congrArg (fun x : EnvironmentMatrix e => x * ratMatrixToComplex α⁻¹) w₂
    simp only [rat_cast_int_matrix_mulVec, Matrix.mul_assoc, ratMatrix_mul_inv_of_isogeny t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this)
end PureShimura2.FrobeniusChartsAndTransfer.centralizerSet
