/- Reading edition
Combines stabilizer, lifting, analytic, transcendence, theta algebraicity, and atypical
framework hypotheses to deduce two core effective stabilizer bound statements for a
scheme.
-/

import P.SpecialPoints.K.KillingMatrixAndReductionCoverBounds
import P.PureShimura.S.StabilizerBoundImplication
import P.PureShimura.P.PullbackOfFixedSubspacesAlongEmbedding

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.PadicLevelBounds.CellAssignment
open Matrix Polynomial NumberField
open E (ComplexSubfield)
open Transfer4 (Lower2)
open W (reindexRat)
open SubdataAndModularForms (hMem8)
theorem effective_stabilizer_core_bound (hO : GeometricPointStabilizers.SubgroupClosureAndRationality) (hE : ResiduePowerLifting) (hA : arithmeticGroupFacts) : PureShimuraBounds2.EffectiveStabilizerBounds.simpleDomainStabilizerBound := by
  rintro hC D R₀ paramN hDBound hLevel25 _ hDomination ⟨hCard, _, hT⟩ ⟨hSqTermNonneg, _, hR⟩ hf
  have fx : ∀ (F : ComplexSubfield) [FiniteDimensional ℚ F] z, (∀ σ : IsIntegralAutomorph, IsRelated2 F σ (.refl ℂ) → σ z = z) → z ∈ F := fun _ _ _ => CayleyChart.hPartitionFixed
  obtain ⟨q₀, _, q0, hC⟩ : ∃ q ≤ PureShimuraBounds2.A 4 R₀, PureShimuraBounds2.Setup6.rowSchedule (fun h : GeometricPointStabilizers.ModularNonmembershipWitness => h D.n) q := ⟨_, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLevel25 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLevel25 | apply PureShimuraBounds2.Setup6.segmentProfile hLevel25 | apply PureShimuraBounds2.Setup6.scale2 hLevel25 | apply PureShimuraBounds2.Setup6.toPoint2 hLevel25, hC D.n⟩
  obtain ⟨⟨hDPos, _, hD⟩, hWitness, hBounds, hB⟩ := hf ((D.n + q₀ + 1) ^ (D.n + q₀ + 1)) (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLevel25 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLevel25 | apply PureShimuraBounds2.Setup6.segmentProfile hLevel25 | apply PureShimuraBounds2.Setup6.scale2 hLevel25 | apply PureShimuraBounds2.Setup6.toPoint2 hLevel25)
  replace hLevel25 : PureShimuraBounds2.ScaleAtLeast65536 paramN := le_trans hLevel25 hDomination
  refine ⟨hWitness, hBounds, (((hCard + 2) * hSqTermNonneg + 2) * hDPos + 2) * hWitness + ((hCard + 2) * hSqTermNonneg + (((hCard + 2) * hSqTermNonneg + 2) * hDPos + 2) * hWitness) + 1, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLevel25 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLevel25 | apply PureShimuraBounds2.Setup6.segmentProfile hLevel25 | apply PureShimuraBounds2.Setup6.scale2 hLevel25 | apply PureShimuraBounds2.Setup6.toPoint2 hLevel25, fun y U B am hUMem hMax2 => ?_⟩
  obtain ⟨x, 𝔱, δ, tr, le⟩ := hT y U B am hUMem hMax2
  obtain ⟨R, q, hq, hRoots, dg, hRest⟩ := hR _ _ _ _ _ _ _ tr
  obtain ⟨P0, r1, r2⟩ := mul_cyclotomic_roots_integral_unit (minpoly.ne_zero_of_finite ℚ δ) q0 hRest
  obtain ⟨M, hMDef⟩ : ∃ M : ComplexSubfield, M = .adjoin ℚ ((minpoly ℚ δ * (X ^ q₀ - C 1)).rootSet ℂ) := ⟨_, rfl⟩
  obtain ⟨⟨S, hSDeg, hS⟩, fd, rk, cm⟩ := kerFixedField (d := D.n + q₀) P0 (natDegree_mul_le.trans (by
    rw [natDegree_X_pow_sub_C]; omega)) hRoots.pt.2.1 r2 hMDef
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ q₀ := ⟨_, Complex.isPrimitiveRoot_exp q₀ q0.ne'⟩
  have hZetaMem : ζ ∈ M := hMDef ▸ IntermediateField.subset_adjoin _ _ ((r1 ζ).2 (.inr hζ.pow_eq_one))
  have hRootMem (j) : entriesInField M (R.π j) := fun a c => hMDef ▸ IntermediateField.adjoin.mono ℚ _ _ (fun z m => (r1 z).2 (.inl m)) ((hRoots.pr j).2.2.1 a c)
  have hZetaNe := hζ.ne_zero q0.ne'
  have hIntegralPow (k : ℤ) : IsIntegral ℤ (ζ ^ k) := IsIntegral.of_pow q0 (by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]; exact isIntegral_one)
  obtain ⟨F, hFLe, mF⟩ : ∃ F : ComplexSubfield, F ≤ M ∧ ∀ z, z ∈ F ↔ z ∈ M ∧ star z = z := ⟨M ⊓ realSubfield, inf_le_left, fun _ => Iff.rfl⟩
  have hRealDescend {A : SquareMatrix D.n ℂ} (p : entriesInField M A) (r : A.map (starRingAut : IsIntegralAutomorph) = A) : entriesInField F A := fun a c => (mF _).2 ⟨p a c, congrFun (congrFun r a) c⟩
  haveI : FiniteDimensional ℚ F := .of_injective (IntermediateField.inclusion hFLe).toLinearMap (IntermediateField.inclusion hFLe).injective
  haveI : NumberField F := ⟨⟩
  haveI : NumberField M := ⟨⟩
  have πs (j) : (R.π j).map (starRingAut : IsIntegralAutomorph) = R.π (R.conjIndex2 j) := (hRoots.pr j).2.2.2.2.1
  have hBlockMono : degreeBlock 𝔱 ≤ degreeBlock U := Submodule.span_mono (Set.image_mono le)
  have hBlockMem {a} (m : a ∈ degreeBlock U) := proj_zero_or_root_mem_of_invariant R (fun s p => span_lie_sub_of_sub am.2.1 s (hBlockMono p)) m
  obtain ⟨i⟩ : Nonempty (Fin R.m) := not_isEmpty_iff.1 fun e => hDBound.1 (comp_injective4 Complex.ofRealHom (((PureShimura2.L.eq_zero_of_ad_eq_zero D.mem
    (ext_of_mulVec2 fun a => ((R.norm_charpoly_root_le _ (mem_of_proj_vanish_or_mem R le_rfl e.elim)).1 _ (mem_of_proj_vanish_or_mem R le_rfl e.elim)).trans (zero_mulVec a).symm))).trans (valuation_pointX_nonneg_of_torsion _).symm))
  obtain ⟨ε, hε, e1, e2, hEpsSpec⟩ := exists_central_idempotent_for_root R D.mem i
  have hEpsFix {j} (h : ε *ᵥ R.z j = R.z j) : ε * R.π j = R.π j := ext_of_mulVec2 fun a => by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec a).2 j)
    rw [← mulVec_mulVec, ← ht, mulVec_smul, h]
  have hEpsConj (σ : IsIntegralAutomorph) (g : IsRelated2 F σ (.refl ℂ)) : ε * ε.map σ = ε := (hEpsSpec _ (lie_center_map_aut σ hε) 1 (by
    have p : (R.π i + R.π (R.conjIndex2 i)) *ᵥ R.z i = R.z i := by
      rw [add_mulVec, (R.consequence_of_common_and_shared i).2.1, (R.consequence_of_common_and_shared i).2.2.1 _ fun e => by have := cartan_entry_opposite_neg R i i; rw [e, (R.co i).2.1] at this; omega, add_zero]
    have r : (R.π i + R.π (R.conjIndex2 i)).map σ = R.π i + R.π (R.conjIndex2 i) := map_eq_of_agree_on_entries (hRealDescend (A := R.π i + R.π (R.conjIndex2 i)) (fun a c => add_mem (hRootMem _ a c) (hRootMem _ a c)) (by
      rw [Matrix.map_add _ (map_add _), πs, πs, oppositeRoot_involutive R i, add_comm])) g
    rw [one_smul, ← p, mulVec_mulVec, ← r, ← mul_supported, mul_add, hEpsFix e1, hEpsFix e2])).trans (one_smul _ _)
  obtain ⟨D₁, Y, n1, hY, ⟨b⟩⟩ := hB F ε ⟨inferInstance, fun z m σ => ⟨(mF _).2 ⟨(cm z (hFLe m) σ).1, by
      rw [← (cm z (hFLe m) σ).2, ((mF z).1 m).2]⟩, ((mF z).1 m).2⟩⟩ ((LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion hFLe).toLinearMap) (IntermediateField.inclusion hFLe).injective).trans rk)
    (fun a c => fx F _ fun σ g => congrFun (congrFun (show ε.map σ = ε by
      rw [← hEpsConj σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm, mul_supported, map_symm_map4, center_commute D (lie_center_map_aut σ hε) hε, hEpsConj σ g,
        hEpsConj σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm]) a) c) (hEpsConj _ agree_refl)
    (fun z => (R.consequence_of_common_and_shared i).1 (by rw [← e1, z, zero_mulVec])) hε fun ω c => (commutes_proj_of_commutes_ad R (fun s _ => c s) i).2.imp (hEpsSpec ω c)
  have hAction {A : SquareMatrix D.n ℂ} {u : Fin R.m → ℤ} (p : ∀ s ∈ degreeBlock 𝔱, A *ᵥ s = s) (h : ∀ j, A *ᵥ R.z j = ζ ^ u j • R.z j) : IsIntegralWithDenom q A := fun a c => by
    rw [eq_one_add_sum_of_root_scaling R p h, smul_add]
    refine IsIntegral.add ((isIntegral_natCast q).mul ?_) (denom_sum (fun j _ a c => ?_) a c)
    · rw [one_apply]; split_ifs; exacts [isIntegral_one, isIntegral_zero]
    · rw [smul_comm]; exact ((hIntegralPow _).sub isIntegral_one).mul ((hRoots.pr j).2.1 a c)
  have : ∀ j, ∃ A : FiniteGrowthAlgebra D₁.n, (D₁.Hom D₁ A.1 ∧ Lower2 (Y * (q * Y)) A.1) ∧ ∀ a, (a ∈ U → A.1 *ᵥ height_mul2 ℚ b.ι *ᵥ a = height_mul2 ℚ b.ι *ᵥ a) ∧
      (A.1 *ᵥ height_mul2 ℚ b.ι *ᵥ a = height_mul2 ℚ b.ι *ᵥ a → R.π j *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = 0 ∨ R.z j ∈ degreeBlock U) := fun j => by
    obtain ⟨ν, n1, hDivisible⟩ : ∃ ν, (R.z j ∉ degreeBlock U → ¬ (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · j)) ∧ ∀ k, R.z k ∈ degreeBlock U → (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · k) := by
      by_cases h : R.z j ∈ degreeBlock U
      · exact ⟨0, fun n => absurd h n, fun _ _ => by simp⟩
      · refine (hC _ (isAlgebraicOverCoords_mono4 R) (fun j k => R.A k j) _ j (fun j k => ((R.co k).2.2 j).2) (mt (hO _ _ _ R _ ⟨_, D.mem⟩ (span_lie_sub_of_sub am.2.1)
          (fun k m => (hBlockMem (conj_mem_degreeBlock starRingAut m) _).resolve_left ?_) j) h)).imp fun ν p => ⟨fun _ => p.1, p.2⟩
        rw [← πs, ← modularAction, (R.consequence_of_common_and_shared k).2.1, ← valuation_pointX_nonneg_of_torsion (starRingAut : IsIntegralAutomorph)]; exact mt (comp_injective4 _) (R.consequence_of_common_and_shared k).1
    obtain ⟨t, g, t1, t2⟩ := exists_torus_elt_with_weights R ν hZetaNe
    have hTFixes : ∀ s ∈ degreeBlock U, t.1 *ᵥ s = s := fun s m => mem_of_proj_vanish_or_mem R (W := LinearMap.eqLocus t.1.mulVecLin .id) t1 fun k =>
      (hBlockMem m k).imp_right fun p => (t2 k).trans (by rw [(hζ.zpow_eq_one_iff_dvd _).2 (hDivisible k p), one_smul]; rfl)
    obtain ⟨A, u⟩ := (hE _ _ _ _ _ b hε).2.1 t g (by
      rw [eq_one_add_sum_of_root_scaling R t1 t2]
      refine hRealDescend (fun a c => add_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) ?_) ?_
      · rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (sub_mem (zpow_mem hZetaMem _) (one_mem _)) (hRootMem k a c)
      · rw [Matrix.map_add _ (map_add _), cartan_eq_neg_one]
        refine congrArg _ ((map_sum (starRingAut : IsIntegralAutomorph).mapMatrix _ _).trans ((Finset.sum_congr rfl fun k _ => Matrix.ext fun a c => ?_).trans
          (Equiv.sum_comp (oppositeRoot_involutive R).toPerm _)))
        have := congrFun (congrFun (πs k) a) c
        simp [← this, cartan_entry_opposite_neg, dotProduct, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one q0.ne')])
    have fU : ∀ s ∈ degreeBlock U, hMem8 A.1 *ᵥ hMem8 (height_mul2 ℚ b.ι) *ᵥ s = hMem8 (height_mul2 ℚ b.ι) *ᵥ s := fun s m => vec_eq_of_conj_proj_eq b fun σ => by
      rw [mulVec_mulVec, up b u, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, termIndex, ← mul_supported, ← (mem_G_iff.1 g).2 _ hε, ← comp_symm_apply_vec σ s, ← modularAction, ← modularAction,
        ← mulVec_mulVec, hTFixes _ (conj_mem_degreeBlock σ.symm m)]
    have rc {k l} (C : Matrix (Fin k) (Fin l) ℚ) (w) : Complex.ofRealHom ∘ reindexRat C w = hMem8 C *ᵥ (Complex.ofRealHom ∘ w) :=
      (modularAction _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    have hBMem := b.quarterMin.2.2.1.2.2.2.1 y am.1
    refine ⟨A, ⟨(((hA D₁).1 A u.1).2.1.1 (((hA D₁).1 A u.1).2.2 ⟨_, hBMem, ?_⟩)).2.2, denominator_bound_of_conjugation b u hRoots.pt.2.1 (hAction t1 t2)
      (hAction (u := fun k => -(ν ⬝ᵥ (R.A · k))) (fun s m => mem_stabilizer_iff3.1 (inv_mem (mem_stabilizer_iff3.2 (t1 s m)))) fun k => ?_)⟩,
      fun a => ⟨fun m => comp_injective4 (Rat.castHom ℂ) (by rw [modularAction, modularAction]; exact fU _ (ratVec_mem_span_iff.2 m)), fun e => or_iff_not_imp_right.2 fun n => ?_⟩⟩
    · rwa [comp_injective4 Complex.ofRealHom (x := reindexRat A.1 (reindexRat _ y)) (y := reindexRat _ y) (by
        rw [rc, rc]
        exact fU _ (PureShimura2.L.mem_rationalSpan_iff_forall_functional.2 fun φ => PureShimura2.L.mem_real_span_iff_rho_add_central.1 am.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))]
    · rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ hZetaNe), ← mulVec_smul, ← t2, mulVec_mulVec, t.inv_mul, one_mulVec]
    · have e' : t.1 *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = ε *ᵥ (Rat.castHom ℂ ∘ a) := by
        have p : b.J' * hMem8 (height_mul2 ℚ b.ι) = ε := termIndex b (.refl ℂ)
        rw [← p, ← mulVec_mulVec, mulVec_mulVec _ t.1, ← u.2, ← mulVec_mulVec]
        exact congrArg _ (by have := congrArg (Rat.castHom ℂ ∘ ·) e; simp only [modularAction] at this; exact this)
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 ((R.dec (ε *ᵥ (Rat.castHom ℂ ∘ a))).2 j)
      have := congrArg (R.π j *ᵥ ·) e'
      simp only [mulVec_mulVec _ (R.π j) t.1] at this
      rw [← (commutes_proj_of_commutes_ad R (fun s m => by rw [(mem_G_iff.1 g).1, t1 s m]) j).1, ← mulVec_mulVec, ← hs, mulVec_smul, t2, smul_comm] at this
      rw [← hs]
      exact by_contra fun z => n1 n ((hζ.zpow_eq_one_iff_dvd _).1 (smul_left_injective ℂ z (this.trans (one_smul _ _).symm)))
  choose A a1 a2 using this
  have quarterMin := b.quarterMin.2.2.1
  have h1 := scale2 le_rfl hq
  have hBSpec := b.quarterMin.2.1
  refine ⟨D₁, height_mul2 ℚ b.ι, Y, Y * (q * Y), R.m, fun j => (A j).1, b.quarterMin.1, n1, ⟨quarterMin.1.imp fun _ p => ⟨p.1, p.2.1.trans hBSpec, p.2.2⟩, quarterMin.2⟩,
    add_mul_mul_le_pow_succ h1 (scale2 (scale2 h1 (hD M F S q rk hSDeg hFLe hS)) hY), (a1 i).2.1, a1, fun a => ⟨fun m j => (a2 j a).1 m, fun h => ratVec_mem_span_iff.1 ?_⟩,
    mem_congruence_of_congr b hE hA hε⟩
  have m := mem_of_proj_vanish_or_mem R hBlockMono fun j => (a2 j a).2 (h j)
  obtain ⟨I, hI⟩ := exists_left_inverse2 quarterMin.2.1
  refine mem_of_proj_vanish_or_mem R hBlockMono fun j => or_iff_not_imp_right.2 fun n => ?_
  rw [← one_mulVec (_ *ᵥ _), ← cartan_eq_neg_one (Rat.castHom ℂ), ← hI, mul_supported, ← mulVec_mulVec]
  refine (congrArg _ (vec_eq_of_conj_proj_eq b fun σ => ?_)).trans (mulVec_zero _)
  have := (hBlockMem (conj_mem_degreeBlock σ m) j).resolve_right n
  rw [modularAction, mulVec_mulVec, ← (commutes_proj_of_commutes_ad R (fun s _ => lie_center_map_aut σ hε s) j).1, ← termIndex b, show σ ∘ Rat.castHom ℂ ∘ a = Rat.castHom ℂ ∘ a from
    funext fun _ => map_ratCast σ _, ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact this.trans (mulVec_zero _).symm
end PureShimura2.PadicLevelBounds.CellAssignment
namespace PureShimura2.GeometricPointStabilizers.PullbackFixedSpaces
open Matrix PureShimura2.Z.logT OrbitClosuresAndStabilizers
open PureShimura2.LinearGroup (roundedWeight_le_scaled arithmetic_action_inv_apply2)
open PureShimura2.EntrywiseAnalyticAt.P (arithmeticAction_mul_apply arithmeticAction_one_apply)
open PureShimura2.H (modularAction)
open W (reindexRat)
open Siegel2.F (coordForm)
theorem effective_stabilizer_scheme_bound (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (ch : FunctionalTranscendence.PeriodCoordinateTopology) (hDistLe6 : ThetaBaseExistence) (al : ThetaAlgebraicityFromTorsion) (hLower8 : Siegel2.F.ProductExpansionNormBounds) (p2 : Siegel2.F.BinaryPolynomial2) (re : ModularFormPullback) (hOrbit6 : FiniteDegreeClosureCardBound) (S : Scheme2) :
    PureShimuraBounds2.EffectiveStabilizerBounds.uniformRestrictedStabilizerBound S := by
  rintro D n paramN cr hLevel25 hCore8 _ ⟨c₁, _, ta⟩ ⟨c₂, _, r, z, hZSpec⟩
  have hCutProp : W.isIrreducibleDatum D := let ⟨_, _, _, _, _, _, _, _, d⟩ := cr; d.cut.chartData2.1
  obtain ⟨w₀, E₀, -⟩ := (hZSpec D 1 ((killingMatrix2 D.L ℤ).det.natAbs + 3) 3 hCutProp (by omega) ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _), fun x => by simp, fun y m => Set.mem_of_eq_of_mem (modularAction_one2 y) m, by
    push_cast; omega, fun v _ => Submodule.subset_span ⟨1, v, fun _ => by simp, by simp⟩⟩ three_pos dvd_rfl (by omega)).1
  have hDetBound2 : ((killingMatrix2 D.L ℤ).det.natAbs + 3 + 2) ^ c₂ ≤ PureShimuraBounds2.A 9 paramN := by
    have := PureShimuraBounds2.Setup6.killing_det_le_ack hLevel25 hCore8
    exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLevel25 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLevel25 | apply PureShimuraBounds2.Setup6.segmentProfile hLevel25 | apply PureShimuraBounds2.Setup6.scale2 hLevel25 | apply PureShimuraBounds2.Setup6.toPoint2 hLevel25
  generalize ((killingMatrix2 D.L ℤ).det.natAbs + 3 + 2) ^ c₂ = Δ at E₀ hDetBound2
  refine ⟨Δ + (3 + c₁ * 2) * D.n ^ 2 + (2 * n * w₀ + (c₁ + 3) * c₂) * W.domainComplexDimension D ^ 2, by
    have := (le_self_add.trans E₀.pos.2.2.2.2).trans hDetBound2
    have := hCore8.1
    have := (PureShimuraBounds2.EffectiveStabilizerBounds.B.half_period_rank_le_dimension D).trans this
    exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLevel25 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLevel25 | apply PureShimuraBounds2.Setup6.segmentProfile hLevel25 | apply PureShimuraBounds2.Setup6.scale2 hLevel25 | apply PureShimuraBounds2.Setup6.toPoint2 hLevel25, fun y U B M₀ a d hMax2 m0 hMem => ?_⟩
  obtain ⟨D₁, ι, X, N, s, τ, s₁, n₁, quarterMin, sz, hSize, ht, hU, ex⟩ := ta y U B a d hMax2
  obtain rfl : U = pullbackFixedSubspace ι τ := Submodule.ext fun v => (hU v).trans mem_fixedSubmodule_iff.symm
  obtain ⟨w, E, -⟩ := (hZSpec D₁ ι (X + 3) 3 s₁ (by omega) ⟨quarterMin.1.imp fun _ p => ⟨p.1, by omega, p.2.2⟩, quarterMin.2.1, quarterMin.2.2.1, quarterMin.2.2.2.1,
    quarterMin.2.2.2.2.1.trans (by push_cast; omega), quarterMin.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)).1
  obtain ⟨e, j, e0, en, hjSpec, re⟩ := re D D₁ ι X X hCutProp s₁ quarterMin
  obtain ⟨c, -⟩ := ch D₁
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N ^ 2 * M₀ := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have hThreeDvd : 3 ∣ M := hM ▸ hMem.mul_left _
  obtain ⟨_, θ, 𝒯, b⟩ := hDistLe6 D M M0 hThreeDvd
  obtain ⟨K, G⟩ := exists_graded_framework b
  have A := al D M _ θ 𝒯 M0 hThreeDvd b
  have I := fun j => basisChange_of_unit_det (ht j).2.2.1.isUnit (ht j).1.1 (ht j).1.2
  have l : ∀ j, ∀ γ ∈ D₁.level2 M, ∃ β ∈ D₁.level2 3, τ j * castMap2 γ = castMap2 β * τ j := fun j γ g => by
    obtain ⟨P, P', p, p'⟩ := (ht j).2.2.2
    obtain ⟨S, s1, s2⟩ := exists_integral_conjugate (I j) ⟨_, p.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩ ⟨_, p'.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
      ⟨_, hM⟩ (congr_one_of_mem_congruence g)
    obtain ⟨β, hScaledLe, hTagCapacity⟩ := exists_mem_congruence_eq_one_add_smul (basisChange_mul (basisChange_mul (I j) (basisChange_of_mem_congruence g)) (basisChange_inv (I j))) s1 s2
    exact ⟨β, hScaledLe, by rw [hTagCapacity, nonsing_inv_mul_cancel_right _ _ (isUnit_det_of_basisChange (I j))]⟩
  obtain ⟨T, u, v⟩ := exists_forms_cutting_twistedFixedSet I l cn c E hThreeDvd
  have im := quarterMin.2.2.2.1
  have up : ∀ β ∈ D.level2 M, ∃ β₁ ∈ D₁.level2 3, (∀ x, reindexRat ι (act2 β x) = act2 β₁ (reindexRat ι x)) ∧ ∀ j, ∃ ε ∈ D₁.level2 3, ∀ x,
      modularAction D₁ (τ j) (act2 β₁ x) = act2 ε (modularAction D₁ (τ j) x) := fun β g => by
    obtain ⟨β₁, p, q⟩ := ex M M0 hThreeDvd β g
    refine ⟨β₁, roundedWeight_le_scaled hThreeDvd p, fun x => ?_, fun j => (l j β₁ p).imp fun ε t => ⟨t.1, fun x => ?_⟩⟩
    · rw [← actOn_intCast_eq_arithmeticAction, ← actOn_intCast_eq_arithmeticAction]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) ((L.ratMatrixToReal_mul _ _).symm.trans ((congrArg realMatrix q).trans (L.ratMatrixToReal_mul _ _)))).trans
        (mulVec_mulVec _ _ _).symm)
    · rw [← actOn_intCast_eq_arithmeticAction, ← actOn_intCast_eq_arithmeticAction, ← action_mul4, t.2, action_mul4]
  have h := mem_realSpan_pullbackFixed_iff.1 a.2.2
  have ws := (ignoreExtra quarterMin.2.2.1 I a.1 (im y a.1) h).2
  have height_mul2 : ∀ x, x ∈ {x ∈ D.X | ∀ f ∈ (fun f x => j x ^ (w + w) * f (reindexRat ι x)) '' T, f x = 0} ↔ x ∈ D.X ∧ reindexRat ι x ∈ scaledOrbitSet τ := fun x =>
    and_congr_right fun m => by
      rw [← v, Set.forall_mem_image]
      exact ⟨fun p => ⟨im x m, fun f q => (mul_eq_zero.1 (p q)).resolve_left (pow_ne_zero _ (hjSpec x m))⟩,
        fun p f q => mul_eq_zero_of_right _ (p.2 f q)⟩
  obtain ⟨t1, t2⟩ := A ⊤ D.y₀ ⟨EntrywiseAnalyticAt.P.base_point_mem_domain, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩
  rw [show orbitSet (D.level2 M) (D.subspaceSlice ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact action_mem_domain2 g n.1)
    fun y n => mem_orbit_self2 ⟨n, L.mem_realSpan_top⟩] at t1 t2
  replace t2 : Siegel2.F.dim D.X (coordForm θ) D.X = W.domainComplexDimension D := by rw [t2, Datum2.hFinMod, inf_eq_right.2 fun _ _ => L.mem_realSpan_top]; rfl
  obtain ⟨-, -, -, hPosAux, wd⟩ := E.pos
  refine fun k => dimBound_mono (hOrbit6 _ _ _ θ 𝒯 _ K G _ _ (e * (w + w)) w₀ (Δ * M ^ D.n ^ 2) _ t1 (fun k f a => by_contra fun n => ?_)
    (Set.image_subset_iff.2 fun f q => re _ (roundedWeight_le_scaled hThreeDvd) _ (roundedWeight_le_scaled hThreeDvd) (ex M M0 hThreeDvd) _ f (u q)) (by positivity) E₀.pos.2.2.2.1
    (fun y n => ?_) k) (weighted_sections_antitone (roundedWeight_le_scaled ⟨_, hM.trans (mul_comm _ _)⟩)) (fun x m => ⟨_, ⟨(A _ _ (L.compatible_of_admissible a)).2,
      ⟨(A _ _ (L.compatible_of_admissible a)).1, ?_⟩, fun W ⟨hWMem, le⟩ ge => ?_⟩, mem_orbit_self2 m⟩) (Nat.mul_le_mul_right _ ?_)
  · refine (E₀.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
      (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
    rw [t2]; exact Nat.lt_succ_self _
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z D 3 y = 0 => (E₀.exists_uniform_bound8 y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
    exact ⟨_, weighted_sections_antitone (roundedWeight_le_scaled hThreeDvd) (E₀.coordForm a), a0⟩
  · rintro _ ⟨β, g, x, n, rfl⟩
    obtain ⟨β₁, p, q, t⟩ := up β g
    refine (height_mul2 _).2 ⟨action_mem_domain2 g n.1, im _ (action_mem_domain2 g n.1), fun j => ?_⟩
    obtain ⟨ε, t1, t2⟩ := t j
    exact ⟨ε * β₁⁻¹, mul_mem t1 (inv_mem p), by rw [q, t2, (ws.subset n).2, arithmeticAction_mul_apply, arithmetic_action_inv_apply2]⟩
  · haveI : Countable (SquareMatrix D₁.n ℤ) := inferInstanceAs (Countable (Fin D₁.n → Fin D₁.n → ℤ))
    haveI : Countable (IntGL D₁.n) := Units.val_injective.countable
    obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := exists_mem_superset_of_countable_closed_cover hLower8 p2 b.model hWMem ((Set.to_countable {γ : Fin s → IntGL D₁.n | (∀ j, γ j ∈ D₁.level2 3) ∧
        ∃ y ∈ D.X, ∀ j, modularAction D₁ (castMap2 (γ j) * τ j) (reindexRat ι y) = reindexRat ι y}).image fun γ => orbitSet (D.level2 M)
          {y ∈ D.X | ∀ j, modularAction D₁ (castMap2 (γ j) * τ j) (reindexRat ι y) = reindexRat ι y}) (by
      rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
      obtain ⟨p, q⟩ := ignoreExtra quarterMin.2.2.1 (fun j => basisChange_mul (basisChange_of_mem_congruence (g j)) (I j)) n (im y n) e
      beta_reduce
      rw [← q]
      exact (A _ _ (L.compatible_of_admissible p)).1.1) fun y n => by
      obtain ⟨p, -, q⟩ := (height_mul2 y).1 (le n)
      choose γ g e using q
      have : ∀ j, modularAction D₁ (castMap2 (γ j)⁻¹ * τ j) (reindexRat ι y) = reindexRat ι y := fun j => by rw [action_mul4, e, actOn_intCast_eq_arithmeticAction, arithmetic_action_inv_apply2]
      exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, p, this⟩, rfl⟩, mem_orbit_self2 ⟨p, this⟩⟩
    obtain ⟨β, u, x', n, e'⟩ := sub (ge (mem_orbit_self2 (self_mem_slice a.1)))
    obtain ⟨β₁, p, q, t⟩ := up β u
    refine sub.trans ?_
    rintro _ ⟨β', u', y', n', rfl⟩
    refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, ws.superset ⟨action_mem_domain2 u n'.1, fun j => ?_⟩, by rw [arithmeticAction_mul_apply, arithmetic_action_inv_apply2]⟩
    obtain ⟨ε, t1, t2⟩ := t j
    have k : ∀ y, modularAction D₁ (castMap2 (γ j) * τ j) y = y → act2 (β₁ * γ j) (modularAction D₁ (τ j) y) = act2 β₁ y := fun y a => by
      rw [arithmeticAction_mul_apply, ← actOn_intCast_eq_arithmeticAction (γ j), ← action_mul4, a]
    rw [q, t2, eq_of_action_eq t1 (mul_mem p (g j)) (mapsTo2 (I j) (im _ n.1)) (by rw [← t2, k _ (n.2 j), ← q, ← e', h j]), k _ (n'.2 j)]
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = B + M₀ + 2 := ⟨_, rfl⟩
    have p : ∀ k, k + 1 ≤ Y ^ k := fun k => Nat.lt_pow_self (by omega)
    have q : X + N ≤ Y ^ c₁ := sz.trans (Nat.pow_le_pow_left (by omega) _)
    have hSixLeCube : 6 ≤ Y ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 3)
    have q' : w ≤ Y ^ ((c₁ + 3) * c₂) := by
      rw [pow_mul, pow_add]; exact le_trans (by omega) (wd.trans (Nat.pow_le_pow_left (by nlinarith) _))
    rw [t2, ← hY, pow_add, pow_add, pow_mul, pow_mul Y (_ + _), pow_add, pow_add, pow_mul Y c₁, hM, mul_right_comm 3]
    refine Nat.mul_le_mul (Nat.mul_le_mul (by linarith [p Δ]) (Nat.pow_le_pow_left (Nat.mul_le_mul ?_
      (Nat.pow_le_pow_left (by omega) _)) _)) (Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul (p _) q')) _)
    · rw [pow_succ]; exact Nat.mul_le_mul (p 2) (by omega)
    · nlinarith [Nat.mul_le_mul_right ((w + w) * w₀) (en.trans n₁)]
end PureShimura2.GeometricPointStabilizers.PullbackFixedSpaces
