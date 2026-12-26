/- Reading edition
Derives separable minimal polynomials for expansion coordinates and for base and commuting
elements, combining group, reduction, symmetry, pigeonhole and infinite-lift inputs.
-/

import P.PureShimura.U.UltrametricMatrixEntryBounds
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.S.SmallElementAndPigeonholeSteps
import P.PureShimura.N.NonsemisimpleInfiniteLiftChains
import P.PureShimura.G.GaloisTorusReductionAssembly
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2
open IsNilpotent (exp)
section
variable {n : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F] {r s : ℝ} {A B : SquareMatrix n F}
end
section
variable {p n : ℕ}
variable {D : Datum2} [Fact p.Prime]
end
theorem expansion_coordinates_separable_proof (grp : GroupStructureAndHeckeTori) (inner_frame_apply_eq_matrix_sum : AuxiliaryGeneratorsAreAutomorphisms) (red : IsogenyRelationAxioms) (rat : ExpansionTermSymmetries) (mem_ideal_of_weightedHomogeneous : PigeonholeCommutingTranslates) : ExpansionCoordinatesSeparable := fun D C g selectionMatrix => by
  obtain ⟨c1, h1, grp⟩ := grp D C g selectionMatrix
  obtain ⟨c2, -, inner_frame_apply_eq_matrix_sum⟩ := inner_frame_apply_eq_matrix_sum D C g selectionMatrix
  obtain ⟨finiteness_branch_of_auxiliary_results, -, red⟩ := red D C g selectionMatrix
  obtain ⟨slotLabels, -, rat⟩ := rat D C g selectionMatrix
  obtain ⟨widthFactor, -, mem_ideal_of_weightedHomogeneous⟩ := mem_ideal_of_weightedHomogeneous D C g selectionMatrix
  refine ⟨c1 + c2 + finiteness_branch_of_auxiliary_results + slotLabels + widthFactor + 3, by omega, fun p _ e eg hc P b γ bs q => by_contra fun exists_bezout_on_zero_locus => ?_⟩
  obtain ⟨-, sub, -, -, tau⟩ := grp p e eg (by omega)
  replace inner_frame_apply_eq_matrix_sum := fun a h => isAutomorphism_component ((inner_frame_apply_eq_matrix_sum p e eg (by omega)).2 a h).1 q
  have hStep16 : 3 < p := by omega
  have hBaseSpec8 := bs.2.2.2.1
  have u : (killingMatrix2 D.L ℚ).det ≠ 0 := L.killing_det_ne_zero D.mem
  obtain ⟨s, z, h, hFirstCond, hSum, hCoordGrading, e1, hChartCond, hStepCond, hCubic, hEstimate, -⟩ := exists_jacobson_morozov_decomposition u (inner_frame_apply_eq_matrix_sum γ hBaseSpec8.1)
  obtain ⟨τ, hTauMem, hTauCond, hTauAux⟩ := tau q h hFirstCond
  obtain ⟨hTauData, hRateAux⟩ := K.gen_mul_inv_and_inv_mem hStep16 (sub hTauMem)
  have hTauPowMulInvPow : ∀ j : ℕ, τ ^ j * τ⁻¹ ^ j = 1 := fun j => by
    rw [← (show Commute τ τ⁻¹ from hTauData.trans (mul_eq_one_comm.1 hTauData).symm).mul_pow, hTauData, one_pow]
  have hGammaPowMulInvPow : ∀ j : ℕ, γ ^ j * γ⁻¹ ^ j = 1 := fun j => by
    rw [← (show Commute γ γ⁻¹ from (K.gen_mul_inv hStep16 hBaseSpec8.1).trans (K.gen_inv_mul hStep16 hBaseSpec8.1).symm).mul_pow, K.gen_mul_inv hStep16 hBaseSpec8.1, one_pow]
  obtain ⟨l, hLNeZero, l1, hTauEigenvector⟩ : ∃ l : ℚ_[q.1.1], l ≠ 0 ∧ ‖l‖ < 1 ∧ localMatrixProj q τ *ᵥ z = l • z := by
    have h0 : (q.1.1 : ℚ_[q.1.1]) ≠ 0 := Nat.cast_ne_zero.2 q.1.2.ne_zero
    exact ⟨_, zpow_ne_zero _ h0, (norm_zpow _ _).trans_lt (zpow_lt_one₀ (norm_pos_iff.2 h0) Padic.norm_p_lt_one (by omega)),
      hTauAux z 2 (by exact_mod_cast hSum)⟩
  have hTauPowEigenvector : ∀ j : ℕ, localMatrixProj q (τ ^ j) *ᵥ z = l ^ j • z := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, map_mul, ← mulVec_mulVec, hTauEigenvector, mulVec_smul, ih, smul_smul, pow_succ']
  have hTauCommute : Commute (localMatrixProj q τ) s := matrix_eq_of_eq_on_eigenvectors hFirstCond fun i x a => by
    have : ad D.L _ h *ᵥ s *ᵥ x = (i : ℚ_[q.1.1]) • s *ᵥ x := by rw [mulVec_mulVec, ← hChartCond.eq, ← mulVec_mulVec, a, mulVec_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, show localMatrixProj q τ *ᵥ x = _ from hTauAux x i a, show localMatrixProj q τ *ᵥ s *ᵥ x = _ from hTauAux _ i this,
      mulVec_smul]
  have hExpMulExp : ∀ t t' : ℚ_[q.1.1], exp (t • ad D.L _ z) * exp (t' • ad D.L _ z) = exp ((t + t') • ad D.L _ z) := fun t t' => by
    rw [add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl _).smul_left t).smul_right t') (hCoordGrading.smul t) (hCoordGrading.smul t')]
  have hGammaPowDecomp : ∀ k : ℕ, localMatrixProj q (γ ^ k) = s ^ k * exp ((k : ℚ_[q.1.1]) • ad D.L _ z) := fun k => by
    rw [map_pow, e1, (FiniteGrowthAlgebra.evalSup.commute_exp hStepCond).mul_pow]
    congr 1
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, ← hExpMulExp, one_smul]
  have hConjugateGammaPow : ∀ j k : ℕ, localMatrixProj q (τ ^ j * γ ^ k * τ⁻¹ ^ j) = localMatrixProj q (γ ^ k) * exp ((k * l ^ j - k) • ad D.L _ z) := fun j k => by
    have : localMatrixProj q (τ ^ j) * exp ((k : ℚ_[q.1.1]) • ad D.L _ z) = exp ((k * l ^ j) • ad D.L _ z) * localMatrixProj q (τ ^ j) :=
      UnipotentWeightBounds.mul_exp_eq_exp_mul_of_intertwines (by rw [Matrix.mul_smul, (inner_frame_apply_eq_matrix_sum _ (pow_mem_auxiliarySet (sub hTauMem) j)).2, hTauPowEigenvector, L.ad_smul, mul_smul, Matrix.smul_mul (k : ℚ_[q.1.1])])
        (hCoordGrading.smul _) (hCoordGrading.smul _)
    rw [map_mul, map_mul, hGammaPowDecomp, ← Matrix.mul_assoc, show localMatrixProj q (τ ^ j) * s ^ k = s ^ k * localMatrixProj q (τ ^ j) from
      map_pow (localMatrixProj q) τ j ▸ (hTauCommute.pow_pow j k).eq, Matrix.mul_assoc (s ^ k), this, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, hTauPowMulInvPow,
      map_one, Matrix.mul_one, Matrix.mul_assoc, hExpMulExp, add_sub_cancel]
  obtain ⟨r, hRPos, hr⟩ := exists_bound_exp_nilpotent hCoordGrading
  obtain ⟨m, hm⟩ := small q.1.1 r
  have down2 : ∀ j k : ℕ, hasDenominatorBound (q.1.1 ^ m) (τ ^ j * γ ^ k * τ⁻¹ ^ j) := fun j k => by
    have e2 : τ ^ j * γ ^ k * τ⁻¹ ^ j * (τ ^ j * γ⁻¹ ^ k * τ⁻¹ ^ j) = 1 :=
      (map_mul (powAct (hTauPowMulInvPow j) (mul_eq_one_comm.1 (hTauPowMulInvPow j))) _ _).symm.trans (by rw [hGammaPowMulInvPow, map_one])
    refine boundedDenominator_of_scaled_entries (pow_pos q.1.2.pos m) e2 fun q' => ?_
    have hLeftPow := componentBounded_iff_entrywiseBounded.1 ((entry_bound_one_of_mem_levelSet hBaseSpec8 q').1.pow k)
    have hRightPow := componentBounded_iff_entrywiseBounded.1 ((entry_bound_one_of_mem_levelSet hBaseSpec8 q').2.pow k)
    by_cases a : q' = q
    · subst a
      have t1 : ‖(k * l ^ j - k : ℚ_[q'.1.1])‖ ≤ 1 := (norm_sub_le_max6 _ _).trans (max_le
        ((norm_mul _ _).trans_le (mul_le_one₀ (norm_natCast_le_one5 _ k) (norm_nonneg _) ((norm_pow _ _).trans_le
          (pow_le_one₀ (norm_nonneg _) l1.le)))) (norm_natCast_le_one5 _ k))
      have hMappedEq := congrArg (localMatrixProj q') e2
      rw [map_mul, map_one, hConjugateGammaPow] at hMappedEq
      rw [hConjugateGammaPow, ← left_inv_eq_right_inv (b := exp (-(k * l ^ j - k) • ad D.L _ z) * localMatrixProj q' (γ⁻¹ ^ k)) (by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (localMatrixProj q' _), ← map_mul, mul_eq_one_comm.1 (hGammaPowMulInvPow k), map_one, Matrix.one_mul, hExpMulExp,
          neg_add_cancel, zero_smul, IsNilpotent.exp_zero]) hMappedEq]
      exact ⟨fun a b => ((hLeftPow.mul (hr _ t1) one_pos.le hRPos).smul _ a b).trans (by rwa [one_mul]),
        fun a b => (((hr _ ((norm_neg _).trans_le t1)).mul hRightPow hRPos one_pos.le).smul _ a b).trans (by rwa [mul_one])⟩
    · have t1 : localMatrixProj q' τ = 1 := hTauCond q' a
      have t2 : localMatrixProj q' τ⁻¹ = 1 := by rw [← Matrix.one_mul (localMatrixProj q' _), ← t1, ← map_mul, hTauData, map_one, t1]
      simp only [map_mul, map_pow (localMatrixProj q') τ, map_pow (localMatrixProj q') τ⁻¹, t1, t2, one_pow, Matrix.one_mul, Matrix.mul_one]
      exact ⟨entrywiseBounded_one_natCast_smul hLeftPow _, entrywiseBounded_one_natCast_smul hRightPow _⟩
  obtain ⟨B, mem_ideal_of_weightedHomogeneous⟩ := mem_ideal_of_weightedHomogeneous p e eg (by omega) (q.1.1 ^ m) 3 1
  obtain ⟨i, -, j, -, ne, κ, hKappaMem5, hKappaLeft, hKappaRight2, -⟩ := mem_ideal_of_weightedHomogeneous γ 1 ℕ (Finset.range (B + 1)) (fun _ => P) (fun j => τ⁻¹ ^ j)
    ⟨three_pos, dvd_rfl, K.finiteness_branch_of_auxiliary_results hStep16⟩ (by simp) (K.mem_gen_of_mem_closure K.one_mem6) fun i _ => ⟨(rat p e eg (by omega) P b γ bs).1,
      by rw [mulRight_one]; exact ((red p e eg (by omega)).1 P bs.bounded_descent_of_flatness).1, pow_mem_auxiliarySet hRateAux i, fun k => by rw [inv_eq_left_inv (hTauPowMulInvPow i)]; exact down2 i k,
      by rw [inv_eq_left_inv (hTauPowMulInvPow i), Matrix.mul_one, hTauPowMulInvPow]; exact bounded_of_mem_levelSet_three hStep16 K.one_mem_levelSet⟩
  have f := congrArg (fun x => ‖localMatrixProj q (τ ^ i) *ᵥ x‖) (mulVec_eq_self_of_commute_ad u (inner_frame_apply_eq_matrix_sum _ (sub hKappaLeft)) (hEstimate _ (Commute.map hKappaRight2 (localMatrixProj q))))
  simp only [inv_eq_left_inv (hTauPowMulInvPow j)] at f
  rw [mulVec_mulVec, ← map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTauPowMulInvPow, Matrix.one_mul, map_mul, ← mulVec_mulVec,
    centralizerAlgebra.first_joint_of_inputs (componentBounded_iff_entrywiseBounded.1 (entry_bound_one_of_mem_levelSet hKappaMem5 q).1) (componentBounded_iff_entrywiseBounded.1 (entry_bound_one_of_mem_levelSet hKappaMem5 q).2) (by rw [← map_mul, K.gen_inv_mul hStep16 hKappaMem5.1, map_one]), hTauPowEigenvector, hTauPowEigenvector, norm_smul,
    norm_smul, norm_pow, norm_pow] at f
  exact ne (pow_right_injective₀ (norm_pos_iff.2 hLNeZero) l1.ne (mul_right_cancel₀ (norm_ne_zero_iff.2 (mt hCubic exists_bezout_on_zero_locus)) f)).symm
section
variable {p : ℕ} {e : Loc p} {b h : SquareMatrix e.s.N e.K}
end
theorem expansion_base_separable_proof (para : InfiniteInequivalentLifts) (hBaseFact : AuxiliaryFamilyExists) (grp : GroupStructureAndHeckeTori) (red : IsogenyRelationAxioms) (formRelation_main_properties : FormalNeighborRelationAxioms) (galoisConjugation_of_inputs : FrobeniusTransportCompatible) (rat : ExpansionTermSymmetries) (mem_ideal_of_weightedHomogeneous : PigeonholeIsogenyCollision) : ExpansionBaseSeparable :=
    fun D C g selectionMatrix => by
  obtain ⟨c0, -, para⟩ := para g.toTaggedSlotIndex
  obtain ⟨c1, -, grp⟩ := grp D C g selectionMatrix
  obtain ⟨c2, -, red⟩ := red D C g selectionMatrix
  obtain ⟨finiteness_branch_of_auxiliary_results, -, formRelation_main_properties⟩ := formRelation_main_properties D C g selectionMatrix
  obtain ⟨slotLabels, -, galoisConjugation_of_inputs⟩ := galoisConjugation_of_inputs D C g selectionMatrix
  obtain ⟨widthFactor, -, rat⟩ := rat D C g selectionMatrix
  obtain ⟨translateBound, -, mem_ideal_of_weightedHomogeneous⟩ := mem_ideal_of_weightedHomogeneous D C g selectionMatrix
  obtain ⟨boxBound, -, hBaseFact⟩ := hBaseFact D C g selectionMatrix
  refine ⟨c0 + c1 + c2 + finiteness_branch_of_auxiliary_results + slotLabels + widthFactor + translateBound + boxBound + 3, by omega, fun p _ e eg hc P b γ bs => ?_⟩
  obtain ⟨gp, sub, down2, -⟩ := grp p e eg (by omega)
  have gi := gp _ (.inl (.inr rfl))
  obtain ⟨-, r2, -⟩ := red p e eg (by omega)
  obtain ⟨n1, hRelationAux⟩ := formRelation_main_properties p e eg (by omega)
  obtain ⟨Y, hBaseFact⟩ := hBaseFact p e eg (by omega)
  replace rat := (rat p e eg (by omega) P b γ bs).2.1
  replace galoisConjugation_of_inputs := galoisConjugation_of_inputs p e eg (by omega) 1
  rw [pow_one, pow_one] at galoisConjugation_of_inputs
  obtain ⟨-, ⟨h₀, -, -, -, m0⟩, σb, hBaseSpec8, powAct, wn⟩ := bs
  have hStep16 : 3 < p := by omega
  have σ := e.hH.1
  have hγ := mem_good_of_mem_levelSet (e := e) hBaseSpec8
  have hRelationSymm : ∀ {P Q : CoordinateFamily e}, FormAlgebra P Q → FormAlgebra Q P := fun a => (n1 _ _ a).1
  have tr : ∀ {P Q T : CoordinateFamily e}, FormAlgebra P Q → FormAlgebra Q T → FormAlgebra P T := fun a b => (n1 _ _ a).2.1 _ (.inl b)
  have hk : ∀ {P Q : CoordinateFamily e} {η}, η ∈ e.hImageMem4 → FormAlgebra P Q → FormAlgebra (P.rightMulA η) (Q.rightMulA η) := fun m a => (n1 _ _ a).2.2.1 _ m
  have fr : ∀ {P Q : CoordinateFamily e} g, FormAlgebra P Q → FormAlgebra (P.survives g) (Q.survives g) := fun g a => (n1 _ _ a).2.2.2.1 g
  suffices ∀ η j, HasLocalProductExpansion P η j → η * γ = γ * η → ∀ x, x = b ∨ x = j → tripleNormLimit x from
    ⟨this 1 1 ⟨gi.1, one_mem _, by rw [mulRight_one, mulLeft_one2]; exact (hRelationAux _ _ _ m0).1⟩ (by simp) b (.inl rfl),
      fun η j pp => this η j pp.1 pp.2.1 j (.inr rfl)⟩
  intro η j s k x hx
  obtain ⟨hRatCond, hRatAux, hJCommuteB, -⟩ := (rat η j s).2 k
  have hCommuteX : ∀ g, Commute g b → Commute g j → Commute g x := fun g a a' => hx.elim (· ▸ a) (· ▸ a')
  have hBCommuteX := hCommuteX b (.refl b) hJCommuteB.symm
  by_contra exists_bezout_on_zero_locus
  obtain ⟨h, hh⟩ := para p e.toLoc (congrArg DominatesLogIterates.toTaggedSlotIndex eg) (by omega) x b j (hx.elim (· ▸ (mem_full_and_reduction_of_factorization wn).1) (· ▸ s.2.1))
    (hx.elim (· ▸ σb) (· ▸ hRatAux)) σb hRatAux hBCommuteX (hCommuteX j hJCommuteB (.refl j)) (mem_full_and_reduction_of_factorization wn).2 hRatCond exists_bezout_on_zero_locus
  choose N hN using fun i => exists_sizeAtMost (h₀⁻¹ * h i)
  choose Q y using fun i => hBaseFact.ex (N i) P h₀ b (h i) m0 (hh i).2.1 (hN i)
  choose h' hqMem3 s1 using fun i => hBaseFact.mk' _ _ _ _ _ _ m0 (y i)
  choose Q' countable_algebraicClosure_rat using fun i => (hqMem3 i).2.elim fun _ a => a.elim fun _ a => (galoisConjugation_of_inputs (Q i)).1 _ _ _ a.1
  have fx : ∀ i, FormAlgebra (Q' i) ((Q i).rightMulA γ) := fun i => hBaseFact.uniq _ _ _ _ _ _ _ (hBaseFact.powAct _ _ _ _ _ _ (y i) powAct (countable_algebraicClosure_rat i))
    (hBaseFact.hk _ _ _ _ γ hγ (y i)) (hk hγ (hRelationAux _ _ _ m0).1) ⟨1, one_mem _, by rw [(hh i).1, Matrix.mul_one]⟩
  have st : ∀ i, FormAlgebra ((Q i).rightMulA η) ((Q i).survives j) := fun i => hBaseFact.uniq _ _ _ _ _ _ _ (hBaseFact.hk _ _ _ _ η s.1 (y i))
    (hBaseFact.fr _ _ _ _ j s.2.1 (y i)) s.2.2 (hh i).2.2.1
  have hQGamma : ∀ i, slashAction2 (Q i) γ := fun i => by
    obtain ⟨_, _, _, _, -, -, -, y', u, u', E, m, l, q⟩ := countable_algebraicClosure_rat i
    exact ⟨hBaseSpec8.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 ((r2 _ _).2 (fx i).1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  obtain ⟨M, hM⟩ := (down2 η (sub s.1)).1
  obtain ⟨i, -, i', -, ne, κ, -, hKappaMem5, hKappaLeft2, hKappaRight, hProductBound⟩ := mem_ideal_of_weightedHomogeneous p e eg (by omega) 3 M γ η ℕ (Finset.range ((3 * M * p) ^ translateBound + 1)) Q
    (fun _ => 1) ⟨three_pos, dvd_rfl, K.finiteness_branch_of_auxiliary_results hStep16⟩ (by simp) (sub s.1) fun i _ => ⟨hQGamma i, ((r2 _ _).2 ((st i).1.eventual_base_mem (Q i).E)).1,
      sub gi.1, by rw [inv_one, Matrix.one_mul, Matrix.mul_one]; exact bounded_of_mem_levelSet_three hStep16 hBaseSpec8,
      by rwa [inv_one, Matrix.one_mul, Matrix.mul_one]⟩
  generalize 1 * κ * (1 : SquareMatrix D.n (HasBoundedProjectiveCoords p))⁻¹ = κ at hKappaMem5 hKappaLeft2 hKappaRight hProductBound
  have ex : ∀ a ∈ e.hImageMem4, IntegralChangeOfBasis ((Q i).rightMulA a) (Q i') → ∃! g, g ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ ∧ FormAlgebra ((Q i).rightMulA a) ((Q i').survives g) := fun a m r =>
    let ⟨_, m', _⟩ := (hRelationAux _ _ _ (hqMem3 i)).2.2.1 a m
    ((hRelationAux _ _ _ m').2.2.2.2.1 _ _ _ (hqMem3 i')).2 r
  obtain ⟨g, ⟨g1, g2⟩, hGRelation⟩ := ex κ hKappaMem5 hProductBound
  obtain ⟨h3, hKappaMem, hKappaRelation⟩ := (hRelationAux _ _ _ (hqMem3 i)).2.2.1 κ hKappaMem5
  obtain ⟨e1, hGCommuteJ⟩ := ((hRelationAux _ _ _ hKappaMem).2.2.2.2.1 _ _ _ ((hRelationAux _ _ _ (hqMem3 i')).2.2.2.1 g g1)).1 g2
  have hGFixed : g.map e.σ = g := by
    have a := (((galoisConjugation_of_inputs _).2 _ (((galoisConjugation_of_inputs _).2 _ (countable_algebraicClosure_rat i)).2.1 κ hKappaMem5)).1 _ _ (((galoisConjugation_of_inputs _).2 _ (countable_algebraicClosure_rat i')).2.2.1 g)).2.2 g2
    have a' := hk (gi.2 _ hγ).2.1 (tr (tr (hRelationSymm (hk hKappaMem5 (fx i))) a) (fr _ (fx i')))
    rw [mulRight_mulRight, mulRight_mulRight, ← Matrix.mul_assoc, ← hKappaLeft2, Matrix.mul_assoc, K.gen_mul_inv hStep16 hBaseSpec8.1, Matrix.mul_one,
      show (((Q i').rightMulA γ).survives _).rightMulA γ⁻¹ = (((Q i').rightMulA γ).rightMulA γ⁻¹).survives _ from rfl, mulRight_mulRight, K.gen_mul_inv hStep16 hBaseSpec8.1, mulRight_one] at a'
    exact hGRelation _ ⟨map_mem_group2 two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) g1, a'⟩
  have gj : Commute g j := by
    have a := tr (hk s.1 g2) (fr g (st i'))
    have a' := tr (hk hKappaMem5 (st i)) (fr j g2)
    rw [mulRight_mulRight, mulLeft_mulLeft] at a a'
    rw [← hKappaRight] at a'
    exact (ex _ ((gi.2 _ hKappaMem5).2.2 _ s.1) (a.1.eventual_base_mem (Q i').E)).unique ⟨mul_mem g1 s.2.1, a⟩ ⟨mul_mem s.2.1 g1, a'⟩
  have hGCommuteX := hCommuteX g (((congrArg (· * g) e1).trans (by rw [hGFixed, Matrix.mul_assoc, (inv_mem_and_mul_inv σ g1).2.2, Matrix.mul_one])).symm) gj
  have bN := fun N => pow_mem (mem_full_and_reduction_of_factorization wn).1 N
  have hInvPowRelation := ((((s1 i).trans hKappaRelation).trans hGCommuteJ).trans ((s1 i').symm.left g)).left (b ^ N i)⁻¹
  rw [twistedIterate_eq_pow_mul σb (hh i).1, twistedIterate_eq_pow_mul σb (hh i').1, ← Matrix.mul_assoc, (inv_mem_and_mul_inv σ (bN _)).2.2, Matrix.one_mul, ← Matrix.mul_assoc g,
    ← Matrix.mul_assoc] at hInvPowRelation
  have t1 := mul_mem (inv_mem_and_mul_inv σ (bN (N i))).1 (mul_mem g1 (bN (N i')))
  have t2 : ((b ^ N i)⁻¹ * (g * b ^ N i')).map e.σ = (b ^ N i)⁻¹ * (g * b ^ N i') := by
    rw [Matrix.map_mul, Matrix.map_mul, hGFixed, map_pow_of_sigma_fixed σb, map_inv_of_sigma_fixed (isUnit_of_mem_group σ (bN _)) (map_pow_of_sigma_fixed σb _)]
  have hMulCommute := (commute_inv_of_isUnit (isUnit_of_mem_group σ (bN (N i))) (hBCommuteX.pow_left _)).mul_left (hGCommuteX.mul_left (hBCommuteX.pow_left (N i')))
  rcases ne.lt_or_gt with lt | lt
  · exact (hh i).2.2.2 i' lt _ t1 t2 hMulCommute hInvPowRelation
  · have := (hInvPowRelation.left ((b ^ N i)⁻¹ * (g * b ^ N i'))⁻¹).symm
    rw [← Matrix.mul_assoc, (inv_mem_and_mul_inv σ t1).2.2, Matrix.one_mul] at this
    exact (hh i').2.2.2 i lt _ (inv_mem_and_mul_inv σ t1).1 (map_inv_of_sigma_fixed (isUnit_of_mem_group σ t1) t2) (commute_inv_of_isUnit (isUnit_of_mem_group σ t1) hMulCommute) this
end PureShimura2.LatticeModel
