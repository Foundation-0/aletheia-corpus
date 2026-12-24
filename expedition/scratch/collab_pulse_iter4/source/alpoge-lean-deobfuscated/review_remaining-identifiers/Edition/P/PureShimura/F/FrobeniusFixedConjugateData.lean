/- Reading edition
Collects monotonic power bounds and shows that Frobenius-fixed points with coordinates in
a rationally approximable field yield conjugated frame data with preserved
lower-triangular expansion properties.
-/

import P.PureShimura.M.MatrixPowersAndConductorBounds
import P.PureShimura.S.SlashActionAndCosetFiniteness

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.Db
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.Witness PureShimura2.LatticeModel.TriBits PureShimura2.LatticeModel.K Filter
open PureShimura2.LatticeModel.A hiding coe_add_le_add2
section
variable {T x y : ℝ} {a b c : ℕ} (h : 2 ≤ T)
theorem HasBoundedDenominator2.le {z : ℂ} (u : HasBoundedDenominator2 x z) (l : x ≤ y) : HasBoundedDenominator2 y z := let ⟨d, a, b, c⟩ := u
  ⟨d, a, ⟨b.1, fun σ => (b.2 σ).trans (Real.exp_le_exp.2 l)⟩, c.1, fun σ => (c.2 σ).trans (Real.exp_le_exp.2 l)⟩
theorem pow_le_pow_mul2 (x0 : 0 ≤ x) (u : x ≤ T ^ a) : x ^ b ≤ T ^ (a * b) := pow_mul T a b ▸ pow_le_pow_left₀ x0 u b
include h
theorem le_pow_of_le_pow_of_exp_le (u : x ≤ T ^ a) (l : a ≤ b) : x ≤ T ^ b := u.trans (pow_le_pow_right₀ (by linarith) l)
theorem add_le_pow_succ2 (u : x ≤ T ^ a) (v : y ≤ T ^ a) : x + y ≤ T ^ (a + 1) := by
  have : 0 ≤ T ^ a := by positivity
  rw [pow_succ]
  nlinarith
theorem nat_mul_le_pow_add (x0 : 0 ≤ x) (u : x ≤ T ^ a) : c * x ≤ T ^ (c + a) := pow_add T c a ▸ mul_le_mul
  ((show (c : ℝ) ≤ 2 ^ c by exact_mod_cast c.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le h c)) u x0 (by positivity)
end
theorem growthSubring_mono {n l : ℕ} {H : Transfer4.WeightedLieData n l} {R : Type} [CommRing R] {Λ} {A A' : Subring R} (h : A ≤ A') : FiniteGrowthAlgebra.G H Λ A ≤ FiniteGrowthAlgebra.G H Λ A' :=
  sup_le (FiniteGrowthAlgebra.add_bound_le_pow fun ν _ a b => FiniteGrowthAlgebra.T_le_G (FiniteGrowthAlgebra.torusElt_mem_T ν (h a) (h b))) (FiniteGrowthAlgebra.unipotentSubmonoid_le fun _ a b _ c => FiniteGrowthAlgebra.rootElt_mem_G a b (h c))
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D C p}

theorem frobenius_fixed_conjugate_data (E : StructuralHypotheses e) (powAct : ∀ P P' Q' : CoordinateFamily e, HasBoundedDuplicationModel e.v.σ P P' → (HasBoundedDuplicationModel e.v.σ P Q' → LatticeModel.Eq P' Q') ∧
      ∀ g, HasBoundedDuplicationModel e.v.σ (P.survives g) (P'.survives (g.map e.σ))) (fr : ∀ (P : CoordinateFamily e) h b, CombinedMaskIndex P h b → ∀ g ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤,
      CombinedMaskIndex (P.survives g) (g * h) (g * b * (g.map e.σ)⁻¹)) {g} (m : g ∈ e.𝒢) {x y F} (o : g.On2 x y F) (k : H.ComplexSubfield)
    (hk : ∀ z ∈ k, e.v.σ z = z ∧ ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (z - q) < ε) (hx : ∀ r, x r ∈ e.w.V.toSubring ⊓ k.toSubring) {q}
    (cartanForm_map_one : q ∈ FiniteGrowthAlgebra.G e.H ⊤ (e.w.V.toSubring ⊓ k.toSubring)) (complement_mul_add : isWeightTriangular e.H e.μ q) : SourceHypotheses.Good C e.v y ∧
      ∀ (P : CoordinateFamily e) b γ, P.y = y → ExpansionTermIndex P b γ → ∃ b', ExpansionTermIndex (⟨y, 1, q * F⟩ : CoordinateFamily e) b' γ := by
  obtain ⟨X, -, f, -⟩ := g.fr x y F o
  let restrictHom : g.R →+* e.w.V := x.codRestrict _ fun r => (hx r).1
  constructor
  · have le : ∀ j, e.v.ν (C.θ 3 y j) ≤ e.v.ν (C.θ 3 y g.i) := fun j => by
      rw [← f j, map_mul]; exact mul_le_of_le_one_left (e.v.ν.nonneg _) (valuation_le_one4 (restrictHom _))
    obtain ⟨n0, i, n1⟩ := Q.pos_valuation (C := C) e.v X
    have hRankEq := (n1.trans_le (le i)).antisymm (Q.theta_val_le_max e.v y g.i)
    obtain ⟨T, t1, t2⟩ := g.ratIndicator
    refine ⟨X, ⟨T, t1, (map_prod _ _ _).trans (Finset.prod_eq_pow_card fun j m => ?_)⟩, fun i j => (hk _ ?_).2⟩
    · rw [← f j, map_mul, hRankEq, show e.v.ν (x (g.f j)) = 1 from (valuation_le_one4 (restrictHom _)).antisymm ((map_one e.v.ν).ge.trans
        (dvd_iff_valuation_le4.1 (((t2 j m).map restrictHom).dvd (a := 1)))), one_mul]
    · rw [← f i, ← f j, mul_div_mul_right _ _ (e.v.ν.pos_iff.1 (hRankEq ▸ n0))]
      exact div_mem (hx _).2 (hx _).2
  rintro ⟨y, a, hyaSpec⟩ b γ rfl ⟨rfl, ⟨h, -, -, -, mk⟩, hStepCond, hGammaAux, c1, -⟩
  obtain ⟨c, G, z, exists_periodGraph⟩ := E.exists_periodGraph mk
  obtain ⟨a, hAMem14, j, x', xj, -, den, on⟩ := e.approxData.hGlb g m restrictHom y F o
  have o' := (on x' y F).2 (xj ▸ o)
  obtain ⟨κ, rfl⟩ : ∃ κ : SquareMatrix e.s.N ℂ, hyaSpec = κ * F := by
    obtain ⟨y₀, a₀, F₀, ⟨d, cd, α, u, rfl, t2, hEstimate13⟩, hYZeroSpec, hAZeroSpec⟩ := chartPoint_exists_witness exists_periodGraph.2.1
    obtain ⟨δ, g, rfl⟩ := exists_congruence_of_height u cd three_pos (finiteness_branch_of_auxiliary_results E.monic_relation_bound) (mul_one (auxWidth p α) ▸ (show a₀ = _ from t2) ▸ hYZeroSpec)
    obtain ⟨κ, -, w⟩ := e.approxData.inner_frame_apply_eq_matrix_sum 3 3 a hAMem14 c exists_periodGraph.2.1.1 _ _ _ _ _ _ o' (chart_of_action g (mulVec_castInt_eq δ y ▸ hAZeroSpec))
    exact ⟨complexMatrixEmbedding e h * κ, by rw [Matrix.mul_assoc, ← w]; exact hEstimate13.symm.trans (Matrix.mul_assoc _ _ _)⟩
  have hSepAll : ∀ κ, ∀ b ∈ levelCongruenceSet D p 3, FieldInequalityAt (⟨y, b, κ * F⟩ : CoordinateFamily e) a x' κ := fun _ _ k => heightBound_of_chart hAMem14 eq_refl2 k o'
  have fx : ∀ r, (x' r : ℂ) = e.v.σ (x' r) := fun r => (sub_eq_zero.1 (e.v.ν.nonpos_iff.1 (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (weight_polynomial_matrix_bound (e := e.toLoc))) fun n => by
      induction n generalizing r with
      | zero => exact valuation_le_one4 (e := e.toLoc) (⟨_, (e.hMemIff14 _).2 ((e.v.fr _).1.trans_le (valuation_le_one4 (x' r)))⟩ - x' r)
      | succ n ih =>
        obtain ⟨r₀, w, hw⟩ := den r
        have : (x' r : ℂ) = p * x' w + x r₀ := by
          rw [eq_add_of_sub_eq hw, map_add, map_mul, map_natCast, show x' (j r₀) = _ from DFunLike.congr_fun xj r₀]; rfl
        rw [this, map_add, map_mul, map_natCast, (hk _ (hx _).2).1, add_sub_add_right_eq_sub, ← mul_sub, map_mul, e.v.hp.2, pow_succ']
        exact mul_le_mul_of_nonneg_left (ih w) (by positivity)))).symm
  have hGammaApp := levelSet_mul_mem one_mem_levelSet hGammaAux
  have hKappaFixed : κ = κ.map e.v.σ := by
    obtain ⟨-, -, -, -, -, -, -, y', u, u', F', mk, li, w⟩ := id c1
    obtain ⟨F'', w'⟩ := exists_eq_of_related_left (P := (⟨y, 1 * γ, κ.map e.v.σ * F⟩ : CoordinateFamily e)) (related_of_eq w :)
    exact (E.eq_of_heightBound (eq_of_heightBound (hSepAll κ _ hGammaApp) ((powAct _ _ _ c1).1 ⟨a, x', x', κ, hSepAll κ 1 one_mem_levelSet, hSepAll _ _ hGammaApp, fx, y', u, u', F'', mk, li, w'⟩))
      (hSepAll _ _ hGammaApp) ResiduallyEqual.refl2).2
  obtain ⟨w, i, G', rfl, -, hGSpec⟩ := E.exists_chart_after_hecke_twist exists_periodGraph one_mem_admissibleSet (by rw [hkBound5]; exact hSepAll κ 1 one_mem_levelSet)
  rw [hkBound5] at hGSpec
  generalize h * netParams e i = h' at hGSpec
  obtain rfl := (E.eq_of_heightBound (hSepAll κ 1 one_mem_levelSet) hGSpec.2.1 ResiduallyEqual.refl2).2
  have hσ : frobeniusMatrixMap e h' = h' := injective12 ((Matrix.ext fun i j => e.hK.1 _).trans hKappaFixed.symm)
  obtain ⟨_, hSurj, hNatMem⟩ := E.G
  obtain ⟨t, ht⟩ := (hSurj.two (map_natCast e.ι _ ▸ hNatMem.map e.ι)).exists_right_inv
  replace ht : 2 * t.1 = 1 := congrArg Subtype.val ht
  have h2 : IsUnit (2 : ↥(e.w.V.toSubring ⊓ k.toSubring)) := .of_mul_eq_one ⟨t, t.2,
    eq_inv_of_mul_eq_one_right ht ▸ (inv_mem (ofNat_mem k 2) : 2⁻¹ ∈ k)⟩ (Subtype.ext ht)
  obtain ⟨q, q0, rfl⟩ := (FiniteGrowthAlgebra.exists_unit_preimage_of_mem_G _ h2 ⊤).ge cartanForm_map_one
  obtain ⟨q', theta_structure_properties, hQEq10⟩ : ∃ q' ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring e.W), (Subring.subtype _).mapMatrix q = complexMatrixEmbedding e (netParams e q') :=
    ⟨_, FiniteGrowthAlgebra.map_mem_group (((e.w.V.toSubring ⊓ k.toSubring).subtype.codRestrict e.K fun z => (e.hK.2 _).2 fun ε p => ((hk _ z.2.2).2 ε p).elim fun r u =>
      ⟨r, SubfieldClass.ratCast_mem _ r, u⟩).codRestrict e.W fun z => z.2.1) h2 q0, rfl⟩
  have hFixed23 : frobeniusMatrixMap e (netParams e q') = netParams e q' := injective12 (Matrix.ext fun i j => (e.hK.1 _).trans (by
    have := (hk _ (q i j).2.2).1
    rwa [show (q i j).1 = _ from congrFun₂ hQEq10 i j] at this))
  rw [hQEq10] at complement_mul_add ⊢
  obtain ⟨a1, a2, a3⟩ := E.isAut_unipotent_real (.id _) theta_structure_properties
  have d := fun {g} (m : g ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring e.K)) => bounded_det2 (E.isAut_unipotent_real e.W.subtype m).1
  have g1 := mul_mem (a3 e.W.subtype) (E.isAut_unipotent_real e.W.subtype hGSpec.1).2.1
  have hFixed : frobeniusMatrixMap e (netParams e q' * h'⁻¹) = netParams e q' * h'⁻¹ := by
    rw [map_mul, hFixed23, show frobeniusMatrixMap e h'⁻¹ = (frobeniusMatrixMap e h')⁻¹ from inv_map (d hGSpec.1) _, hσ]
  have mk' := fr _ _ _ hGSpec.mk _ g1
  have c2 := (powAct _ _ (CoordinateFamily.mk y 1 F) c1).2 (netParams e q' * h'⁻¹)
  rw [show (netParams e q' * h'⁻¹).map e.σ = _ from hFixed] at mk' c2
  rw [nonsing_inv_mul_cancel_right _ _ (d hGSpec.1)] at mk'
  have hReplaceMul : complexMatrixEmbedding e (netParams e q') * F = complexMatrixEmbedding e (netParams e q' * h'⁻¹) * (complexMatrixEmbedding e h' * F) := by
    rw [← Matrix.mul_assoc, ← map_mul, nonsing_inv_mul_cancel_right _ _ (d hGSpec.1)]
  have f1 : isWeightTriangular e.H e.μ q' := fun i j l => Subtype.ext (Subtype.ext (complement_mul_add i j l))
  rw [hReplaceMul]
  refine ⟨_, rfl, ⟨_, E.levelProduct.2 ⟨q', theta_structure_properties, rfl⟩, a1.1.1.map (netParams e), isWeightTriangular_map f1 _, mk'⟩, show frobeniusMatrixMap e _ = _ by
    rw [map_mul, map_mul, show frobeniusMatrixMap e _⁻¹ = (frobeniusMatrixMap e _)⁻¹ from inv_map (d g1) _, hFixed, show frobeniusMatrixMap e b = b from hStepCond], hGammaAux, c2, ?_⟩
  obtain ⟨_, _, _, m''⟩ := E.exists_periodGraph mk'
  obtain ⟨l, l1, hLSpec8⟩ := E.exists_decomposition2 m''
  have hSpanMem7 := (E.K ⊤).hRelation3 _ _ E.wittProperty.2 (Ideal.mem_span_singleton_self _)
  have s1 := hSpanMem7.mul_index_eq_index_mul_shift (p := p) (inv10 f1 (bounded_det2 a1))
  have s2 : netParams e (scaleByWeightDiffPower p e.H e.μ q'⁻¹) * e.H.scale2 e.μ e.ϖ = e.H.scale2 e.μ e.ϖ * netParams e q'⁻¹ := smul_left_cancel_of_isRegular isRegular_prime_in_field (by
    have := congrArg (netParams e) s1
    rw [map_mul, map_mul, show netParams e (hCofWeight p e.H e.μ e.W) = _ from pScaling_map _] at this
    obtain ⟨d1, d2⟩ := tensorPow_mul_eq_p_smul_one (coe_add_le_add2 e.toTaggedSlotIndex) e.hϖ
    rw [← smul_one_mul, ← d1, mul_assoc, ← mul_assoc (hCofWeight _ _ _ _), ← this, mul_assoc, d2, ← mul_assoc, mul_smul_one])
  have scale2 : e.H.scale2 e.μ e.ϖ ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := FiniteGrowthAlgebra.T_le_G (FiniteGrowthAlgebra.torusElt_mem_T _ trivial trivial)
  have hEval := E.dual_apply_sum_mul_eval (hSpanMem7.automorphism_of_shift_conj E.wittProperty.1 (nonsing_inv a1) s1) ((E.isAut_unipotent_real e.W.subtype (by
    rw [← mul_nonsing_inv_cancel_right _ (netParams e _) (d scale2), s2]
    exact mul_mem (mul_mem scale2 ((E.isAut_unipotent_real (.id _) a2).2.2 _)) (E.isAut_unipotent_real e.W.subtype scale2).2.1)).2.2 _)
  refine ⟨_, E.levelProduct.2 ⟨_, mul_mem theta_structure_properties (mul_mem l1 hEval), rfl⟩, ?_⟩
  rw [map_mul, map_mul, mul_assoc (netParams e q') (_ * _), mul_assoc (netParams e l), s2, ← mul_assoc (netParams e l), ← hLSpec8, hFixed23, mul_assoc _ (netParams e q'),
    ← map_mul, mul_nonsing_inv _ (bounded_det2 a1), map_one, mul_one, mul_nonsing_inv_cancel_left _ _ (d (a3 _))]

theorem reduction_of_inputs (ty : UniqueFrobeniusLift) (nat : TransportNaturalUnderChartMaps) (hgZero2 : HasInvariantPlacementSize) (idealUnit : FiniteGrowthAlgebra.domainAutomorphismProperties) : MainTheoremReduction := by
  intro S fib _ output _ fb red hFirstStage hPowerDepth hStageSelect hDefinable hAuxStep hgt hIntConj hEmbedRel D selectionMatrix hPackedStages g ζ z
  obtain ⟨c1, -, h1⟩ := holds_of_components ty nat hgZero2 fb idealUnit output red D _ g selectionMatrix
  obtain ⟨hFirstLower, -, h5⟩ := hFirstStage D _ g selectionMatrix
  obtain ⟨hPowerLower, -, hDepthExpLower⟩ := hPowerDepth D _ g selectionMatrix
  obtain ⟨c2, h2⟩ := hgt D g selectionMatrix (hStageSelect D selectionMatrix hPackedStages)
  obtain ⟨finiteness_branch_of_auxiliary_results, m, h3⟩ := hIntConj g.toTaggedSlotIndex
  have hGlConj := g.local_spec_transfer.2.2.2
  have := hGlConj.fin.2.1
  choose n c r hNormSmul h0 using fun a : normProduct.GlobalChartModel (S.C D) g.s g.K₁ g.N₀ => gen fib a z
  choose slotLabels h4 using hEmbedRel
  obtain ⟨c₀, hc⟩ := (hGlConj.fin.1.image fun a => ((c a + c2 + 2) * (finiteness_branch_of_auxiliary_results + 1) + 1) * slotLabels (Fintype.card (Option (Fin (n a)) ⊕ Fin m)) +
    ((c1 + hFirstLower + hPowerLower).factorial + 0) + 1 + finiteness_branch_of_auxiliary_results * c a).bddAbove
  refine ⟨c₀, fun y k η U t B i ho ge de hLast => ?_⟩
  obtain ⟨a, hAMem14, x, F, o⟩ := hGlConj.gen y i.1
  replace hc := hc ⟨a, hAMem14, rfl⟩
  obtain ⟨k', hScaled, hCapacity, hIndexCard, hCostLe⟩ := h0 a x y F k η o i ho
  obtain ⟨L, l1, hLSpec8⟩ := h2 a hAMem14 x y F k η U t B o i ho ge de hLast
  obtain ⟨q, cartanForm_map_one, complement_mul_add, Λ, -, q0, theta_structure_properties⟩ := hDefinable D g.toTaggedSlotIndex F y (productCoeff_zero_iff_frame.2 ⟨i.1, (a.fr _ _ _ o).2.1⟩) U t ge
  obtain ⟨_, -, std_properties⟩ := g.hH.1.std_properties
  have γ := (std_properties _ le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).1
  have hoFirst := ho.1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, Module.finrank ℚ k + η + B + 2 = T := ⟨_, rfl⟩
  have d0 := fun n : ℕ => n.cast_nonneg (α := ℝ)
  obtain ⟨t1, t2, hEstimate13⟩ : 2 ≤ T ∧ (Module.finrank ℚ k : ℝ) ≤ T ^ 1 ∧ η + 1 ≤ T ^ 1 := by
    have := d0 B; have := d0 (Module.finrank ℚ k); rw [pow_one]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [hT] at l1 ⊢
  have hTwoLePow := t1.trans_eq (pow_one T).symm
  have e1 : (Module.finrank ℚ k' : ℝ) ≤ T ^ (c a + 1) := (by exact_mod_cast hIndexCard : _ ≤ (c a : ℝ) * _).trans (nat_mul_le_pow_add t1 (d0 _) t2)
  obtain ⟨k₂, b, hNondegAll, hDeltaPow, hPowerMap, hPowerAux, q', hQEq10, hJacobianDef, hBoundedEquiv⟩ := h3 k' (T ^ (c a + c2 + 1)) L Λ q cartanForm_map_one hCapacity (le_pow_of_le_pow_of_exp_le t1 hTwoLePow (by omega))
    (fun l i j => HasBoundedDenominator2.le (l1 l i j) (le_pow_of_le_pow_of_exp_le t1 le_rfl (by omega))) (fun σ u z v => (hLSpec8 _).1 (hAuxStep D g selectionMatrix a hAMem14 x y F U t σ o ge
      (hNormSmul a ((σ.toRingHom.comp x).eqLocus x) fun i => u _ (hCostLe (some i)).1) z ((hLSpec8 z).2 v))) complement_mul_add fun z => by
      rw [← hLSpec8, ← theta_structure_properties]
      exact exists_congr fun w => and_congr_right fun _ => by
        exact (mulVec_mulVec w q F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.mem_lieAut_of_mem_G cartanForm_map_one).1).eq_iff
  have e2 : (Module.finrank ℚ k₂ : ℝ) ≤ T ^ (finiteness_branch_of_auxiliary_results + (c a + 1)) := (by exact_mod_cast hPowerMap : _ ≤ (finiteness_branch_of_auxiliary_results : ℝ) * _).trans (nat_mul_le_pow_add t1 (d0 _) e1)
  let b₀ : Option (Fin (n a)) ⊕ Fin m → ℂ := Sum.elim (fun i => i.elim ζ (x ∘ r a)) b
  have hb : ∀ i, b₀ i ∈ k₂ ∧ HasBoundedDenominator2 (T ^ ((c a + c2 + 2) * (finiteness_branch_of_auxiliary_results + 1))) (b₀ i) := Sum.forall.2
    ⟨fun i => ⟨hNondegAll (hCostLe i).1, HasBoundedDenominator2.le (hCostLe i).2 (le_pow_of_le_pow_of_exp_le t1 (nat_mul_le_pow_add t1 (by linarith) hEstimate13) (by nlinarith))⟩, fun i => ⟨(hPowerAux i).1, HasBoundedDenominator2.le (hPowerAux i).2
      (le_pow_of_le_pow_of_exp_le t1 (pow_le_pow_mul2 (by positivity) (add_le_pow_succ2 t1 (le_pow_of_le_pow_of_exp_le t1 e1 (by omega)) le_rfl)) (Nat.mul_le_mul_left _ finiteness_branch_of_auxiliary_results.le_succ))⟩⟩
  obtain ⟨r₀, binaryEquiv, hrPos, r1, r2, hImageEq⟩ := h4 _ k₂ _ (b₀ ∘ (Fintype.equivFin _).symm) hDeltaPow (le_pow_of_le_pow_of_exp_le t1 hTwoLePow (Nat.succ_le_of_lt (by positivity)))
    fun i => hb _
  have mem := fun i => IntermediateField.subset_adjoin ℚ _ (((Fintype.equivFin _).symm.surjective.range_comp b₀).ge ⟨i, rfl⟩)
  have hFactPos := (c1 + hFirstLower + hPowerLower).factorial_pos
  refine ⟨r₀ * _, _, binaryEquiv, mul_pos hrPos hFactPos, mem (.inl none), ?_, ((IntermediateField.finrank_le_of_le_right (sup_le (hScaled.trans hNondegAll)
    (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hb _).1)))).trans hPowerMap).trans ((Nat.mul_le_mul_left _ hIndexCard).trans
      (mul_assoc finiteness_branch_of_auxiliary_results _ _ ▸ Nat.mul_le_mul_right _ (le_add_self.trans hc))), fun l u v => (r2 l u v).mul_right _, ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact le_pow_of_le_pow_of_exp_le t1 (add_le_pow_succ2 t1 (le_pow_of_le_pow_of_exp_le t1 (r1.trans (pow_le_pow_mul2 (by positivity) (add_le_pow_succ2 t1 (le_pow_of_le_pow_of_exp_le t1 e2 (by nlinarith)) le_rfl))) le_self_add)
      (le_pow_of_le_pow_of_exp_le t1 ((Real.log_le_self (d0 _)).trans ((mul_one _).ge.trans (nat_mul_le_pow_add t1 one_pos.le (pow_zero T).ge))) le_add_self))
      (le_self_add.trans hc)
  rintro p _ e rfl hNotDvd fx
  have l : c1 + hFirstLower + hPowerLower < p := not_le.1 fun u => hNotDvd ((fact_prime.dvd_factorial.2 u).mul_left _)
  obtain ⟨v1, v2⟩ := hImageEq p e.v fun u => hNotDvd (u.mul_right _)
  have powAct := hDepthExpLower p e rfl (by omega) 1
  simp only [pow_one] at powAct
  let A := e.w.V.toSubring ⊓ (IntermediateField.adjoin ℚ (Set.range (b₀ ∘ (Fintype.equivFin _).symm))).toSubring
  have hbMem : ∀ i, b₀ i ∈ A := fun i =>
    ⟨(e.hMemIff14 _).2 (by simpa using v1 (Fintype.equivFin _ i)), mem i⟩
  refine (frobenius_fixed_conjugate_data (h1 p e rfl (by omega)) (fun P P' Q' u => ⟨fun v => (((powAct P).2 P' u).1 P Q' v).1 eq_refl2, ((powAct P).2 P' u).2.2.1⟩)
    (fun P h b u => ((h5 p e rfl (by omega)).2 P h b u).2.2.2.1) hAMem14 o _ (fun z u => ⟨fx z u, v2 (fun i => fx _ (mem _)) z u⟩)
    (hNormSmul a (A.comap x) fun i => hbMem (.inl (some i))) (growthSubring_mono (Subring.closure_le.2 (Set.range_subset_iff.2 fun i => hbMem (.inr i))) hQEq10)
    hJacobianDef).imp_right fun u P b γ' s bs => (u P b γ' s bs).elim fun b' w => ⟨_, b', Λ, w, Set.ext fun w => ?_⟩
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 (γ.mem_lieAut_of_mem_G (mem_top4 hQEq10)).1 w
  refine Iff.trans (exists_congr fun u => and_congr_right fun _ => ?_) ((hLSpec8 w).trans (hBoundedEquiv w).symm)
  exact (mulVec_mulVec u q' F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.mem_lieAut_of_mem_G (mem_top4 hQEq10)).1).eq_iff

end PureShimura2.TangentSymplecticCorrespondence.Db
