/- Reading edition
Proves explicit power bounds for the pigeonhole principle on commuting translates,
deriving both the fixed-level and the uniform versions.
-/

import P.PureShimura.F.FrobeniusOrbitsAndCollisionBounds
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.L.LevelStructureCongruenceBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.B
open Matrix Datum2 K
open Transfer4 (logT queryKey)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open Siegel2 (NonzeroScalarProportional)
variable {D : Datum2} {p N : ℕ} {a b t t' κ γ : SquareMatrix D.n (HasBoundedProjectiveCoords p)} [Fact p.Prime] {C : D.ThetaFamilyData}
variable {e : Environment D C p} {P Q P' Q' : CoordinateFamily e}
namespace HeckeAxioms
variable (k : HeckeAxioms e)
include k
end HeckeAxioms
variable (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (coordStepRel_spec : EffectiveTorusFromUnipotents) (hkLe3 : EffectiveAutomorphismFiniteIndex) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) (red : IsogenyRelationAxioms) (galoisConjugation_of_inputs : FrobeniusTransportCompatible)
include hAlgebra2 coordStepRel_spec hkLe3 model_bound_of_growth_and_coordinates red galoisConjugation_of_inputs
abbrev stepBound5 (r n N₀ n₀ : ℕ) : ℕ := r + ((3 * n₀ ^ 2) ^ (n * n)).factorial * r + ((2 + n₀ ^ 2) * n * n + (3 * n₀ ^ 2 * n * n + (2 * n * n + N₀)))
theorem pigeonhole_bound_explicit (D : Datum2) (C : D.ThetaFamilyData) (g : DominatesLogIterates D C) (s : Top.IsVariableOrZero D) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition D).conj2 ((PureShimuraBounds2.Y.Condition C).conj2 (PureShimuraBounds2.Y.Condition g))) (PureShimuraBounds2.Y.affineLineGrading 12) PureShimuraBounds2.Y.Condition fun (c : ℕ) => ∃ F ≤ c, ∀ (p : ℕ) [Fact p.Prime] (e : Environment D C p),
    e.toDominatesLogIterates = g → c < p → ∀ n₀ M N, polyBounded e n₀ M N ((M * N * p) ^ stepBound5 (C.r 3) D.n F n₀) := by
  classical
  obtain ⟨c₁, -, red⟩ := red D C g s
  obtain ⟨c₂, -, galoisConjugation_of_inputs⟩ := galoisConjugation_of_inputs D C g s
  obtain ⟨N₀, -, hThreshold⟩ := exists_uniform_power_and_coset_bound coordStepRel_spec hkLe3 g
  refine ⟨c₁ + c₂ + 3 + N₀, N₀, by omega, fun p _ e eg l n₀ M N γ θ ι S P a lv card hIndexCondition h => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial := ⟨_, rfl⟩
  unfold stepBound5 at card
  rw [← hf] at card
  have h3 : 3 < p := by omega
  obtain ⟨r1, r2, hReduction⟩ := red p e eg (by omega)
  replace galoisConjugation_of_inputs := galoisConjugation_of_inputs p e eg (by omega) 1
  rw [pow_one] at galoisConjugation_of_inputs
  have k : HeckeAxioms e := ⟨h3, fun o => (r1 _ o).1, fun o => (r1 _ o).2.1, fun o => (r1 _ o).2.2.2, fun r => ((r2 _ _).2 r).1,
    fun r r' => ((r2 _ _).2 r).2.1 _ (.inl r'), fun m r => ((r2 _ _).2 r).2.2 _ m, fun a => (hReduction _ _ _ _ a).2.2.1,
    fun a => (galoisConjugation_of_inputs _).1 _ _ _ a, fun a b => (((galoisConjugation_of_inputs _).2 _ a).1 _ _ b).2.1⟩
  obtain ⟨q⟩ := exists_uniform_period_probe p
  obtain ⟨-, cl, hComparison⟩ := hThreshold p q
  obtain ⟨i₀, m₀⟩ := Finset.card_pos.1 card.pos
  haveI : Nonempty S := ⟨⟨i₀, m₀⟩⟩
  have hIndexConstraint := (h i₀ m₀).2.2.2.2.1
  have hIndexBase := (h i₀ m₀).1.1
  have ga : ∀ i : S, a i ∈ LinearGroup D p := fun i => (h i i.2).2.2.1
  have gc : ∀ (i : S), ∀ t ∈ LinearGroup D p, (a i)⁻¹ * t * a i ∈ LinearGroup D p := fun i t m => gen_mul_mem (gen_mul_mem (gen_mul_inv_and_inv_mem h3 (ga i)).2 m) (ga i)
  choose Q cartanForm_map_one complement_mul_add theta_structure_properties hQDegree2 hWidthLe using fun i : S => k.norm (ga i) hIndexCondition (h i i.2).1 (h i i.2).2.1
  choose x0 x x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n using fun i : S => k.exists_chart_residue_fixed (complement_mul_add i) (theta_structure_properties i) (gc i _ hIndexBase) (hQDegree2 i) (pow_factorial_mem_level3 h3 (gc i _ hIndexBase) fun j => by
    rw [conj_pow3 (gen_mul_inv h3 (ga i))]; exact (h i i.2).2.2.2.1 j)
  rw [← hf] at cubic_constant_bound_le_n
  obtain ⟨R, hCardRLe, hFixedMemR⟩ : ∃ R : Finset (IsLocalRing.ResidueField e.w.V), R.card ≤ p ^ f ∧ ∀ z, z ^ p ^ f = z → z ∈ R := by
    have hFNeZero : f ≠ 0 := hf ▸ Nat.factorial_ne_zero _
    exact ⟨_, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq
      (FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ hFNeZero (by omega))), fun z e => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero _ hFNeZero (by omega))).2 (by simp [e]))⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : S → Fin (C.r 3) × (Fin (C.r 3) → R), ∀ i j, Φ i = Φ j → ∃ κ ∈ levelCongruenceSet D p 3, IntegralChangeOfBasis (Q i) ((Q j).rightMulA κ) :=
    ⟨fun i => (x0 i, fun j => ⟨_, hFixedMemR _ (cubic_constant_bound_le_n i j)⟩), fun i j c => k.exists_level3_rel_of_chartClose (theta_structure_properties i) (theta_structure_properties j) ((e.exists_iterated_contraction.red _ _).2 (by
      obtain ⟨c, c'⟩ := Prod.ext_iff.1 c
      have y := fun l => (residue_eq_iff2 _ _).1 (congrArg Subtype.val (congrFun c' l))
      simp only [scaled_C_zero_add_beta_le_C_zero_aux] at c y
      rw [← c] at y
      exact ⟨x0 i, x1 i, c ▸ x1 j, y⟩))⟩
  choose κ k1_2 k2 using fun i => hΦ _ i (Function.invFun_eq ⟨i, rfl⟩)
  have n0 := ((h i₀ m₀).2.2.2.1 0).1
  haveI : NeZero (M * N ^ 2 * n₀ ^ 2) := ⟨(mul_pos (mul_pos lv.1 (pow_pos hIndexConstraint 2)) (pow_pos n0 2)).ne'⟩
  haveI : NeZero (3 * n₀ ^ 2) := ⟨by positivity⟩
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨kappa, hκ⟩ := weightLevelSet D p (NeZero.ne (M * N ^ 2 * n₀ ^ 2))
  obtain ⟨gamma, hγ⟩ := weightLevelSet D p (NeZero.ne (3 * n₀ ^ 2))
  obtain ⟨theta, hθ⟩ := weightLevelSet D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, ne, E⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : S => (Φ i, kappa (κ i),
      gamma ((n₀ : HasBoundedProjectiveCoords p) • ((a i)⁻¹ * γ * a i)), theta ((N : HasBoundedProjectiveCoords p) • ((a i)⁻¹ * θ * a i)), cl (a i * κ i))) (by
    have hDivisorLeM := Nat.le_of_dvd lv.1 lv.2.1
    have hPLeMNP : p ≤ M * N * p := Nat.le_mul_of_pos_left _ (mul_pos lv.1 hIndexConstraint)
    have hMNSqLeMNPSq : M * N ^ 2 ≤ (M * N * p) ^ 2 := (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero M)).trans ((mul_pow M N 2).ge.trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) 2))
    have hDivisorNSqLeMNPSq := (Nat.mul_le_mul_right (N ^ 2) hDivisorLeM).trans hMNSqLeMNPSq
    have hCardRLeMNPPow := hCardRLe.trans (Nat.pow_le_pow_left hPLeMNP f)
    simp only [Fintype.card_prod, Matrix, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card]
    generalize M * N * p = W at card hPLeMNP hMNSqLeMNPSq hDivisorNSqLeMNPSq hCardRLeMNPPow
    refine lt_of_le_of_lt ?_ card
    have hLeWPowSelf : ∀ n, n ≤ W ^ n := fun n => (Nat.lt_pow_self (by omega)).le
    have hProductLeWPow := (Nat.mul_le_mul hMNSqLeMNPSq (hLeWPowSelf (n₀ ^ 2))).trans_eq (pow_add _ _ _).symm
    have hIteratedPowBound := fun a b (l : a ≤ W ^ b) => (Nat.pow_le_pow_left (Nat.pow_le_pow_left l D.n) D.n).trans_eq
      (show _ = W ^ (b * D.n * D.n) by rw [pow_mul, pow_mul])
    rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul W f]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hLeWPowSelf _) (Nat.pow_le_pow_left hCardRLeMNPPow _)) (Nat.mul_le_mul (hIteratedPowBound _ _ hProductLeWPow) (Nat.mul_le_mul
      (hIteratedPowBound _ _ (hLeWPowSelf _)) (Nat.mul_le_mul (hIteratedPowBound _ _ hDivisorNSqLeMNPSq) (hLeWPowSelf _)))))
  simp only [Prod.mk.injEq] at E
  obtain ⟨e1, e2, hMiddleRelation, hProjection, hFinalRelation⟩ := E
  have v := mul_inv_mem_levelSet h3 (level_mono_of_dvd (one_dvd _) (k1_2 i)) (level_mono_of_dvd (one_dvd _) (k1_2 j)) (hκ _ _ (congruent_one_zero_iff.2 fun _ => entry_bound_one_of_mem_levelSet (k1_2 i))
    (congruent_one_zero_iff.2 fun _ => entry_bound_one_of_mem_levelSet (k1_2 j)) e2)
  have r := k.hk (gen_mul_inv_and_inv_mem h3 (k1_2 j).1).2 (k.trans (k.symm (k2 i)) (e1 ▸ k2 j))
  rw [act_act, act_act, gen_mul_inv h3 (k1_2 j).1, act_one8] at r
  have v' := level_mono_of_dvd ((Nat.mul_dvd_mul_right lv.2.1 _).mul_right _) v
  obtain ⟨A, fa, -⟩ := exists_frobenius_frame h3 (complement_mul_add i)
  obtain ⟨B, fb, -⟩ := exists_frobenius_frame h3 (complement_mul_add j)
  obtain ⟨-, -, -, d1, d2⟩ := h i i.2
  obtain ⟨-, -, -, d3, hIndexConclusion⟩ := h j j.2
  replace d1 := d1 1
  replace d3 := d3 1
  rw [pow_one] at d1 d3
  refine ⟨i, i.2, j, j.2, fun c => ne (Subtype.ext c), _, level_mono_of_dvd ((dvd_mul_right _ _).mul_right _) v, ?_, k.commute_conj (ga i) (ga j) (k.mul_eq_smul_one_of_reverse (gc i _ hIndexBase)
    (gc j _ hIndexBase) d1 d3 (hγ _ _ d3.2.2.1 d1.2.2.1 hMiddleRelation.symm) (level_mono_of_dvd (Nat.mul_dvd_mul_right (lv.2.1.mul_right _) _) v) r (hQDegree2 i _ fa) (hQDegree2 j _ fb)
    (k.rel_of_frame_images r (fa.height_properties_of_number_field_eq _) fb)), k.commute_conj (ga i) (ga j) (k.mul_eq_smul_one_of_reverse (gc i _ hIndexCondition) (gc j _ hIndexCondition) d2 hIndexConclusion (hθ _ _ hIndexConclusion.2.2.1 d2.2.2.1 hProjection.symm) v' r
    (hWidthLe i) (hWidthLe j) r), ?_⟩
  · have := hComparison _ _ (isAutomorphism_of_mem_generators h3 (gen_mul_mem (ga i) (k1_2 i).1)) (isAutomorphism_of_mem_generators h3 (gen_mul_mem (ga j) (k1_2 j).1)) hFinalRelation
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc (a i)] at this
    exact (mem_image_iff_aux_and_integral h3 hAlgebra2 coordStepRel_spec hkLe3 (model_bound_of_growth_and_coordinates D _ s g.hundred_le_lam).1 e q).2 ⟨gen_mul_mem (gen_mul_mem (ga i) v.1) (gen_mul_inv_and_inv_mem h3 (ga j)).2, this⟩
  · have := k.hk (gen_mul_inv_and_inv_mem h3 (ga j)).2 (of_eqv ((cartanForm_map_one i).height_properties_of_number_field_eq _) (cartanForm_map_one j) r)
    rwa [act_act (P j), gen_mul_inv h3 (ga j), act_one8, act_act (P i), act_act] at this
theorem pigeonhole_commuting_translates : PigeonholeCommutingTranslates := fun D C g s => let (.intro (b := _) c ⟨_, _, h⟩) := pigeonhole_bound_explicit hAlgebra2 coordStepRel_spec hkLe3 model_bound_of_growth_and_coordinates red galoisConjugation_of_inputs D C g s
  ⟨c + 1, c.succ_pos, fun p _ e a b n₀ M N => ⟨_, h p e a (Nat.lt_of_succ_lt b) n₀ M N⟩⟩
theorem pigeonhole_power_bound (n₀ : ℕ) : forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 13)) (Sₜ := PureShimuraBounds2.Y.Condition n₀) fun {_ _ p _} e c => ∀ M N, polyBounded e n₀ M N ((M * N * p) ^ c) := fun D C g s =>
  let (.intro (b := _) c ⟨F, hF, h⟩) := pigeonhole_bound_explicit hAlgebra2 coordStepRel_spec hkLe3 model_bound_of_growth_and_coordinates red galoisConjugation_of_inputs D C g s
  have := PureShimuraBounds2.Y.FieldInequalityAt.logDetDefect hF
  ⟨c + 1 + stepBound5 (C.r 3) D.n F n₀, by positivity, fun p _ e a b M N γ θ ι S P t l k u v => let ⟨i, m⟩ := Finset.card_pos.1 k.pos
    h p e a (by omega) n₀ M N γ θ ι S P t l ((Nat.pow_le_pow_right (mul_pos (mul_pos l.1 (v i m).2.2.2.2.1) fact_prime.pos)
      (Nat.le_add_left _ _)).trans_lt k) u v⟩
theorem uniform_pigeonhole_translates : PigeonholeIsogenyCollision := fun D C g s => (pigeonhole_power_bound hAlgebra2 coordStepRel_spec hkLe3 model_bound_of_growth_and_coordinates red galoisConjugation_of_inputs 1 D C g s).imp_of_const fun _ h => ⟨h.1, fun p _ e a b M N γ θ ι S P t l c u k =>
  h.2 p e a b M N γ θ ι S P t l c u fun i m => let ⟨x, y, z, v, w⟩ := k i m; ⟨x, y, z, denomBound_conj_pow v, w⟩⟩
end PureShimura2.LatticeModel.B
