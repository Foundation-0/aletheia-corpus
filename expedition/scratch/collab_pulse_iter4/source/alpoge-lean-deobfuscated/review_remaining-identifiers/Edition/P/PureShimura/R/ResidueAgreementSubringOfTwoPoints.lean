/- Reading edition
Defines the subring of field elements whose values at two points have equal residues,
shows it contains constants and is inverse-closed, and relates chart containment to
subfamily membership.
-/

import P.PureShimura.R.RingHomTransportOfDerivationData
import P.PureShimura.S.SubringChartsAndValueCompatibility

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.PadicChartDescent
open Matrix PureShimura2.normProduct CompatibleTransport IsLocalRing
open matrixSubring2 (FrameChartExistence)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {l N p M : ℕ} {H : Transfer4.WeightedLieData s.N l} {v : Place2 p}
  {y y' : Vec2 D.n ℝ} {a b : W.F}
theorem residue_eq_iff {z z' : v.V} : residue v.V z = residue v.V z' ↔ v.V.valuation (z - z' : ℂ) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.V.valuation_lt_one_iff]; rfl
theorem residue_p_eq_zero : residue v.V p = 0 := (residue_eq_zero_iff _).2 ((v.V.valuation_lt_one_iff _).2 v.lt)
variable (W v) in
def FormAlgebra (m : y ∈ D.X) (m' : y' ∈ D.X) : Subring W.F where
  carrier := {a | ∃ z z' : v.V, W.consistentBlockSum y a z ∧ W.consistentBlockSum y' a z' ∧ residue v.V z = residue v.V z'}
  one_mem' := ⟨1, 1, consistentBlockSum_one m, consistentBlockSum_one m', rfl⟩
  zero_mem' := ⟨0, 0, consistentBlockSum_zero m, consistentBlockSum_zero m', rfl⟩
  neg_mem' := fun ⟨z, z', a, b, c⟩ => ⟨-z, -z', a.consistentBlockSum_neg, b.consistentBlockSum_neg, by rw [map_neg, map_neg, c]⟩
  mul_mem' := fun ⟨z, z', a, b, c⟩ ⟨w, w', a', b', c'⟩ => ⟨z * w, z' * w', a.mul a', b.mul b', by rw [map_mul, map_mul, c, c']⟩
  add_mem' := fun ⟨z, z', a, b, c⟩ ⟨w, w', a', b', c'⟩ => ⟨z + w, z' + w', a.add a', b.add b', by rw [map_add, map_add, c, c']⟩
theorem mem_of_integral_of_inv_mem {F : Type} [Field F] {U : Subring F} {x : F} (i : IsIntegral U x) (m : x⁻¹ ∈ U) : x ∈ U := by
  rcases eq_or_ne x 0 with rfl | x0
  · exact zero_mem _
  obtain ⟨f, hMonic, z⟩ := i
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hMonic.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_neg_eq] at z
  refine (congrArg (· ∈ U) (mul_right_cancel₀ (pow_ne_zero f.natDegree x0) ?_)).mpr (neg_mem (sum_mem (t := Finset.range f.natDegree)
    fun i _ => mul_mem (f.coeff i).2 (pow_mem m (f.natDegree - (i + 1)))))
  rw [neg_mul, Finset.sum_mul]
  refine (congrArg (x * ·) z.symm).trans ?_
  beta_reduce
  rw [mul_neg, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i a => ?_)
  rw [inv_pow, pow_sub₀ _ x0 (Finset.mem_range.1 a), mul_inv, inv_inv, mul_assoc, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ x0),
    one_mul, pow_succ', mul_left_comm]
  rfl
variable (A : W.FieldOfDefinition H N) {m : y ∈ D.X} {m' : y' ∈ D.X}
include A
theorem inv_mem_residueAgreement (h : a ∈ FormAlgebra W v m m') (n : a ≠ 0) (i : a⁻¹ ∈ W.pullbackSubring2 y v.V.toSubring) : a⁻¹ ∈ FormAlgebra W v m m' := by
  obtain ⟨z, z', e, e', c⟩ := h
  obtain ⟨w, u, f⟩ := (mem_preimageSubring_iff m).1 i
  have o : z * ⟨w, u⟩ = 1 := Subtype.ext ((e.mul f).model_hom_ext_of_projection ((mul_inv_cancel₀ n).symm ▸ consistentBlockSum_one m))
  have r := (residue_ne_zero_iff_isUnit z).2 (.of_mul_eq_one _ o)
  obtain ⟨w', o'⟩ := ((residue_ne_zero_iff_isUnit z').1 (c ▸ r)).exists_right_inv
  have o₁ : (z' : ℂ) * w' = 1 := congrArg Subtype.val o'
  exact ⟨⟨w, u⟩, w', f, eq_inv_of_mul_eq_one_right o₁ ▸ A.inv2 e' (left_ne_zero_of_mul_eq_one o₁),
    mul_left_cancel₀ r (by rw [← map_mul, o, c, ← map_mul, o'])⟩
theorem constantLift_le_residueAgreement : constantLift W.F v.V.toSubring ≤ FormAlgebra W v m m' := lift_le2 fun c u => ⟨⟨_, u⟩, ⟨_, u⟩, A.eval_apply2 m c, A.eval_apply2 m' c, rfl⟩
theorem chart_le_residueAgreement (V : W.GoodPrimeData N v) {j S} (L : W.AdmissibleSubring v.V M j S) {ε : S →+* v.V} (t : W.CoordinateFamily y (flattenMatrix v ε)) (h : SubFamily v C M 0 y y') :
    S ≤ FormAlgebra W v m m' := by
  obtain ⟨i, c, c', q⟩ := h
  obtain ⟨lv, sl, h, h1, h0, h2, h3⟩ := L.exists_finite_valuation_conditions
  have c₀ := A.selectCoordinateBlock (ε := ε.comp (Subring.inclusion L.le)) (t.upper_companion L.le)
  have hRegularity := ((A.reg y m i).1 c.2.1).1
  have k : W.B v.V.toSubring M i ≤ FormAlgebra W v m m' := fun b u => by
    obtain ⟨g, g1, g2⟩ := V.zeta_statement M i lv b u
    refine ⟨⟨_, g1.1 y c⟩, ⟨_, g1.1 y' c'⟩, g2 y m c.2.1, g2 y' m' c'.2.1, residue_eq_iff.2 (q g (by simpa using g1) fun γ w x n z => ?_)⟩
    have e := A.hasValue_translate_of_invariant w.1 u.1 (g2 x n z)
    have f := (((A.val 1 _ (rationalAut_of_mem_congruenceSubgroup w.1) i i).2 x n).2 z).1
    rw [A.zeta_congruence_eq (roundedWeight_le_scaled lv.2 w.1), div_self hRegularity, mulVec_castInt_eq] at f
    exact (g2 _ e.1 fun o => by simpa [o] using f.model_hom_ext_of_projection (consistentBlockSum_one n)).model_hom_ext_of_projection e
  have fb := A.chartSubring_le_boundedSubring lv.2 (ratio_mem_chartSubring (O := v.V.toSubring) (i := i) (W.i j))
  have hEvalNeZero : W.f i (W.i j) ≠ 0 := div_ne_zero (A.exists_ev_ne_zero j) hRegularity
  have k₀ : W.B v.V.toSubring M (W.i j) ≤ FormAlgebra W v m m' := fun b u => awaySubring_le fb hEvalNeZero k (inv_mem_residueAgreement A (k fb) hEvalNeZero ((mem_preimageSubring_iff m).2
    ⟨_, c₀.2.2.1 i, (congrArg (W.consistentBlockSum y · _) (inv_div (W.ζ 1 (W.i j)) (W.ζ 1 i))).mpr (A.hasValue_ratio_theta m c₀.2.1 i)⟩)) ((exists_pow_mul_mem3 u.2 i).imp fun n w => ⟨mul_mem (pow_mem fb.1 n) u.1, w⟩)
  have hb : h ∈ W.B v.V.toSubring M (W.i j) := ⟨h1, (h3 1 (one_mem _)).elim fun n w => .of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ w :)⟩
  have hFormAlgebraLe : FormAlgebra W v m m' ≤ W.pullbackSubring2 y v.V.toSubring := fun _ ⟨z, _, e, _⟩ => (mem_preimageSubring_iff m).2 ⟨_, z.2, e⟩
  exact fun b u => awaySubring_le hb h0 k₀ (inv_mem_residueAgreement A (k₀ hb) h0 (mem_of_integral_of_inv_mem (isIntegral_mono (sup_le (fun x w => (mem_preimageSubring_iff m).2 ⟨_, (ε ⟨x, w⟩).2, t ⟨x, w⟩⟩)
    ((constantLift_le_residueAgreement A).trans hFormAlgebraLe)) h2) ((inv_inv h).symm ▸ hFormAlgebraLe (k₀ hb)))) ((h3 b u).elim fun n w => ⟨_, mul_mem (pow_mem h1 _) (sl u), w⟩)
theorem subfamily_of_chart_le_residueAgreement (V : W.GoodPrimeData N v) {j S} (L : W.AdmissibleSubring v.V M j S) (c : M.Coprime p) (h : S ≤ FormAlgebra W v m m') : SubFamily v C M 0 y y' := by
  have k := sup_le (L.le.trans h) (L.full.trans (sup_le h (constantLift_le_residueAgreement A)))
  choose z z' e e' q using k
  obtain ⟨ε, t⟩ := exists_evalHom_to_valuation v fun x w => ⟨_, (z w).2, e w⟩
  obtain ⟨ε', t'⟩ := exists_evalHom_to_valuation v fun x w => ⟨_, (z' w).2, e' w⟩
  refine ⟨_, A.selectCoordinateBlock (ε := ε.comp (Subring.inclusion le_sup_left)) (t.upper_companion _), A.selectCoordinateBlock (ε := ε'.comp (Subring.inclusion le_sup_left)) (t'.upper_companion _),
    fun f u _ => ?_⟩
  obtain ⟨n, a, b, w⟩ := V.witnessRelation M j f L.exists_finite_valuation_conditions.1 c (by simpa using u)
  have := residue_eq_iff.1 (show residue v.V (∑ i, a i * ε (b i)) = residue v.V (∑ i, a i * ε' (b i)) by
    simp only [map_sum, map_mul, fun x => show ε x = z x.2 from Subtype.ext ((t x).model_hom_ext_of_projection (e x.2)),
      fun x => show ε' x = z' x.2 from Subtype.ext ((t' x).model_hom_ext_of_projection (e' x.2)), q])
  rw [w y _ t, w y' _ t']
  simpa using this
omit A

theorem residue_agreement_statement_of_inputs (de : existsWeightZeroQuotient) (hBridgeInput : EtaleCoordinateProperties) (cl : UniversalLiftExists) (he : HenselianLifting) (pt : MixedArithmeticStatement) (co : FrameChartExistence) : chartAlgebraExistence := by
  intro D C s K W l H N A p _ v V M R _ δ R' _ ι c
  obtain ⟨-, _, -, intervalProjection2, ex, hClosureCondition, un⟩ := (cl p _ _ _ Fact.out δ.inducedMap).2 _ ι c
  obtain ⟨d, a₀, b⟩ := base_proof δ de co A
  choose d' hd using fun i => hClosureCondition (d i)
  have dt : ∀ i j, d' i (ι (δ.φ ((W.P δ.j).t j))) = if i = j then 1 else 0 := fun i j =>
    (hd i _).trans ((congrArg ι (b.du.1 i j)).trans (by simp [apply_ite ι]))
  have cn := fun i => (b.cn ι (d' i) (ι ∘ a₀ i)).2 (by simp only [dt]; simp)
  obtain ⟨-, hComparison, hComparisonConclusion⟩ := co s _ _ _ _ (A.intervalProjection2 δ.j).2.1 (uniformResidues_map (ι.comp δ.φ) (A.intervalProjection2 δ.j).2.2.1) _ (parameter_input_map ι δ.iso.1)
  have hForallEpsilon := fun ε => (pt D C s K W l H N A δ.j).2.2 v.V M δ.S ε δ.hModLoc
  have hs := c.2.1.toIsHausdorff
  refine ⟨⟨R', c.2.1, c.1, _, intervalProjection2, d', dt, _, fun i j => congrFun (hComparison _ _ _ _ (cn i) (cn j) fun r => sub_eq_zero.1 (DFunLike.congr_fun
      (un R' (((d' i).toLinearMap ∘ₗ (d' j).toLinearMap - (d' j).toLinearMap ∘ₗ (d' i).toLinearMap).toAddMonoidHom) hs fun r => by
        simp [hd, b.du.2 i j]) r)), hComparisonConclusion d' _ cn
      ((congrArg (fun m : SquareMatrix s.m R' => IsUnit m.det) (Matrix.ext dt : (of fun i j => d' i (ι (δ.φ ((W.P δ.j).t j)))) = 1)).mpr (by simp)),
    fun x y E => δ.FieldInequalityAt (x.comp ι) y ∧ E = δ.g.map (flattenMatrix v (x.comp ι)) * W.E δ.j y, fun x x' y E ⟨t, _⟩ e => ?_, ?_, ?_⟩,
    .refl _, c, fun i => ⟨rfl, cn i⟩, fun _ _ _ => Iff.rfl⟩
  · haveI := (flattenMatrix v x).charZero
    haveI : CharZero W.F := algebraRat.charZero _
    refine ((hForallEpsilon _).1 fun r z u => (congrArg Subtype.val (e _ fun i => derivation_algebraic_eq_zero2 _ ?_)).trans ((t r).model_hom_ext_of_projection (u ▸ A.eval_apply2 t.mem_hom_iff_intertwines z))).imp
      fun y' t' => ⟨_, t', rfl⟩
    exact ((isAlgebraic_algHom_iff δ.S.subtype.toIntAlgHom δ.S.subtype_injective).1 (u ▸ (((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2
      (Algebra.IsAlgebraic.isAlgebraic z)).algHom (algebraMap AlgNumbers W.F).toIntAlgHom) :)).algHom (ι.comp δ.lam).toIntAlgHom
  · rintro x y _ ⟨t, rfl⟩
    obtain ⟨-, f1, f2⟩ := A.fr δ.j y ((flattenMatrix v (x.comp ι)).comp δ.φ) fun r => t ⟨r, δ.hModLoc.le r.2⟩
    refine ⟨⟨_, A.selectCoordinateBlock (ε := (x.comp ι).comp δ.φ) (t.upper_companion δ.hModLoc.le)⟩, (f1 _ (equivariantBasisChanges_map2 (flattenMatrix v (x.comp ι)) δ.iso)).1, fun y' E' => ⟨fun ⟨t', e⟩ =>
      (((hForallEpsilon _).2 y y' t).1 t').imp fun γ u => ⟨u.1, u.2, by rw [e, u.2, Matrix.mul_assoc, f2 γ (roundedWeight_le_scaled δ.hModLoc.exists_finite_valuation_conditions.1.2 u.1)]⟩,
      fun ⟨γ, u, e, e'⟩ => ⟨((hForallEpsilon _).2 y y' t).2 ⟨γ, u, e⟩, ?_⟩⟩⟩
    rw [← f2 γ (roundedWeight_le_scaled δ.hModLoc.exists_finite_valuation_conditions.1.2 u), ← e, ← Matrix.mul_assoc] at e'
    have := congrArg (· * γ⁻¹.1.map (Int.cast : ℤ → ℂ)) e'
    simpa only [Matrix.mul_assoc, show γ.1.map (Int.cast : ℤ → ℂ) * γ⁻¹.1.map Int.cast = 1 from (L.cast_integral_matrix_inv_products γ).1, Matrix.mul_one]
      using this
  · rintro x y _ ⟨t, -⟩ y'
    refine ⟨fun h => ?_, fun ⟨x', ⟨⟨_, t', _⟩, q⟩, _⟩ => subfamily_of_chart_le_residueAgreement A (m := t.mem_hom_iff_intertwines) (m' := t'.mem_hom_iff_intertwines) V δ.hModLoc δ.wittAdditionPullback fun r u =>
      ⟨_, _, t ⟨r, u⟩, t' ⟨r, u⟩, residue_eq_iff.2 (q _)⟩⟩
    choose z z' e e' q using chart_le_residueAgreement A (m := t.mem_hom_iff_intertwines) (m' := h.choose_spec.2.1.1) V δ.hModLoc (ε := (x.comp ι).comp δ.lam) t h
    obtain ⟨ε, t'⟩ := exists_evalHom_to_valuation v fun x w => ⟨_, (z' w).2, e' w⟩
    obtain ⟨x₀, ⟨rfl, r⟩, u⟩ := (he _ _ _ (GaussianFiltrationData.intervalProjection2 hBridgeInput A δ).2.1).1 v.V ε ((residue v.V).comp (x.comp ι)) (RingHom.ext fun r =>
      (congrArg _ (Subtype.ext ((t r).model_hom_ext_of_projection (e r.2)))).trans ((q r.2).trans (congrArg _ (Subtype.ext ((e' r.2).model_hom_ext_of_projection (t' r))))))
    obtain ⟨x', rfl, u'⟩ := ex _ x₀ V.pr.2.2.1
    refine ⟨x', ⟨⟨_, t', rfl⟩, fun f => residue_eq_iff.1 ?_⟩, fun x'' ⟨⟨_, t'', _⟩, q⟩ => u' _ (u _ ⟨RingHom.ext fun r =>
      Subtype.ext ((t'' r).model_hom_ext_of_projection (t' r)), RingHom.ext fun r => (residue_eq_iff.2 (q _)).symm⟩)⟩
    obtain ⟨f₀, w, o⟩ := c.2.2.1 f
    rw [eq_add_of_sub_eq o]
    simp only [map_add, map_mul, map_natCast x, map_natCast x', residue_p_eq_zero, zero_mul]
    exact congrArg _ (DFunLike.congr_fun r f₀).symm

end PureShimura2.extendLie.PadicChartDescent
