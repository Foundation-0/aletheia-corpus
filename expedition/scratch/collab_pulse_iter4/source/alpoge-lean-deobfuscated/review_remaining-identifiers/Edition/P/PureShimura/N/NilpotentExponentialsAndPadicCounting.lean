/- Reading edition
Studies exponentials of nilpotent p-adic matrices, their norm growth and parameter bounds,
defines near-identity subgroups along such flows, and counts many separated elements for
congruence orbit arguments.
-/

import P.PureShimura.D.DimensionCountingOnOrbits
import P.PureShimura.L.LAdicCongruenceLevelBounds
import P.PureShimura.F.FixedPointLeavesAndTwistedFixedSets
import P.PureShimura.A.AlgebraicIndependenceTransfer

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.NilpotentPadicOrbits
open Matrix PureShimura2.E PureShimura2.E.TorsionApproximation PureShimura2.Z.logT PureShimura2.L IsUltrametricDist LAdicBoundedSubgroup AutomorphicTower PureShimura2.scaleFactor5.K
open W (reindexRat isIrreducibleDatum)
open Siegel2.F (hNPos4 AdjointPairs OperatorAnticommutators ModelDimensionFormula Closed2 Subvariety2 dim)
variable {l : ℕ} [Fact l.Prime] {D : Datum2} {M a b B : ℕ} {ε : SquareMatrix D.n ℚ_[l]} {n : ℕ} {A u v : SquareMatrix n ℚ_[l]} {s t : ℚ_[l]}

def ex (A : SquareMatrix n ℚ_[l]) (s : ℚ_[l]) : SquareMatrix n ℚ_[l] := IsNilpotent.exp (s • A)
theorem ex_add (h : IsNilpotent A) (s t : ℚ_[l]) : ex A (s + t) = ex A s * ex A t := by
  rw [ex, add_smul]
  exact IsNilpotent.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t) (h.smul s) (h.smul t)
theorem ex_zero : ex A 0 = 1 := by rw [ex, zero_smul, IsNilpotent.exp_zero]
theorem exp_mul_exp_of_add_eq_zero (h : IsNilpotent A) (e : s + t = 0) : ex A s * ex A t = 1 := by rw [← ex_add h, e, ex_zero]
theorem exp_nilpotent_mul_of_sq_zero (h : IsNilpotent A) (e : A * (A * u) = 0) : ex A s * u = u + s • (A * u) := by
  obtain ⟨k, h⟩ := h
  rw [ex, IsNilpotent.exp_eq_sum (k := k + 2) (by rw [smul_pow, pow_add A, h, zero_mul, smul_zero]), Finset.sum_mul, Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by
      rw [smul_pow, pow_succ A, pow_succ A, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, e]; simp]
  simp [add_comm]
theorem norm_exp_nilpotent_le_pow (h : IsNilpotent A) : ∃ c : ℕ, ∀ (b : ℕ) s, ‖s‖ ≤ (l : ℝ) ^ b → ‖ex A s‖ ≤ (l : ℝ) ^ (c * (b + 1)) := by
  obtain ⟨k, h⟩ := h
  obtain ⟨c, e⟩ := pow_unbounded_of_one_lt (∑ i ∈ Finset.range k, ‖(i.factorial : ℚ)⁻¹ • A ^ i‖) (one_lt_prime_real2 (l := l))
  refine ⟨c + k, fun b s p => ?_⟩
  rw [ex, IsNilpotent.exp_eq_sum (k := k) (by rw [smul_pow, h, smul_zero])]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i m => ?_
  rw [smul_pow, smul_comm, norm_smul, norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) p i) ((Finset.single_le_sum (fun _ _ => norm_nonneg _) m).trans e.le)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ one_lt_prime_real2.le (by nlinarith [Finset.mem_range.1 m, Nat.zero_le (c * b)])
theorem exp_bounded_param_bound (h : IsNilpotent A) (z : A ≠ 0) : ∃ c : ℕ, ∀ s, ‖ex A s‖ ≤ 1 → ‖s‖ ≤ (l : ℝ) ^ c := by
  obtain ⟨k, p, q⟩ : ∃ k, A * A ^ k ≠ 0 ∧ A * (A * A ^ k) = 0 := by_contra fun c => by
    obtain ⟨k, h⟩ := h
    have : ∀ k, A * A ^ k ≠ 0 := fun k => k.rec (by simpa using z) fun k i e => c ⟨k, i, by rwa [pow_succ'] at e⟩
    exact this k (by rw [h, mul_zero])
  obtain ⟨c, e⟩ := pow_unbounded_of_one_lt (‖A ^ k‖ / ‖A * A ^ k‖) (one_lt_prime_real2 (l := l))
  refine ⟨c, fun s m => le_trans ((le_div_iff₀ (norm_pos_iff.2 p)).2 ?_) e.le⟩
  rw [← norm_smul, ← sub_eq_iff_eq_add'.2 (exp_nilpotent_mul_of_sq_zero h q), sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans (max_le ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) m)) (norm_neg _).le)
theorem norm_le_one_of_near_one (h : ‖u - 1‖ < 1) : ‖u‖ ≤ 1 := (exists_inverse_norm_le_one h).elim fun _ p => p.2.1
theorem norm_mul_sub_one_lt_one (h : ‖u - 1‖ < 1) (h' : ‖v - 1‖ < 1) : ‖u * v - 1‖ < 1 := by
  rw [show u * v - 1 = u * (v - 1) + (u - 1) by noncomm_ring]
  exact (norm_add_le_max _ _).trans_lt (max_lt (((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_near_one h))).trans_lt h') h)
theorem norm_inv_sub_one_lt_one (h : ‖u - 1‖ < 1) (e : u * v = 1) : ‖v - 1‖ < 1 := by
  obtain ⟨w, p, -, q⟩ := exists_inverse_norm_le_one h
  obtain rfl : w = v := by rw [← mul_one w, ← e, ← mul_assoc, mul_eq_one_comm.1 p, one_mul]
  rw [norm_sub_rev, show 1 - w = (u - 1) * w by rw [sub_mul, p, one_mul]]
  exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) q)).trans_lt h
variable (o : withinBounds D M ε) {A : SquareMatrix D.n ℚ_[l]} (h : IsNilpotent A)
def UniformBounds2 (b B : ℕ) : Subgroup (boundedSubgroup o) where
  carrier := {g | ∃ s, (‖s‖ ≤ (l : ℝ) ^ b ∧ ‖s‖ ≤ (l : ℝ) ^ B) ∧ ∀ t, ‖t‖ ≤ (l : ℝ) ^ B → ‖ex A (-t) * Q o g * ex A (s + t) - 1‖ < 1}
  one_mem' := ⟨0, by simp, fun t _ => by rw [map_one, mul_one, exp_mul_exp_of_add_eq_zero h (by ring), sub_self, norm_zero]; exact one_pos⟩
  mul_mem' := fun {g g'} ⟨s, p, q⟩ ⟨s', p', q'⟩ => ⟨s' + s, ⟨(norm_add_le_max _ _).trans (max_le p'.1 p.1),
    (norm_add_le_max _ _).trans (max_le p'.2 p.2)⟩, fun t m => by
      have := norm_mul_sub_one_lt_one (q t m) (q' (s + t) ((norm_add_le_max _ _).trans (max_le p.2 m)))
      rwa [← mul_assoc, ← mul_assoc, mul_assoc _ (ex A (s + t)), exp_mul_exp_of_add_eq_zero h (by ring), mul_one, mul_assoc _ (Q o g), ← map_mul,
        ← add_assoc] at this⟩
  inv_mem' := fun {g} ⟨s, p, q⟩ => ⟨-s, by simpa using p, fun t m => norm_inv_sub_one_lt_one (q (-s + t) ((norm_add_le_max _ _).trans
    (max_le (by simpa using p.2) m))) (by
      rw [← mul_assoc, ← mul_assoc, mul_assoc _ (ex A (s + _)), exp_mul_exp_of_add_eq_zero h (by ring), mul_one, mul_assoc _ (Q o g), ← map_mul,
        mul_inv_cancel, map_one, mul_one, exp_mul_exp_of_add_eq_zero h (by ring)])⟩
theorem mem_uniform_bounds_spec {g : boundedSubgroup o} (m : g ∈ UniformBounds2 o h b B) : ∃ s, ‖s‖ ≤ (l : ℝ) ^ b ∧ ‖s‖ ≤ (l : ℝ) ^ B ∧ ‖Q o g * ex A s - 1‖ < 1 :=
  m.imp fun s p => ⟨p.1.1, p.1.2, by simpa [ex_zero] using p.2 0 (by simp)⟩
theorem exists_separated_family_in_ball (haStep : ArithmeticElementsLiftToSiegel) (c : SourceSlot D) (M0 : 0 < M) {Z : Vec2 D.n ℚ_[l]} (z : ε *ᵥ Z = Z) (h : IsNilpotent (ad D.L ℚ_[l] Z)) (z0 : Z ≠ 0) :
    ∃ c : ℕ, ∀ b B, b + c ≤ B → ∃ α : Fin (l ^ b) → boundedSubgroup o, (∀ j, α j ∈ UniformBounds2 o h (b + c) B) ∧
      ∀ j j', α j * (α j')⁻¹ ∈ DominatesLogIterates o 1 → j = j' := by
  obtain ⟨c₀, e₀⟩ := norm_exp_nilpotent_le_pow h
  obtain ⟨c₁, e₁⟩ := exp_bounded_param_bound h fun e => z0 (ad_injective D.mem (e.trans (map_zero (adLinear D.L ℚ_[l])).symm))
  have p0 := zero_lt_one.trans (one_lt_prime_real2 (l := l))
  have hAdMulEq : ad D.L ℚ_[l] Z * (1 - ε) = 0 := ext_iff_mulVec.2 fun x => by
    rw [mul_sub, mul_one, ← o.pl.1.2.1, sub_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm, mulVec_neg, mulVec_mulVec, o.pl.1.2.1, ← mulVec_mulVec, z,
      sub_self, zero_mulVec]
  have k1_2 : ∀ s, ex (ad D.L ℚ_[l] Z) s * (1 - ε) = 1 - ε := fun s => by rw [exp_nilpotent_mul_of_sq_zero h (by rw [hAdMulEq, mul_zero]), hAdMulEq, smul_zero, add_zero]
  have k2 : ∀ B s, ‖s‖ ≤ (l : ℝ) ^ B → ∃ g : boundedSubgroup o, ∀ t, ‖t‖ ≤ (l : ℝ) ^ B →
      ‖ex (ad D.L ℚ_[l] Z) (-t) * Q o g * ex (ad D.L ℚ_[l] Z) (s + t) - 1‖ < 1 := fun B s p => by
    obtain ⟨R, hRPos, hR⟩ : ∃ R > 0, ∀ s, ‖s‖ ≤ (l : ℝ) ^ B → ‖ex (ad D.L ℚ_[l] Z) s‖ ≤ R := ⟨_, by positivity, e₀ B⟩
    have e : ad D.L ℚ_[l] (-s • Z) = -s • ad D.L ℚ_[l] Z := map_smul (adLinear D.L ℚ_[l]) _ _
    obtain ⟨α, m, q⟩ := haStep D l M (-s • Z) c M0 o.hCoprime22 (e ▸ h.smul _) (2 * R * R)⁻¹ (by positivity)
    rw [e] at q
    have k : ∀ t, ‖t‖ ≤ (l : ℝ) ^ B → ‖ex (ad D.L ℚ_[l] Z) (-t) * ratMatrixCastHom ℚ_[l] α * ex (ad D.L ℚ_[l] Z) (s + t) - 1‖ < 1 := fun t x => by
      rw [← exp_mul_exp_of_add_eq_zero h (show -t + -s + (s + t) = 0 by ring), ex_add h (-t), ← sub_mul, ← mul_sub]
      refine (norm_mul₃_le.trans (mul_le_mul (mul_le_mul (hR _ (by rwa [norm_neg])) ((norm_lt_iff_entries (by positivity)).2 q).le (norm_nonneg _) hRPos.le)
        (hR _ ((norm_add_le_max _ _).trans (max_le p x))) (norm_nonneg _) (by positivity))).trans_lt ?_
      field_simp; norm_num
    have i : ratMatrixCastHom ℚ_[l] α * ratMatrixCastHom ℚ_[l] α⁻¹ = 1 := by rw [← map_mul, mul_nonsing_inv _ (isUnit_det_of_basisChange (equivariant_of_mem_congruenceSet m)), map_one]
    have y := k 0 (by simp)
    have y' := k (-s) (by rwa [norm_neg])
    rw [neg_zero, ex_zero, one_mul, add_zero] at y
    rw [neg_neg, add_neg_cancel, ex_zero, mul_one] at y'
    replace y' := norm_inv_sub_one_lt_one y' (v := ratMatrixCastHom ℚ_[l] α⁻¹ * ex (ad D.L ℚ_[l] Z) (-s)) (by
      rw [← mul_assoc, mul_assoc _ _ (ratMatrixCastHom _ α⁻¹), i, mul_one, exp_mul_exp_of_add_eq_zero h (by ring)])
    obtain ⟨g, rfl⟩ := mk o ((mem_boundedSet_iff o.pl).2 ⟨m, by
      rw [o.stabilizer_proj_eq_of_cond_indep m, ← k1_2 s, ← mul_assoc]; exact (norm_mul_le _ _).trans (mul_le_one₀ (norm_le_one_of_near_one y) (norm_nonneg _) (norm_one_sub_le_one o.pl)), by
      rw [o.stabilizer_proj_eq_of_cond_indep (inv_mem_uniform m), ← k1_2 (-s), ← mul_assoc]; exact (norm_mul_le _ _).trans (mul_le_one₀ (norm_le_one_of_near_one y') (norm_nonneg _) (norm_one_sub_le_one o.pl))⟩)
    exact ⟨g, k⟩
  refine ⟨c₁, fun b B e => ?_⟩
  have nz : ∀ z : ℤ, ‖(z : ℚ_[l]) / l ^ (b + c₁)‖ = ‖(z : ℚ_[l])‖ * l ^ (b + c₁) := fun z => by
    rw [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
  have n1 : ∀ z : ℤ, ‖(z : ℚ_[l]) / l ^ (b + c₁)‖ ≤ l ^ (b + c₁) := fun z =>
    (nz z).trans_le (mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one z))
  choose g hg using fun j : Fin (l ^ b) => k2 B _ ((n1 j).trans (pow_le_pow_right₀ one_lt_prime_real2.le e))
  refine ⟨g, fun j => ⟨_, ⟨n1 j, (n1 j).trans (pow_le_pow_right₀ one_lt_prime_real2.le e)⟩, hg j⟩, fun j j' m => ?_⟩
  have y := hg j 0 (by simp)
  have y' := hg j' 0 (by simp)
  rw [neg_zero, ex_zero, one_mul, add_zero] at y y'
  have := e₁ (-(((j : ℤ) : ℚ_[l]) / l ^ (b + c₁)) + ((j' : ℤ) : ℚ_[l]) / l ^ (b + c₁)) (by
    have := norm_le_one_of_near_one (norm_mul_sub_one_lt_one (norm_mul_sub_one_lt_one (norm_inv_sub_one_lt_one y (v := ex _ (-_) * Q o (g j)⁻¹) (by
      rw [← mul_assoc, mul_assoc (Q o _), exp_mul_exp_of_add_eq_zero h (add_neg_cancel _), mul_one, ← map_mul, mul_inv_cancel, map_one]))
      ((mem_levelSubgroup_iff_norm.1 m).trans_lt (inv_lt_one_of_one_lt₀ (by simpa using one_lt_prime_real2 (l := l))))) y')
    rwa [mul_assoc _ (Q o (g j)⁻¹), ← map_mul, inv_mul_cancel_left, ← mul_assoc, mul_assoc _ (Q o (g j')⁻¹), ← map_mul,
      inv_mul_cancel, map_one, mul_one, ← ex_add h] at this)
  rw [neg_add_eq_sub, ← sub_div, ← Int.cast_sub, nz, pow_add, ← mul_assoc, mul_le_iff_le_one_left (by positivity),
    ← le_div_iff₀ (by positivity), one_div, ← inv_pow, ← Padic.norm_p (p := l)] at this
  have := Int.eq_zero_of_abs_lt_dvd (coordWeight this) (by
    have := j.2; have := j'.2
    rw [← Nat.cast_pow, abs_lt]; omega)
  omega
theorem expTower (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (ch : FunctionalTranscendence.PeriodCoordinateTopology) (hDistLe6 : ThetaBaseExistence) (al : ThetaAlgebraicityFromTorsion) (n1 : hNPos4) (tensor2 : ModelDimensionFormula) (M0 : 0 < M) (hCubeMul : 3 ∣ M * l) :
    ∃ T : AuxiliaryBounds (boundedSubgroup o) (Vec2 D.n ℝ), T.Ω = D.X ∧ T.normFiltration = normFiltration o ∧ ∀ a, T.Γ a = DominatesLogIterates o (a + 1) ∧ T.F a = modularFormSet D (D.level2 (M * l ^ (a + 1))) ∧
      T.IsIrreducibleClosed a T.Ω ∧ T.complexDimension2 a T.Ω = W.domainComplexDimension D := by
  obtain ⟨c, -⟩ := ch D
  have m0 : ∀ a, 0 < M * l ^ (a + 1) := fun a => Nat.mul_pos M0 (pow_pos integerLogHeight _)
  have base_ad_cube_mul_vec : ∀ a, 3 ∣ M * l ^ (a + 1) := fun a => hCubeMul.trans (mul_dvd_mul_left _ (dvd_pow_self _ a.succ_ne_zero))
  choose r θ 𝒯 b using fun a => hDistLe6 D _ (m0 a) (base_ad_cube_mul_vec a)
  choose k G using fun a => OrbitClosuresAndStabilizers.exists_graded_framework (b a)
  have e : ∀ (g : boundedSubgroup o) γ, castMap2 γ = g.1.1 → (∀ x, g • x = act2 γ x) ∧ (realMatrix g.1.1).map Complex.ofReal = γ.1.map Int.cast := fun g γ p =>
    ⟨fun x => (congrArg (reindexRat · x) p).symm.trans (actOn_intCast_eq_arithmeticAction γ x), p ▸ Matrix.ext fun _ _ => by simp [realMatrix, castMap2]⟩
  have F : ∀ a, automorphicFunctions D.X (fun g : boundedSubgroup o => D.idx5 ((realMatrix g.1.1).map Complex.ofReal)) (EntrywiseAnalyticAt.P.relMatrix D) (DominatesLogIterates o a) = modularFormSet D (D.level2 (M * l ^ a)) := fun a =>
    funext fun k => Set.ext fun f => and_congr_right fun _ => ⟨fun p γ m x q => by
      obtain ⟨g, u, v⟩ := exists_mem_levelSubgroup_of_principal (o := o) m
      rw [← (e g γ v.symm).1, ← (e g γ v.symm).2]; exact p g u x q, fun p g m x q => by
      obtain ⟨γ, u, v⟩ := mem_levelSubgroup_iff.1 m
      beta_reduce; rw [(e g γ v).1, (e g γ v).2]; exact p γ u x q⟩
  refine ⟨⟨D.X, fun a => DominatesLogIterates o (a + 1), normFiltration o, _, EntrywiseAnalyticAt.P.relMatrix D, r, θ, 𝒯, k, fun g x => mapsTo2 (first_joint_of_inputs g), fun g h x m =>
    (spliceComm cn (isGood_realMatrix_of_rational (first_joint_of_inputs h)) m).imp_right fun p => Eq.trans ?_ (p _), fun a b e g m => ?_, fun _ _ => levelSubgroup_subset_unitBall, fun _ _ => inv_mem_centralizer,
    fun _ _ _ p _ => mul_mem_normBall_add p, exists_mem_filtration, fun r a b e g p _ => conj_mem_levelSubgroup_of_normBall (by omega) p, fun r a => finite_cover_normBall_by_levels r _, fun g m x p q => ?_,
    fun g k f => slash_mem_growthFunctions cn cayley_param_bijection lie_domain_chart_structure c (isGood_realMatrix_of_rational (first_joint_of_inputs g)), fun a => (F _).symm ▸ G a, fun a x p y q u => ?_, n1, tensor2⟩,
    rfl, rfl, fun a => ⟨rfl, F _, ?_⟩⟩
  · exact congrArg (D.idx5 · x) ((congrArg (Matrix.map · Complex.ofReal) (ratMatrixToReal_mul _ _)).trans (Matrix.map_mul (f := Complex.ofRealHom)))
  · simpa using conj_mem_levelSubgroup_of_normBall (a := a + 1) (by omega) (levelSubgroup_subset_unitBall (one_mem (DominatesLogIterates o 0))) m
  · obtain ⟨γ, u, v⟩ := mem_levelSubgroup_iff.1 m
    rw [OrbitClosuresAndStabilizers.eq_of_action_eq (roundedWeight_le_scaled (base_ad_cube_mul_vec 0) u) (one_mem _) p (by rw [← (e g γ v).1, q, EntrywiseAnalyticAt.P.arithmeticAction_one_apply])] at v
    exact Subtype.ext (Units.ext (v.symm.trans cast_integral_matrix_one))
  · obtain ⟨γ, v, w⟩ := ((b a).sep x p y q).1 u
    obtain ⟨g, s, t⟩ := exists_mem_levelSubgroup_of_principal (o := o) v
    exact ⟨g, s, w.trans ((e g γ t.symm).1 x).symm⟩
  · have t := al D _ _ _ _ (m0 a) (base_ad_cube_mul_vec a) (b a) ⊤ D.y₀ ⟨EntrywiseAnalyticAt.P.base_point_mem_domain, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩
    rwa [show orbitSet (D.level2 _) (D.subspaceSlice ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact action_mem_domain2 g n.1)
      fun y n => OrbitClosuresAndStabilizers.mem_orbit_self2 ⟨n, mem_realSpan_top⟩, Datum2.hFinMod, inf_eq_right.2 fun _ _ => mem_realSpan_top] at t
theorem gammaOrbit_eq (W : Set (Vec2 D.n ℝ)) : hbMem (DominatesLogIterates o a) W = orbitSet (D.level2 (M * l ^ a)) W := Set.ext fun _ =>
  ⟨fun ⟨g, m, x, p, e⟩ => let ⟨γ, u, v⟩ := mem_levelSubgroup_iff.1 m; ⟨γ, u, x, p, e.trans ((congrArg (reindexRat · x) v).symm.trans (actOn_intCast_eq_arithmeticAction γ x))⟩,
    fun ⟨γ, m, x, p, e⟩ => let ⟨g, u, v⟩ := exists_mem_levelSubgroup_of_principal (o := o) m; ⟨g, u, x, p, e.trans ((congrArg (reindexRat · x) v).trans (actOn_intCast_eq_arithmeticAction γ x)).symm⟩⟩

theorem algRoot (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (ch : FunctionalTranscendence.PeriodCoordinateTopology) (hDistLe6 : ThetaBaseExistence) (al : ThetaAlgebraicityFromTorsion) (n1 : hNPos4) (k1_2 : AdjointPairs) (k2 : OperatorAnticommutators) (tensor2 : ModelDimensionFormula) (sp : LinearGroup.BoundedSymplecticDiagonalization) (haStep : ArithmeticElementsLiftToSiegel)
    (ul : E7.CongruenceElementsCommuteWithEndos) (hOrbit6 : FiniteDegreeClosureCardBound) (hModelInput9 : ThetaAdditionFormula) (bdd : BoundedLevelDescent) : NilpotentFlowVanishingBound := by
  intro D l _ M ε hEps hCubeMul co hZeroAddShift pl Z w r z Δ E hx hTrace z0 h
  have o : withinBounds D M ε := ⟨co, pl, ul D l M Fact.out hCubeMul co⟩
  have hTwoLeL := (Fact.out : l.Prime).two_le
  obtain ⟨T, t1, t2, hTSpec⟩ := expTower o cn ch hDistLe6 al n1 tensor2 (by omega) hZeroAddShift
  obtain ⟨c, fx⟩ := LAdicBoundedSubgroup.smul_up_eq_self (o := o) hx
  obtain ⟨S, hS⟩ := T.fin c 0
  obtain ⟨c₀, e₀⟩ := norm_exp_nilpotent_le_pow h
  obtain ⟨c₁, e₁⟩ := exists_separated_family_in_ball o haStep (hNormHeight2 sp hEps) (by omega) hTrace h z0
  have m0 : ∀ a, 0 < M * l ^ (a + 1) := fun a => by positivity
  have hMemF : ∀ k f, D.IsAutomorphicForm 3 k f → f ∈ T.F 0 k := fun k f p => (hTSpec 0).2.1 ▸ OrbitClosuresAndStabilizers.weighted_sections_antitone (roundedWeight_le_scaled (by simpa using hZeroAddShift)) p
  have hEPos := E.pos.2.2.2.1
  have hApprox : hApprox14 T z w := ⟨hEPos, fun i => hMemF _ _ (E.coordForm i), fun y n => Function.ne_iff.1 fun e : z y = 0 => (E.exists_uniform_bound8 y (t1 ▸ n)).elim
    fun a h => h.1 (by rw [e, dotProduct_zero]), fun a k f p => by
      rw [(hTSpec a).2.1] at p
      exact t1 ▸ (E.int _ k f (m0 a) p).imp fun P u => ⟨u.1, fun m => (u.2.1 m).1, u.2.2⟩,
    fun _ _ _ _ _ _ _ _ _ _ G i v w a _ b c => HodgeDecomposition.exists_indep_subcoords_of_integral G i v w a b c, k1_2, k2⟩
  have hTransfer : ∀ a W, T.IsIrreducibleClosed a W → IsIrreducibleClosed D (M * l ^ (a + 1)) W := fun a W s => by
    have : ∀ Y, Siegel2.F.Closed2 D.X {f | ∃ k, D.IsAutomorphicForm (M * l ^ (a + 1)) k f} Y ↔ T.approxClosure a Y := fun Y => by
      rw [AuxiliaryBounds.approxClosure_iff, OrbitClosuresAndStabilizers.closed_iff, (hTSpec a).2.1, t1]
      exact and_congr_right fun _ => forall₃_congr fun _ _ _ => ⟨fun ⟨f, ⟨k, p⟩, q⟩ => ⟨k, f, p, q⟩, fun ⟨k, f, p, q⟩ => ⟨f, ⟨k, p⟩, q⟩⟩
    exact ⟨(this _).2 s.1, s.2.1, fun Y Y' p q => s.2.2 Y Y' ((this _).1 p) ((this _).1 q)⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * S.card * ((W.domainComplexDimension D).factorial * (2 * w + 1) ^ W.domainComplexDimension D) * Δ * M ^ D.n ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = K + (4 * c₀ + 1) * D.n ^ 2 + W.domainComplexDimension D ^ 2 + c₁ + 1 := ⟨_, rfl⟩
  refine ⟨(l + (1 + 2 * w)) * C ^ (W.domainComplexDimension D + 1), fun y v f B gy hf ⟨x, x1, hxEq⟩ hfBound => ?_⟩
  obtain ⟨m, m1, hLtPow, base_ad_cube_mul_vec⟩ : ∃ m, 0 < m ∧ (v + w) * w + 1 < l ^ m ∧ l ^ m ≤ (v + 2) ^ (l + (1 + 2 * w)) := by
    refine ⟨_, Nat.succ_pos _, Nat.lt_pow_succ_log_self hTwoLeL _, ?_⟩
    have p : ∀ k, k + 1 ≤ (v + 2) ^ k := fun k => Nat.lt_pow_self (by omega)
    rw [Nat.pow_succ', pow_add, pow_add, pow_one, two_mul, pow_add]
    exact Nat.mul_le_mul (by linarith [p l]) ((Nat.pow_log_le_self _ (by omega)).trans (le_trans (by nlinarith [Nat.zero_le (v * w * w)])
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (p w) (p w)))))
  rw [pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left base_ad_cube_mul_vec _)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right integerLogHeight (not_lt.1 fun lt => ?_)
  have hMono : Monotone fun i => m * C ^ i := fun _ _ e => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) e)
  obtain ⟨j, hjNe⟩ := hApprox.ne x (t1 ▸ x1)
  obtain ⟨i, id, H⟩ := exists_level_card_bound hApprox (t2 ▸ fx) hS hOrbit6 (d := W.domainComplexDimension D) (Δ := fun a => Δ * (M * l ^ (a + 1)) ^ D.n ^ 2) (ℓ := fun i => c₀ * (m * C ^ i + 1))
    (U := fun i => UniformBounds2 o h (m * C ^ i) B) (y := y) (fun a R d C Y e δ => OrbitClosuresAndStabilizers.group_compatibility_of_lifts hModelInput9 (T.hFinMod a) R)
    (fun a => ⟨(hTSpec a).2.2.1, (hTSpec a).2.2.2, fun k f p => by_contra fun n => by
      rw [(hTSpec a).2.1] at p
      rw [t1] at n
      exact (E.dim _ k _ f (m0 a) p (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
        (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt
        (Nat.lt_succ_self _)⟩)
    (fun a b e g p => p.imp fun s q => ⟨⟨q.1.1.trans (pow_le_pow_right₀ one_lt_prime_real2.le (hMono e)), q.1.2⟩, q.2⟩) (fun i g p => by
      have k : ∀ g ∈ UniformBounds2 o h (m * C ^ i) B, ‖Q o g‖ ≤ (l : ℝ) ^ (c₀ * (m * C ^ i + 1)) := fun g p => by
        obtain ⟨s, u, -, t⟩ := mem_uniform_bounds_spec o h p
        rw [← mul_one (Q o g), ← exp_mul_exp_of_add_eq_zero h (add_neg_cancel s), ← mul_assoc]
        exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_near_one t)).trans (e₀ _ _ (by rwa [norm_neg])))
      exact t2 ▸ ⟨k g p, k _ (inv_mem p)⟩)
    ((T.hFinMod 0).inducedMap.mul _ _ _ (hMemF _ _ hf) _ (hApprox.coordForm j)) (by omega) ⟨x, t1 ▸ x1, mul_ne_zero hxEq hjNe⟩ (t1 ▸ gy.1) (fun g p =>
      let ⟨s, _, u, t⟩ := mem_uniform_bounds_spec o h p; mul_eq_zero_of_left (hfBound s _ g.2.1 u ((norm_lt_iff_entries one_pos).1 t)) _) fun g a W s p n => by
      obtain ⟨r, q⟩ := (boundedStepSet_iff_normBall (o := o)).1 (bdd D l M ε hEps hCubeMul co hZeroAddShift pl _ a W (generalPosition_smul g gy) (hTransfer a W s) p (t1 ▸ n))
      refine ⟨r, fun α N B e s' u u' t => t2 ▸ q α ⟨N - a, B, ?_, ?_, Set.image_subset_iff.2 t⟩⟩
      · rw [show a + 1 + (N - a) = N + 1 by omega]; exact hTransfer N B s'
      · rw [← gammaOrbit_eq o, ← (hTSpec a).1]
        exact Set.Subset.antisymm ((orbit_subset_orbit le_rfl (u.trans subset_gammaOrbit2)).trans (AuxiliaryBounds.gammaOrbit_subset_of_closed s.1)) u'
  obtain ⟨b, hb⟩ : ∃ b, b = m * C ^ i := ⟨_, rfl⟩
  have hmLeB : m ≤ b := hb ▸ Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  obtain ⟨b', e⟩ : ∃ b', b * C = (K + (2 * (c₀ * (b + 1)) + 1) * D.n ^ 2 + m * W.domainComplexDimension D ^ 2 + b') + c₁ := by
    obtain ⟨b', e⟩ := Nat.exists_eq_add_of_le (show K + (2 * (c₀ * (b + 1)) + 1) * D.n ^ 2 + m * W.domainComplexDimension D ^ 2 + c₁ ≤ b * C by
      have := Nat.mul_le_mul_right (D.n ^ 2) (show 2 * (c₀ * (b + 1)) + 1 ≤ b * (4 * c₀ + 1) by nlinarith)
      have := Nat.mul_le_mul_right (W.domainComplexDimension D ^ 2) hmLeB
      have := Nat.le_mul_of_pos_left (K + c₁) (show 0 < b by omega)
      rw [hC]; nlinarith)
    exact ⟨b', by omega⟩
  have e' : m * C ^ (i + 1) = b * C := by rw [hb, pow_succ, mul_assoc]
  obtain ⟨α, a1, a2⟩ := e₁ _ B ((e'.trans e).ge.trans ((hMono (Nat.succ_le_succ id)).trans lt.le))
  refine (H _ α (by rwa [e', e]) (by rwa [(hTSpec 0).1])).not_gt ?_
  calc _ = K * l ^ ((2 * (c₀ * (b + 1)) + 1) * D.n ^ 2) * ((v + w) * w + 1) ^ W.domainComplexDimension D ^ 2 := by rw [hK, ← hb, mul_pow, pow_mul]; ring
    _ < l ^ K * l ^ ((2 * (c₀ * (b + 1)) + 1) * D.n ^ 2) * (l ^ m) ^ W.domainComplexDimension D ^ 2 := Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self hTwoLeL) (by positivity)) (Nat.pow_le_pow_left hLtPow.le _) (by positivity)
    _ ≤ _ := by rw [← pow_mul, ← pow_add, ← pow_add]; exact Nat.pow_le_pow_right integerLogHeight (Nat.le_add_right _ _)

end PureShimura2.GeometricPointStabilizers.NilpotentPadicOrbits
