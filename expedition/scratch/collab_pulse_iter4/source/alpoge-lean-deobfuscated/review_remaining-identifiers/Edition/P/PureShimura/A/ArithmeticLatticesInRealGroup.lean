/- Reading edition
Defines real congruence and arithmetic subgroups inside the framework group, relates them
to rational matrices, proves finite index and conjugation absorption, and bounds
fundamental domain volume through covering multiplicities.
-/

import P.PureShimura.S.SteinbergRelationsAndPadicApproximation
import P.PureShimura.M.MatrixAbsSumNormBounds
import P.PureShimura.R.RepresentationCountingProof
import P.PureShimura.C.ComponentGroupInvariantMeasure
import P.PureShimura.P.PeriodDomainEquivalence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.M
open Matrix Filter Topology PureShimura2.L PureShimura2.E PureShimura2.E.TorsionApproximation MeasureTheory
open W (FrameworkConditions realSquareMatrix approxClosure)
variable {D : Datum2} {r : ℕ} [hr : Fact r.Prime] [gp : Fact QuadraticFieldExtensionBound] {y : Vec2 D.n ℝ}

variable (D) in
def congruenceSubgroupReal (M : ℕ) : Subgroup (ComponentGroup D) where
  carrier := {g | ∃ γ ∈ D.level2 M, g.1 = hgZero2 ℝ γ}
  one_mem' := ⟨1, one_mem _, cast_integral_matrix_one.symm⟩
  mul_mem' := fun ⟨γ, a, e⟩ ⟨δ, b, f⟩ => ⟨γ * δ, mul_mem a b, (congrArg₂ (· * ·) e f).trans (cast_integral_matrix_mul γ δ).symm⟩
  inv_mem' := fun ⟨γ, a, e⟩ => ⟨γ⁻¹, inv_mem a, inv_eq_right_inv (e ▸ (cast_integral_matrix_inv_products γ).1)⟩
variable (D r) in
def arithmeticSubgroupReal : Subgroup (ComponentGroup D) where
  carrier := {g | ∃ α ∈ UniformResiduesBelowDepth D r 3, g.1 = realMatrix α}
  one_mem' := ⟨_, intCast_mem_residues_of_congruence hr.1.pos (one_mem _), ((LevelThreeApproximation.ratCast_intCast_eq_cast 1).trans cast_integral_matrix_one).symm⟩
  mul_mem' := fun ⟨α, a, e⟩ ⟨β, b, f⟩ => ⟨α * β, mul_mem18 a b, (congrArg₂ (· * ·) e f).trans (ratMatrixToReal_mul α β).symm⟩
  inv_mem' := fun ⟨α, a, e⟩ => (exists_inverse_mem a).imp fun β h => ⟨h.1, inv_eq_right_inv (by rw [e, ← ratMatrixToReal_mul, h.2, realMatrix_one])⟩
theorem isAut_unipotent_real (g : ComponentGroup D) : EntrywiseAnalyticAt.hasFamilySizeWithAdvice D g.1 := ((gp.out D).2.2.1 g.1 g.2).1
theorem domainPairMatrix_invariant (g : ComponentGroup D) (y v : Vec2 D.n ℝ) : hPolar D (g.1 *ᵥ y) (g.1 *ᵥ v) = hPolar D y v := by
  rw [hPolar, FinitenessEstimates.encodedChartWitness.twistedKillingForm_action_invariant (isAut_unipotent_real g).1, (FinitenessEstimates.encodedChartWitness.inv_mulVec_mulVec_cancel (isAut_unipotent_real g).1 v).1, hPolar]
theorem derivation_invariant_under_aut (g : ComponentGroup D) (y x : Vec2 D.n ℝ) : domainSeparation D (g.1 *ᵥ y) (g.1 *ᵥ x) = domainSeparation D y x := by rw [domainSeparation, ← mulVec_sub, domainPairMatrix_invariant, domainSeparation]
theorem exists_rational_hom_of_arithmetic (hu : ∀ α ∈ UniformResiduesBelowDepth D r 3, realSquareMatrix α ∈ FrameworkConditions D) : ∃ a : arithmeticSubgroupReal D r →* SquareMatrix D.n ℚ, (∀ δ, realMatrix (a δ) = δ.1.1) ∧
    (∀ α, α ∈ UniformResiduesBelowDepth D r 3 ↔ ∃ δ, a δ = α) ∧ ∀ M δ, δ.1 ∈ congruenceSubgroupReal D M ↔ ∃ γ ∈ D.level2 M, queryKey γ = a δ := by
  have i : Function.Injective (realMatrix : SquareMatrix D.n ℚ → _) := Matrix.map_injective Rat.cast_injective
  choose a a1 a2 using fun δ : arithmeticSubgroupReal D r => δ.2
  exact ⟨⟨⟨a, i ((a2 1).symm.trans realMatrix_one.symm)⟩, fun δ δ' => i (by rw [ratMatrixToReal_mul, ← a2, ← a2, ← a2]; rfl)⟩, fun δ => (a2 δ).symm,
    fun α => ⟨fun m => ⟨⟨⟨_, hu α m⟩, α, m, rfl⟩, i (a2 _).symm⟩, fun ⟨δ, e⟩ => e ▸ a1 δ⟩, fun M δ => exists_congr fun γ =>
      and_congr_right' ⟨fun e => i ((LevelThreeApproximation.ratCast_intCast_eq_cast γ).trans (e.symm.trans (a2 δ))), fun e =>
        (a2 δ).trans ((congrArg realMatrix e).symm.trans (LevelThreeApproximation.ratCast_intCast_eq_cast γ))⟩⟩
theorem congruence_le_of_dvd {M : ℕ} (h : 3 ∣ M) : congruenceSubgroupReal D M ≤ arithmeticSubgroupReal D r := fun _ ⟨γ, a, e⟩ =>
  ⟨_, intCast_mem_residues_of_congruence hr.1.pos (roundedWeight_le_scaled h a), e.trans (LevelThreeApproximation.ratCast_intCast_eq_cast γ).symm⟩
theorem castIntegral_mem_framework_of_congruence (hu : ∀ α ∈ UniformResiduesBelowDepth D r 3, realSquareMatrix α ∈ FrameworkConditions D) {γ} (m : γ ∈ D.level2 3) : hgZero2 ℝ γ ∈ FrameworkConditions D :=
  LevelThreeApproximation.ratCast_intCast_eq_cast (K := ℝ) γ ▸ hu _ (intCast_mem_residues_of_congruence hr.1.pos m)
theorem relIndex_ne_zero_and_conj_absorb (hPowLe45 : 3 < r) (hu : ∀ α ∈ UniformResiduesBelowDepth D r 3, realSquareMatrix α ∈ FrameworkConditions D) (j : ℕ) : (congruenceSubgroupReal D (3 * r ^ j)).relIndex (congruenceSubgroupReal D 3) ≠ 0 ∧
    ∀ α ∈ arithmeticSubgroupReal D r, ∃ i, ∀ γ ∈ congruenceSubgroupReal D (3 * r ^ i), α⁻¹ * γ * α ∈ congruenceSubgroupReal D (3 * r ^ j) := by
  refine ⟨?_, fun α m => ?_⟩
  · let ψ : D.level2 3 →* ComponentGroup D := ⟨⟨fun γ => ⟨_, castIntegral_mem_framework_of_congruence hu γ.2⟩, Subtype.ext cast_integral_matrix_one⟩, fun _ _ => Subtype.ext (cast_integral_matrix_mul _ _)⟩
    have : NeZero (3 * r ^ j) := ⟨(mul_pos three_pos (pow_pos hr.1.pos j)).ne'⟩
    rw [show congruenceSubgroupReal D 3 = Subgroup.map ψ ⊤ from Subgroup.ext fun g => ⟨fun ⟨γ, a, e⟩ => ⟨⟨γ, a⟩, trivial, Subtype.ext e.symm⟩,
      fun ⟨γ, _, e⟩ => ⟨γ, γ.2, (congrArg Subtype.val e).symm⟩⟩, ← Subgroup.relIndex_comap, Subgroup.relIndex_top_right]
    refine (Subgroup.finiteIndex_of_le (H := ((Units.map (domainActionMatrix (ZMod (3 * r ^ j))).toMonoidHom).comp (D.level2 3).subtype).ker)
      (K := (congruenceSubgroupReal D (3 * r ^ j)).comap ψ) fun γ e => ⟨γ, ((canonical_heights_holds3 D _).1 _).2 ⟨(((canonical_heights_holds3 D 3).1 _).1 γ.2).1, fun p q => ?_⟩, rfl⟩).index_ne_zero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ ((map_sub (domainActionMatrix (ZMod (3 * r ^ j))) γ.1.1 1).trans
      (sub_eq_zero.2 ((congrArg Units.val e).trans (map_one _).symm))) p q)
  obtain ⟨a, -, a2, a3⟩ := exists_rational_hom_of_arithmetic hu
  obtain ⟨δ, rfl⟩ : ∃ δ : arithmeticSubgroupReal D r, δ.1 = α := ⟨⟨α, m⟩, rfl⟩
  refine (eventually_norm_pow_mul_lt (l := r) (‖ratMatrixCastHom ℚ_[r] (a δ⁻¹)‖ * ‖ratMatrixCastHom ℚ_[r] (a δ)‖) (pow_pos (hrZeroCond (l := r)) j)).exists.imp fun i l γ g => ?_
  obtain ⟨ε, rfl⟩ : ∃ ε : arithmeticSubgroupReal D r, ε.1 = γ := ⟨⟨γ, congruence_le_of_dvd (dvd_mul_right _ _) g⟩, rfl⟩
  obtain ⟨γ', b, e⟩ := (a3 _ ε).1 g
  refine (a3 _ (δ⁻¹ * ε * δ)).2 (exists_congruence_preimage_of_close hPowLe45 ((a2 _).2 ⟨_, rfl⟩) (lt_of_le_of_lt (show ‖ratMatrixCastHom ℚ_[r] _ - 1‖ ≤ _ from ?_) l))
  have k : ratMatrixCastHom ℚ_[r] (a δ⁻¹) * ratMatrixCastHom ℚ_[r] (a δ) = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  replace b : ‖ratMatrixCastHom ℚ_[r] (a ε) - 1‖ ≤ _ := e ▸ norm_sub_one_le_of_mem_congruence b
  rw [map_mul, map_mul, map_mul, map_mul, mul_left_comm, ← mul_assoc]
  generalize ratMatrixCastHom ℚ_[r] (a δ⁻¹) = X, ratMatrixCastHom ℚ_[r] (a ε) = Y, ratMatrixCastHom ℚ_[r] (a δ) = W at k b ⊢
  rw [show X * Y * W - 1 = X * (Y - 1) * W by rw [mul_sub, sub_mul, mul_one, k]]
  exact norm_mul_le_of_le (norm_mul_le_of_le le_rfl b) le_rfl

instance : SecondCountableTopology (ComponentGroup D) :=
  have : SecondCountableTopology (SquareMatrix D.n ℝ) := inferInstanceAs (SecondCountableTopology (Fin D.n → Fin D.n → ℝ))
  inferInstance
variable [MeasurableSpace (ComponentGroup D)] [BorelSpace (ComponentGroup D)] (ν : Measure (ComponentGroup D)) [ν.IsHaarMeasure]
omit hr in
theorem measure_le_of_norm_bound {N} (h : IsPlaneNorm (D.twistedKillingForm y) N) {B U : Set (ComponentGroup D)} {M R : ℕ} (M0 : 0 < M) (b : ∀ g ∈ B, PolynomialAction (D.twistedKillingForm y) R g.1 ∧ PolynomialAction (D.twistedKillingForm y) R g⁻¹.1)
    (u : ∀ g, N (g.1 - 1) ≤ D.n ^ 2 * R * (D.n ^ 2 * (M : ℝ)⁻¹) → g ∈ U) : ν B ≤ (((2 * (M * R) + 1) ^ D.n) ^ D.n : ℕ) * ν U := by
  obtain ⟨s, f, c, f1, f2⟩ := h.cell M R M0
  rw [← c, ← nsmul_eq_mul]
  refine (measure_mono (t := ⋃ a ∈ s, {g ∈ B | f g.1 = a}) fun g m => Set.mem_iUnion₂.2 ⟨_, (f1 _ (b g m).1).1, m, rfl⟩).trans
    ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_))
  obtain e | ⟨g, m, rfl⟩ := Set.eq_empty_or_nonempty {g ∈ B | f g.1 = a}
  · simp [e]
  refine (measure_mono (t := (g⁻¹ * ·) ⁻¹' U) fun k w => u (g⁻¹ * k) ?_).trans_eq (measure_preimage_mul ν g⁻¹ U)
  rw [show (g⁻¹ * k).1 - 1 = g⁻¹.1 * (k.1 - g.1) from (congrArg _ (congrArg Subtype.val (inv_mul_cancel g)).symm).trans (mul_sub _ _ _).symm]
  exact (h.mul _ _).trans (mul_le_mul (f1 _ (b g m).2).2 (f2 _ _ w.2) (h.nn _) (by positivity))
theorem exists_fundamentalDomain_volume_bound (hu : ∀ α ∈ UniformResiduesBelowDepth D r 3, realSquareMatrix α ∈ FrameworkConditions D) (hy : y ∈ D.X) [DiscreteTopology (congruenceSubgroupReal D 3)] {c V : ℕ} {p : ℕ → Vec2 D.n ℝ} {m : ℕ → ℕ}
    (v1 : ∀ y ∈ D.X, ∃ γ ∈ D.level2 3, ∃ i, 0 < m i ∧ approxClosure D 1 (act2 γ y) (p i))
    (v2 : ∀ i, p i ∈ D.X ∧ ∀ y, approxClosure D 1 y (p i) → m i ≤ {γ ∈ D.level2 3 | approxClosure D c (act2 γ y) (p i)}.encard)
    (v3 : ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ V) :
    ∃ F, IsFundamentalDomain (congruenceSubgroupReal D 3) F ν ∧ ν F ≤ ν {g | domainSeparation D y (g.1 *ᵥ y) ≤ c ^ 2} * V := by
  have cd : ∀ x, Continuous fun g : ComponentGroup D => domainSeparation D x (g.1 *ᵥ y) := fun x =>
    have := ((continuous_subtype_val (p := (· ∈ FrameworkConditions D))).matrix_mulVec (continuous_const (y := y))).sub (continuous_const (y := x))
    this.dotProduct (continuous_const.matrix_mulVec this)
  refine (hFundDomain _ ν _).imp fun F h => ⟨h.1, (h.2 (fun i => {g | approxClosure D 1 (g.1 *ᵥ y) (p i)}) (fun i => {g | 0 < m i ∧ domainSeparation D (p i) (g.1 *ᵥ y) ≤ c ^ 2})
    m (fun i => (MeasurableSet.const _).inter (isClosed_le (cd _) continuous_const).measurableSet) (fun g => ?_) fun i g b => ?_).trans ?_⟩
  · obtain ⟨γ, a, i, b, d⟩ := v1 _ ((isAut_unipotent_real g).2 y hy)
    exact ⟨⟨_, castIntegral_mem_framework_of_congruence hu a⟩, ⟨γ, a, rfl⟩, i, b, show approxClosure D 1 ((hgZero2 ℝ γ * g.1) *ᵥ y) _ from mulVec_mulVec y _ g.1 ▸ d⟩
  · obtain e | e := Nat.eq_zero_or_pos (m i)
    · simp [e]
    exact ((v2 i).2 _ b).trans (Function.Embedding.encard_le ⟨fun γ => ⟨⟨_, castIntegral_mem_framework_of_congruence hu γ.2.1⟩, ⟨γ, γ.2.1, rfl⟩, e,
      show domainSeparation D (p i) ((hgZero2 ℝ γ.1 * g.1) *ᵥ y) ≤ c ^ 2 by rw [← mulVec_mulVec]; exact γ.2.2.2⟩, fun a b e =>
        Subtype.ext (Units.ext (Matrix.map_injective (Int.cast_injective (α := ℝ)) (congrArg (·.1.1) e)))⟩)
  refine (ENNReal.tsum_le_tsum (g := fun i => ν {g | domainSeparation D y (g.1 *ᵥ y) ≤ c ^ 2} * ENNReal.ofReal (m i : ℝ)⁻¹) fun i => ?_).trans ?_
  · obtain e | e := Nat.eq_zero_or_pos (m i)
    · simp [e]
    obtain ⟨v, -, k, -⟩ := ((gp.out D).2.2.2.2 y hy).2.2.1 _ (v2 i).1
    obtain ⟨g, k⟩ : ∃ g : ComponentGroup D, p i = g.1 *ᵥ y := ⟨⟨_, (gp.out D).2.1 v⟩, k⟩
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 e), ENNReal.ofReal_natCast, ← div_eq_mul_inv, ← measure_preimage_mul ν g]
    exact ENNReal.div_le_div_right (measure_mono fun a b => by
      have : domainSeparation D (p i) ((g.1 * a.1) *ᵥ y) ≤ c ^ 2 := b.2
      rwa [k, ← mulVec_mulVec, derivation_invariant_under_aut] at this) _
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_sum]
  exact mul_le_mul_right (iSup_le fun s => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (v3 s)) _

end PureShimura2.SubdataAndModularForms.M
