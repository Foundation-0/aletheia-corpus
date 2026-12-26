/- Reading edition
Studies rational and integral matrix actions on real vectors, fixed spaces of element
pairs and stabilizer subgroups, and bounds orbit covers of fixed-point sets to derive the
fixed-point orbit bound.
-/

import P.PureShimura.A.ArithmeticGroupCellStatements
import P.PureShimura.S.SlashActionOnGrowthFunctions
import P.PureShimura.S.SliceDimensionAndCompatibilityBounds
import P.PureShimura.L.LatticeActionImages
import P.PureShimura.P.PoincareSeriesLocalApproximation

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.PadicLevelBounds.Ab
open Matrix
open L (harm hgZero2 canonical_heights_holds3)
open Transfer4 (Lower2 queryKey)
open W (reindexRat CoordinateRankEmbedding isIrreducibleDatum)
open GeometricPointStabilizers (GradingRep absoluteConstsBounded holdsAfterForwardStep leftKer extendedDegree modularFormSet fixedSubspace DimensionAtMost FixedPointDegreeSumBound ChartPointLiftsAlongMorphism ModularFormSpaceAxioms)
open EntrywiseAnalyticAt (ProjectiveThetaImageInvariance)
variable {D : Datum2} {Γ : Subgroup (IntGL D.n)} {M N d d' : ℕ} {x y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {a g : FiniteGrowthAlgebra D.n} {γ : IntGL D.n}
  {Ξ subXi : Set (Vec2 D.n ℝ)} {δ : FiniteGrowthAlgebra D.n × FiniteGrowthAlgebra D.n}

theorem reindexRat_mul (g h : FiniteGrowthAlgebra D.n) (y : Vec2 D.n ℝ) : reindexRat (g * h).1 y = reindexRat g.1 (reindexRat h.1 y) :=
  (congrArg (· *ᵥ y) (L.ratMatrixToReal_mul g.1 h.1)).trans (mulVec_mulVec _ _ _).symm
theorem reindexRat_one (y : Vec2 D.n ℝ) : reindexRat (1 : FiniteGrowthAlgebra D.n).1 y = y := (congrArg (· *ᵥ y) L.realMatrix_one).trans (one_mulVec y)
theorem reindexRat_inv_apply (g : FiniteGrowthAlgebra D.n) (y : Vec2 D.n ℝ) : reindexRat g⁻¹.1 (reindexRat g.1 y) = y := by rw [← reindexRat_mul, inv_mul_cancel, reindexRat_one]
theorem realMatrix_mappedLift (γ : IntGL D.n) : realMatrix (std_properties γ).1 = hgZero2 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem reindexRat_mappedLift (γ : IntGL D.n) (y : Vec2 D.n ℝ) : reindexRat (std_properties γ).1 y = act2 γ y := congrArg (· *ᵥ y) (realMatrix_mappedLift γ)
theorem first_joint_of_inputs (h : D.Hom D g.1) : D.EquivariantBasisChanges D g.1 := ⟨(rank_of_isUnit _ g.isUnit).trans (Fintype.card_fin _), rfl, h⟩
def FinitenessEstimates (D : Datum2) : Subgroup (FiniteGrowthAlgebra D.n) where
  carrier := {g | D.Hom D g.1}
  one_mem' := ⟨fun x => by simp, fun y m => Set.mem_of_eq_of_mem (reindexRat_one y) m⟩
  mul_mem' a b := ⟨harm.mul a.1 b.1, fun y m => Set.mem_of_eq_of_mem (reindexRat_mul _ _ y) (a.2 _ (b.2 y m))⟩
  inv_mem' {g} a := ⟨harm.inv2 a.1 g.mul_inv, fun y m => by
    obtain ⟨z, b, rfl⟩ := (L.basis_change_bijective_surjective (first_joint_of_inputs a)).2 m
    exact Set.mem_of_eq_of_mem (reindexRat_inv_apply g z) b⟩
theorem q_le_finitenessEstimates : Q D ≤ FinitenessEstimates D := inf_le_right.trans ((Subgroup.closure_le _).2 subset_rfl)
theorem principalCongruenceSubgroup_anti (h : M ∣ N) : D.level2 N ≤ D.level2 M :=
  Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩
theorem arithmeticAction_mem_of_terms (h : γ ∈ D.level2 M) (m : y ∈ D.X) : act2 γ y ∈ D.X := (((canonical_heights_holds3 D M).1 γ).1 h).1.2.le ⟨y, m, rfl⟩

def IsTrivialOn (δ : FiniteGrowthAlgebra D.n × FiniteGrowthAlgebra D.n) (y : Vec2 D.n ℝ) : Prop := reindexRat δ.1.1 y = y ∧ reindexRat δ.2.1 y = y
def matrixPair (δ : FiniteGrowthAlgebra D.n × FiniteGrowthAlgebra D.n) : Fin 2 → SquareMatrix D.n ℚ := ![δ.1.1, δ.2.1]
theorem IsTrivialOn.powAct (h : IsTrivialOn δ y) (g : FiniteGrowthAlgebra D.n) : IsTrivialOn (g * δ.1 * g⁻¹, g * δ.2 * g⁻¹) (reindexRat g.1 y) :=
  ⟨by rw [reindexRat_mul, reindexRat_mul, reindexRat_inv_apply, h.1], by rw [reindexRat_mul, reindexRat_mul, reindexRat_inv_apply, h.2]⟩
theorem mem_fixedSpace_iff {v : Vec2 D.n ℚ} : v ∈ fixedSubspace (matrixPair δ) ↔ ∀ j, matrixPair δ j *ᵥ v = v := by
  simp only [fixedSubspace, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
theorem reindexRat_fixed_of_span {α : SquareMatrix D.n ℚ} (h : ∀ v ∈ U, α *ᵥ v = v) (m : y ∈ project2 U) : reindexRat α y = y :=
  (L.realSpan_le_iff (W := LinearMap.eqLocus (realMatrix α).mulVecLin .id)).2 (fun v a => (L.realMatrix_mulVec_cast _ v).trans (congrArg countable_algebraicClosure_rat (h v a))) m
theorem mem_reduce_fixedSpace_iff : y ∈ project2 (fixedSubspace (matrixPair δ)) ↔ IsTrivialOn δ y :=
  ⟨fun h => ⟨reindexRat_fixed_of_span (fun _ a => mem_fixedSpace_iff.1 a 0) h, reindexRat_fixed_of_span (fun _ a => mem_fixedSpace_iff.1 a 1) h⟩, fun h => L.mem_real_span_iff_rho_add_central.2 fun φ => mem_fixedSpace_iff.2
    (Fin.forall_fin_two.2 ⟨(L.functional_comp_realMatrix_mulVec φ _ y).symm.trans (congrArg (φ ∘ ·) h.1), (L.functional_comp_realMatrix_mulVec φ _ y).symm.trans (congrArg (φ ∘ ·) h.2)⟩)⟩
theorem mem_scheme_fixedSpace_iff (h : IsTrivialOn δ x) : y ∈ D.subspaceSlice (fixedSubspace (matrixPair δ)) x ↔ y ∈ D.X ∧ IsTrivialOn δ y :=
  and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (mem_reduce_fixedSpace_iff.2 h)).trans mem_reduce_fixedSpace_iff
theorem torsionCompat_top (h : x ∈ D.X) : D.TorsionMatrixCompatibility ⊤ x := ⟨h, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩
theorem realSpan_top_inf : project2 ⊤ ⊓ D.pp x = D.pp x := inf_eq_right.2 fun _ _ => L.mem_realSpan_top
theorem period_dim_lt_complexDimension (s : isIrreducibleDatum D) (h : a ∈ FinitenessEstimates D) (a1 : a ≠ 1) (n : D.TorsionMatrixCompatibility U x) (f : ∀ v ∈ U, a.1 *ᵥ v = v) : D.hFinMod U x < complexDimension2 D.L D.y₀ := by
  by_contra c
  have t := torsionCompat_top n.1
  have t0 := torsionCompat_top (EntrywiseAnalyticAt.P.base_point_mem_domain (D := D))
  have de : D.hFinMod ⊤ D.y₀ = complexDimension2 D.L D.y₀ := by rw [Datum2.hFinMod, realSpan_top_inf]; rfl
  have b := L.periodCoordinate_le_of_compatible t0 n.1
  have e : project2 U ⊓ D.pp x = D.pp x := Submodule.eq_of_le_of_finrank_le inf_le_right (by
    have := L.finrank_inf_pp_eq_two_mul t
    rw [realSpan_top_inf] at this
    rw [this, L.finrank_inf_pp_eq_two_mul n]; omega)
  obtain ⟨J, hJDef⟩ : ∃ J, J = ad D.L ℝ x := ⟨_, rfl⟩
  have hJCubeEqNeg : J ^ 3 = -J := hJDef ▸ (EntrywiseAnalyticAt.P.point2 n.1).1
  have hMulJEq : realMatrix a.1 * J = J := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec]
    exact reindexRat_fixed_of_span f (inf_eq_right.1 e ⟨_, by rw [hJDef]; rfl⟩)
  have dec : ∀ z, ∃ k p, z = k + J *ᵥ p ∧ ad D.L ℝ k * J = J * ad D.L ℝ k := fun z => ⟨z + J *ᵥ J *ᵥ z, -(J *ᵥ z),
    by rw [mulVec_neg, add_neg_cancel_right], (sub_eq_zero.1 (by
      rw [hJDef, ← L.ad_bracket_eq_commutator, ← hJDef, mulVec_add, mulVec_mulVec, mulVec_mulVec, ← pow_three', hJCubeEqNeg, neg_mulVec, add_neg_cancel, L.ad_zero])).symm⟩
  obtain ⟨C, hC⟩ : ∃ C : Submodule ℝ (Vec2 D.n ℝ), ∀ c, c ∈ C ↔ ad D.L ℝ c * J = 0 :=
    ⟨LinearMap.ker (LinearMap.mulRight ℝ J ∘ₗ L.adLinear D.L ℝ), fun _ => Iff.rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : RationalSubspace D.n, ∀ c, c ∈ I ↔ countable_algebraicClosure_rat c ∈ C :=
    ⟨(C.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  rcases s.2 I (fun z c m => by
    obtain ⟨k, p, e1, e2⟩ := dec (countable_algebraicClosure_rat z)
    rw [hI, hC] at m ⊢
    rw [← L.ad_cast_mulVec_cast, e1, L.ad_add, add_mulVec, L.ad_mul_vec_antisymm (J *ᵥ p), mulVec_mulVec, m, zero_mulVec, neg_zero, add_zero, L.ad_bracket_eq_commutator, sub_mul,
      mul_assoc, mul_assoc, e2, ← mul_assoc (ad D.L ℝ (countable_algebraicClosure_rat c)), m, mul_zero, zero_mul, sub_zero]) with rfl | rfl
  · refine a1 (Units.ext (ext_of_mulVec_single fun i => (sub_eq_zero.1 ((hI _).2 ((hC _).2 ?_))).trans (one_mulVec _).symm))
    obtain ⟨k, p, e1, e2⟩ := dec (countable_algebraicClosure_rat (Pi.single i 1))
    rw [show ∀ u v : Vec2 D.n ℚ, countable_algebraicClosure_rat (u - v) = countable_algebraicClosure_rat u - countable_algebraicClosure_rat v from fun _ _ => funext fun _ => Rat.cast_sub _ _, ← L.realMatrix_mulVec_cast, e1, mulVec_add,
      mulVec_mulVec, hMulJEq, add_sub_add_right_eq_sub, L.ad_sub, sub_mul, e2, sub_eq_zero, ← hMulJEq, ← mul_assoc, ← L.realMatrix_mul_ad_eq_ad_mul h, mul_assoc, e2,
      mul_assoc]
  · have hCx := (hC x).1 (L.realSpan_le_iff.2 (fun c m => (hI c).1 m) L.mem_realSpan_top)
    rw [← hJDef] at hCx
    rw [pow_three, hCx, mul_zero, zero_eq_neg, hJDef] at hJCubeEqNeg
    have b' := L.periodCoordinate_le_of_compatible t t0.1
    have z := L.finrank_inf_pp_eq_two_mul t0
    rw [Datum2.hFinMod.eq_1 D ⊤ x, realSpan_top_inf, Datum2.pp, hJCubeEqNeg, mulVecLin_zero, LinearMap.range_zero, finrank_bot] at b'
    rw [realSpan_top_inf, Nat.le_zero.1 b', mul_zero, Submodule.finrank_eq_zero, Datum2.pp, LinearMap.range_eq_bot] at z
    exact s.1 (L.eq_zero_of_ad_eq_zero D.mem (ext_of_mulVec_single fun i => by rw [zero_mulVec]; exact LinearMap.congr_fun z _))

theorem cover_empty : absoluteConstsBounded D Γ ∅ 0 := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, le_rfl, fun i => i.elim0, fun _ m => m.elim⟩
theorem covering_mono (h : absoluteConstsBounded D Γ Ξ d) (s : subXi ⊆ Ξ) (l : d ≤ d') : absoluteConstsBounded D Γ subXi d' :=
  let ⟨m, U, x, e, a, b, c⟩ := h; ⟨m, U, x, e, a.trans l, b, fun y n => c y (s n)⟩
theorem covering_of_forward_step (h : holdsAfterForwardStep D Γ U x d) : absoluteConstsBounded D Γ (orbitSet Γ (D.subspaceSlice U x)) d :=
  ⟨1, fun _ => U, fun _ => x, fun _ => d, by simp, fun _ => h, fun _ m => ⟨0, m⟩⟩
theorem cover_union (h : absoluteConstsBounded D Γ Ξ d) (h' : absoluteConstsBounded D Γ subXi d') : absoluteConstsBounded D Γ (Ξ ∪ subXi) (d + d') := by
  obtain ⟨m, U, x, e, a, b, c⟩ := h
  obtain ⟨m', U', x', e', a', b', c'⟩ := h'
  refine ⟨m + m', Fin.append U U', Fin.append x x', Fin.append e e', ?_, Fin.addCases (fun i => ?_) fun i => ?_, fun y n => n.elim
    (fun n => (c y n).elim fun i k => ⟨i.castAdd m', ?_⟩) fun n => (c' y n).elim fun i k => ⟨i.natAdd m, ?_⟩⟩ <;>
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  all_goals first | exact k | exact add_le_add a a' | apply b | apply b'
theorem cover_finset_union {ι : Type} (s : Finset ι) {F : ι → Set (Vec2 D.n ℝ)} (h : ∀ i ∈ s, absoluteConstsBounded D Γ (F i) d) :
    absoluteConstsBounded D Γ {y | ∃ i ∈ s, y ∈ F i} (s.card * d) := by
  induction s using Finset.cons_induction with
  | empty => exact covering_mono cover_empty (by simp) (Nat.zero_le _)
  | cons i s n k =>
    refine covering_mono (cover_union (k fun j m => h j (Finset.mem_cons_of_mem m)) (h i (Finset.mem_cons_self _ _))) (fun y ⟨j, m, b⟩ => ?_)
      (by rw [Finset.card_cons, add_one_mul])
    exact (Finset.mem_cons.1 m).elim (fun e => .inr (e ▸ b)) fun m => .inl ⟨j, m, b⟩

variable (D) in
def HasLocalProductExpansion (W : Set (Vec2 D.n ℝ)) : Subgroup (IntGL D.n) where
  carrier := {γ | γ ∈ D.level2 3 ∧ act2 γ '' W = W}
  one_mem' := ⟨one_mem _, L.arithmeticAction_one_apply W⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [L.arithmeticAction_mul_apply, b.2, a.2]⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, (congrArg _ a.2.symm).trans (by rw [← L.arithmeticAction_mul_apply, inv_mul_cancel, L.arithmeticAction_one_apply])⟩

variable (cn : ProjectiveThetaImageInvariance)
include cn
theorem mem_principalCongruence_three (h : g ∈ FinitenessEstimates D) {S : SquareMatrix D.n ℤ} (e : g.1 = queryKey (1 + 3 • S)) : g ∈ (D.level2 3).map std_properties := by
  have k := congrArg det (harm.killingMatrix2 h.1 g.mul_inv)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (L.killing_det_ne_zero D.mem), e, queryKey, ← Int.cast_det, ← Int.cast_mul] at k
  have k' := Int.cast_injective (α := ℚ) (k.trans Int.cast_one.symm)
  obtain ⟨γ, e'⟩ := (isUnit_iff_isUnit_det _).2 ⟨⟨_, _, k', k'⟩, rfl⟩
  obtain rfl : std_properties γ = g := Units.ext (by rw [e, ← e']; rfl)
  exact ⟨γ, Subgroup.subset_closure ⟨scaleFactor5.K.isAut_of cn (realMatrix_mappedLift γ ▸ scaleFactor5.K.isGood_realMatrix_of_rational (first_joint_of_inputs h)),
    fun i j => ⟨S i j, by rw [e', add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩⟩, rfl⟩
theorem exists_finset_bounded_stabilizer (m : x ∈ D.X) (hPos13 : 0 < N) : ∃ t : Finset (FiniteGrowthAlgebra D.n), t.card ≤ (3 * N ^ 2) ^ (D.n * D.n) ∧
    ∀ a ∈ FinitenessEstimates D, Lower2 N a.1 → reindexRat a.1 x = x → a ∈ t := by
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  choose! A B hA hB using fun (a : FiniteGrowthAlgebra D.n) (h : Lower2 N a.1) => h.2.2
  have inj : Set.InjOn (fun a i j => (A a i j : ZMod (3 * N ^ 2))) {a ∈ FinitenessEstimates D | Lower2 N a.1 ∧ reindexRat a.1 x = x} := fun a u b v e => by
    choose S hS using fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)
    have hNNeZero : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hPos13.ne'
    have e1 : b.1 = a.1 + (3 * N : ℚ) • queryKey (of S) := smul_right_injective _ hNNeZero (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (hS i j)
      simp only [smul_add, ← hA a u.2.1, ← hA b v.2.1]
      simp only [queryKey, Matrix.add_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul]
      push_cast at this
      linear_combination this)
    obtain ⟨γ, l, e2⟩ := mem_principalCongruence_three cn (mul_mem (inv_mem u.1) v.1) (S := B a * of S) (by
      change _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_add, map_one, map_nsmul, map_mul, Units.val_mul, e1, mul_add, Units.inv_mul]
      change _ = 1 + 3 • (queryKey _ * queryKey _)
      rw [hB a u.2.1, coe_units_inv, mul_smul_comm, smul_mul_assoc, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat])
    have := congrArg Subtype.val (EntrywiseAnalyticAt.P.linear_combination_not_torsion canonical_heights_holds3 dvd_rfl m ⟨γ, l⟩ (by
      rw [← reindexRat_mappedLift, e2, reindexRat_mul, v.2.2]
      exact (congrArg _ u.2.2.symm).trans (reindexRat_inv_apply a x)))
    exact inv_mul_eq_one.1 (e2.symm.trans ((congrArg std_properties this).trans (map_one _)))
  have fin := Set.Finite.of_injOn (Set.mapsTo_univ _ _) inj Set.finite_univ
  refine ⟨fin.toFinset, (Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fin.coe_toFinset.symm ▸ inj)).trans_eq ?_, fun a u v w => fin.mem_toFinset.2 ⟨u, v, w⟩⟩
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]

variable (up : ChartPointLiftsAlongMorphism) (coordForm : ModularFormSpaceAxioms) {w r Δ : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} (E : CoordinateRankEmbedding D 3 w z Δ) (lv : GradingRep D Γ M)
include up coordForm E lv
section
variable (n : D.TorsionMatrixCompatibility U x) (pr : D.hFinMod U x < complexDimension2 D.L D.y₀) (dg : leftKer D (D.level2 3) U x d)
include n pr dg
theorem cover_translate_orbit (h : g ∈ FinitenessEstimates D) (s : Finset (IntGL D.n)) (c : ∀ γ ∈ HasLocalProductExpansion D (D.subspaceSlice U x), ∃ a ∈ s, a ∈ D.level2 3 ∧ g * std_properties (γ * a⁻¹) * g⁻¹ ∈ Γ.map std_properties) :
    absoluteConstsBounded D Γ (orbitSet Γ (reindexRat g.1 '' D.subspaceSlice U x)) (s.card * ((Δ + D.n) ^ (2 * D.n) * d)) := by
  obtain ⟨Γ', h'⟩ : ∃ Γ' : Subgroup (IntGL D.n), ∀ γ, γ ∈ Γ' ↔ γ ∈ D.level2 3 ∧ g * std_properties γ * g⁻¹ ∈ Γ.map std_properties :=
    ⟨D.level2 3 ⊓ ((Γ.map std_properties).comap (MulAut.conj g).toMonoidHom).comap std_properties, fun _ => Iff.rfl⟩
  obtain ⟨q, q0, hq⟩ := scaleFactor5.K.conj cn canonical_heights_holds3 (first_joint_of_inputs h)
  have l' : GradingRep D Γ' (M * q) := ⟨Nat.mul_pos lv.1 q0, lv.2.1.mul_right q, fun β b => (h' β).2 ⟨principalCongruenceSubgroup_anti (lv.2.1.mul_right q) b, by
    obtain ⟨β', b', e⟩ := hq M β b
    rw [← realMatrix_mappedLift, ← realMatrix_mappedLift, ← L.ratMatrixToReal_mul, ← L.ratMatrixToReal_mul] at e
    exact ⟨β', lv.2.2.1 b', eq_mul_inv_of_mul_eq (Units.ext (Matrix.map_injective Rat.cast_injective e))⟩⟩, fun β b => ((h' β).1 b).1⟩
  have u := up D w r z Δ Γ' _ U x d s E l' n dg fun γ a b =>
    (c γ ⟨a, b⟩).imp fun t k => ⟨k.1, (h' _).2 ⟨mul_mem a (inv_mem k.2.1), k.2.2⟩⟩
  obtain ⟨n', e1, e2, -⟩ := L.lie_domain_transport_by_isomorphism2 D D _ U x (first_joint_of_inputs h) n
  rw [show reindexRat g.1 '' D.subspaceSlice U x = _ from e1, mul_left_comm, ← mul_assoc]
  refine covering_of_forward_step ⟨n', e2 ▸ pr, show extendedDegree (modularFormSet D Γ) (D.subspaceSlice _ _) (D.hFinMod _ _) _ from ?_⟩
  rw [e2, ← e1]
  intro k f hf
  obtain ⟨t, t0, e⟩ := u k _ fun i => (coordForm D).2.2 _ Γ Γ' k _ (first_joint_of_inputs h) (lv.2.2.2.trans (principalCongruenceSubgroup_anti (one_dvd 3)))
    (l'.2.2.2.trans (principalCongruenceSubgroup_anti (one_dvd 3))) (fun γ b => ((h' γ).1 b).2.imp fun γ' k => ⟨k.1, congrArg Units.val (mul_eq_of_eq_mul_inv k.2)⟩) (hf i)
  refine ⟨t, t0, Set.forall_mem_image.2 fun y m => ?_⟩
  have := e y m
  simp only [← mul_div_assoc, ← Finset.sum_div] at this
  refine (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ ?_)
  rw [show SubdataAndModularForms.hMem8 g.1 = (realMatrix g.1).map Complex.ofReal from Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm]
  exact (scaleFactor5.K.spliceComm cn (scaleFactor5.K.isGood_realMatrix_of_rational (first_joint_of_inputs h)) m.1).1
theorem covering_of_coset_finset (Ω : Finset (FiniteGrowthAlgebra D.n ⧸ Γ.map std_properties)) : ∀ 𝒜 : Set (FiniteGrowthAlgebra D.n), (∀ g ∈ 𝒜, g ∈ FinitenessEstimates D ∧ ∀ γ ∈ HasLocalProductExpansion D (D.subspaceSlice U x), ↑(std_properties γ * g) ∈ Ω) →
    absoluteConstsBounded D Γ {y | ∃ g ∈ 𝒜, y ∈ reindexRat g⁻¹.1 '' D.subspaceSlice U x} (Ω.card * ((Δ + D.n) ^ (2 * D.n) * d)) := by
  classical
  refine Ω.strongInductionOn fun Ω ih 𝒜 h => ?_
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨g, m⟩
  · exact covering_mono cover_empty (by simp) (Nat.zero_le _)
  obtain ⟨P, hP⟩ : ∃ P : FiniteGrowthAlgebra D.n ⧸ Γ.map std_properties → Prop, ∀ o, P o ↔ ∃ γ ∈ HasLocalProductExpansion D (D.subspaceSlice U x), ↑(std_properties γ * g) = o := ⟨_, fun _ => Iff.rfl⟩
  choose! c c1 c2 using fun o => (hP o).1
  have a := cover_translate_orbit cn up coordForm E lv n pr dg (inv_mem (h g m).1) ((Ω.filter P).image fun o => (c o)⁻¹) fun γ b => by
    have p := (hP _).2 ⟨_, inv_mem b, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨(h g m).2 _ (inv_mem b), p⟩), inv_mem (c1 _ p).1, ?_⟩
    simpa only [map_mul, map_inv, inv_inv, _root_.mul_inv_rev, mul_assoc] using QuotientGroup.eq.1 (c2 _ p).symm
  have b := ih (Ω.filter (¬ P ·)) (Finset.filter_ssubset.2 ⟨_, (h g m).2 1 (one_mem _), not_not.2 ((hP _).2 ⟨1, one_mem _, rfl⟩)⟩)
    {a ∈ 𝒜 | ¬ P a} fun a u => ⟨(h a u.1).1, fun γ v => Finset.mem_filter.2 ⟨(h a u.1).2 γ v, fun p => u.2 ((hP _).2
      ⟨_, mul_mem (inv_mem v) (c1 _ p), QuotientGroup.eq.2 (by
        simpa only [map_mul, map_inv, inv_inv, _root_.mul_inv_rev, mul_assoc] using QuotientGroup.eq.1 (c2 _ p))⟩)⟩⟩
  refine covering_mono (cover_union a b) (fun y ⟨a, u, v⟩ => (em (P a)).imp (fun p => ?_) fun p => ⟨a, ⟨u, p⟩, v⟩) ?_
  · obtain ⟨β, hBetaMem, hBetaEq⟩ := QuotientGroup.eq.1 (c2 _ p).symm
    rw [← (c1 _ p).2] at v
    obtain ⟨_, ⟨y, v, rfl⟩, rfl⟩ := v
    exact ⟨β, hBetaMem, _, ⟨y, v, rfl⟩, by rw [← reindexRat_mappedLift, ← reindexRat_mappedLift, ← reindexRat_mul, ← reindexRat_mul, hBetaEq, mul_assoc, mul_inv_cancel_right]⟩
  · rw [← add_mul, ← Finset.card_filter_add_card_filter_not (s := Ω) P]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right Finset.card_image_le _)
end
omit E lv

theorem boundExists (fx : FixedPointDegreeSumBound) : fixedPointOrbitBound := by
  intro n
  obtain ⟨c, hc⟩ := fx n 2
  refine ⟨4 * c + (4 * (n * n) + 4 * (n * n) + (4 * (n * n) + 4 * (n * n) + ((1 + n) * (2 * n) + 4 * c))),
    fun D k r z Δ N M I Γ 𝒢 nn E lv h => ?_⟩
  classical
  choose h s s1 s2 using h
  have h1 := fun δ g m => (h δ g m).2.2.1 δ.1 (by simp)
  have h2 := fun δ g m => (h δ g m).2.2.1 δ.2 (by simp)
  rcases N.eq_zero_or_pos with rfl | hPos13
  · exact covering_mono cover_empty (fun y ⟨δ, g, m, _⟩ => (h1 δ g m).2.1.false) (Nat.zero_le _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + N + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : Δ + 3 * N ^ 2 + 2 ≤ Y ^ 4 := by
    have : 2 ^ 2 * Y ^ 2 ≤ Y ^ 2 * Y ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    have := Nat.pow_le_pow_left (show N ≤ Y by omega) 2
    have := Nat.le_self_pow two_ne_zero Y
    rw [show Y ^ 4 = Y ^ 2 * Y ^ 2 by ring]; omega
  have hDeltaAddLe : Δ + D.n ≤ Y ^ (1 + n) := by
    have := Nat.mul_le_mul_left Y (Nat.lt_pow_self (n := n) (show 1 < Y by omega))
    have := Nat.le_mul_of_pos_left n (show 0 < Y by omega)
    rw [pow_add, pow_one, Nat.mul_succ] at *; omega
  have fd : ∀ m (x : Fin m → _) (δ : Fin m → _), (∀ i, x i ∈ D.X ∧ IsTrivialOn (δ i) (x i) ∧ (𝒢 (δ i)).Nonempty) →
      (Function.Injective fun i => orbitSet (D.level2 (3 * N ^ 2)) (D.subspaceSlice (fixedSubspace (matrixPair (δ i))) (x i))) → ∃ d : Fin m → ℕ, ∑ i, d i ≤ Y ^ (4 * c) ∧
        ∀ i, D.IsAdmissibleExtension (fixedSubspace (matrixPair (δ i))) (x i) ∧ leftKer D (D.level2 3) (fixedSubspace (matrixPair (δ i))) (x i) (d i) := fun m x δ a b =>
    (hc D k r z Δ N _ m x (fun i => matrixPair (δ i)) nn E (by positivity) dvd_rfl (fun i => let ⟨u, v, g, t⟩ := a i; ⟨u, Fin.forall_fin_two.2
      ⟨⟨q_le_finitenessEstimates (h1 _ g t).1, (h1 _ g t).2, v.1⟩, q_le_finitenessEstimates (h2 _ g t).1, (h2 _ g t).2, v.2⟩⟩) b).imp fun d e =>
      ⟨e.1.trans (p1 _ _ _ _ p2 le_rfl), fun i => ⟨(e.2 i).1, fun k f u => (e.2 i).2 k f fun j =>
        ⟨(u j).1, fun γ v => (u j).2 γ (principalCongruenceSubgroup_anti (dvd_mul_right _ _) v)⟩⟩⟩
  have pt : ∀ x ∈ D.X, absoluteConstsBounded D Γ {y | ∃ δ, IsTrivialOn δ x ∧ ∃ g ∈ 𝒢 δ, y ∈ reindexRat g⁻¹.1 '' D.subspaceSlice (fixedSubspace (matrixPair δ)) x}
      (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * I * (Y ^ ((1 + n) * (2 * n)) * Y ^ (4 * c)))) := by
    intro x m
    obtain ⟨t, t1, t2⟩ := exists_finset_bounded_stabilizer cn m hPos13
    replace t1 := t1.trans (p1 _ 4 _ _ (by omega) (Nat.mul_le_mul nn nn))
    replace t1 := (Finset.card_product t t).trans_le (Nat.mul_le_mul t1 t1)
    replace t2 : ∀ δ, IsTrivialOn δ x → ∀ g ∈ 𝒢 δ, δ ∈ t ×ˢ t := fun δ f g u => Finset.mem_product.2
      ⟨t2 _ (q_le_finitenessEstimates (h1 _ g u).1) (h1 _ g u).2 f.1, t2 _ (q_le_finitenessEstimates (h2 _ g u).1) (h2 _ g u).2 f.2⟩
    refine covering_mono (cover_finset_union ((t ×ˢ t).filter fun δ => IsTrivialOn δ x ∧ (𝒢 δ).Nonempty)
      (F := fun δ => {y | ∃ g ∈ 𝒢 δ, y ∈ reindexRat g⁻¹.1 '' D.subspaceSlice (fixedSubspace (matrixPair δ)) x}) fun δ u => ?_)
      (fun y ⟨δ, f, g, u, v⟩ => ⟨δ, Finset.mem_filter.2 ⟨t2 δ f g u, f, g, u⟩, g, u, v⟩)
      (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans t1))
    obtain ⟨f, g₀, u₀⟩ := (Finset.mem_filter.1 u).2
    obtain ⟨d, d1, d2⟩ := fd 1 (fun _ => x) (fun _ => δ) (fun _ => ⟨m, f, g₀, u₀⟩) (Function.injective_of_subsingleton _)
    have hLZero := L.compatible_of_admissible (d2 0).1
    refine covering_mono (covering_of_coset_finset cn up coordForm E lv hLZero (period_dim_lt_complexDimension E.pos.1 (q_le_finitenessEstimates (h1 _ _ u₀).1) (h _ _ u₀).2.1 hLZero fun _ a => mem_fixedSpace_iff.1 a 0) (d2 0).2
      ((t ×ˢ t).biUnion fun δ => (s δ).image (↑)) _ fun g u => ⟨q_le_finitenessEstimates (h δ g u).1, fun γ v => ?_⟩) subset_rfl
      (Nat.mul_le_mul ((Finset.card_biUnion_le_card_mul _ _ I fun δ _ => Finset.card_image_le.trans (s1 δ)).trans
        (Nat.mul_le_mul_right _ t1)) (Nat.mul_le_mul (p1 _ _ _ _ hDeltaAddLe (by omega)) (by simpa using d1)))
    have u' := (h δ g u).2.2.2 _ ⟨γ, v.1, rfl⟩
    obtain ⟨a, a1, a2⟩ := s2 _ _ u'
    obtain ⟨y, hyFst, y2⟩ := v.2.ge ((mem_scheme_fixedSpace_iff f).2 ⟨m, f⟩)
    have := ((mem_scheme_fixedSpace_iff f).1 hyFst).2.powAct (std_properties γ)
    rw [reindexRat_mappedLift, y2] at this
    exact Finset.mem_biUnion.2 ⟨_, t2 _ this _ u', Finset.mem_image.2 ⟨a, a1, QuotientGroup.eq.2 a2⟩⟩
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Set (Set (Vec2 D.n ℝ)), ∀ S, S ∈ 𝒮 ↔ ∃ x δ, (x ∈ D.X ∧ IsTrivialOn δ x ∧ (𝒢 δ).Nonempty) ∧
      orbitSet (D.level2 (3 * N ^ 2)) (D.subspaceSlice (fixedSubspace (matrixPair δ)) x) = S := ⟨_, fun _ => Iff.rfl⟩
  choose! ξ η x1 scaled_C_zero_add_beta_le_C_zero_aux using fun S => (hS S).1
  have cd : ∀ T : Finset (Set (Vec2 D.n ℝ)), ↑T ⊆ 𝒮 → T.card ≤ Y ^ (4 * c) := fun T u => by
    have v := fun i => u (T.equivFin.symm i).2
    obtain ⟨d, d1, d2⟩ := fd _ _ _ (fun i => x1 _ (v i)) fun i j e =>
      T.equivFin.symm.injective (Subtype.ext ((scaled_C_zero_add_beta_le_C_zero_aux _ (v i)).symm.trans (e.trans (scaled_C_zero_add_beta_le_C_zero_aux _ (v j)))))
    refine le_trans (by simp) ((Finset.card_nsmul_le_sum _ d 1 fun i _ => Nat.pos_of_ne_zero fun z => ?_).trans d1)
    have := (d2 i).2 0
    rw [z, zero_mul] at this
    obtain ⟨a, a0, e⟩ := this (fun _ _ => 1) fun _ => ((coordForm D).1 _).constantLift 1
    exact a0 (funext (Fin.forall_fin_one.2 (by simpa using e _ ((mem_scheme_fixedSpace_iff (x1 _ (v i)).2.1).2 ⟨(x1 _ (v i)).1, (x1 _ (v i)).2.1⟩))))
  have fin : 𝒮.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i (Y ^ (4 * c) + 1)
    (cd T a).not_gt (b ▸ Nat.lt_succ_self _)
  refine covering_mono (cover_finset_union fin.toFinset fun S u => pt _ (x1 S (fin.mem_toFinset.1 u)).1) ?_
    ((Nat.mul_le_mul_right _ (cd _ fin.coe_toFinset.le)).trans_eq (by rw [← hY]; simp only [pow_add]; ac_rfl))
  rintro _ ⟨δ, g, u, x, m, f1, f2, rfl⟩
  have f : IsTrivialOn δ x := ⟨f1, f2⟩
  have v := (hS _).2 ⟨x, δ, ⟨m, f, g, u⟩, rfl⟩
  obtain ⟨γ, a, y, b, e⟩ := (scaled_C_zero_add_beta_le_C_zero_aux _ v).le ⟨1, one_mem _, _, (mem_scheme_fixedSpace_iff (x1 _ v).2.1).2 ⟨(x1 _ v).1, (x1 _ v).2.1⟩, (EntrywiseAnalyticAt.P.arithmeticAction_one_apply _).symm⟩
  have := ((mem_scheme_fixedSpace_iff f).1 b).2.powAct (std_properties γ)
  rw [reindexRat_mappedLift, ← e] at this
  exact ⟨_, fin.mem_toFinset.2 v, _, this, _, (h δ g u).2.2.2 _ ⟨γ, principalCongruenceSubgroup_anti (dvd_mul_right _ _) a, rfl⟩, _,
    (mem_scheme_fixedSpace_iff this).2 ⟨reindexRat_mappedLift γ x ▸ arithmeticAction_mem_of_terms a m, f.powAct _⟩, by rw [_root_.mul_inv_rev, reindexRat_mul, reindexRat_inv_apply]⟩
end PureShimura2.PadicLevelBounds.Ab
