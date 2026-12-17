/- Reading edition
Defines products of torus actions and summed basis vectors along lists of levels, proves
induction and commutation facts, and combines them to show these products give packed
stage relations.
-/

module

public import P.CoordinateModels.C.CyclotomicDefectIdealLatticeExprPart2
import P.CoordinateModels.F.FinitaryTransvectionsAndLevelSetsPart2

@[expose] public section

open Filter
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.IteratedTorusShears
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}

omit [Fact p.Prime] in
theorem shear_preserves_grading {k : ℕ →₀ ℤ} {a : ℕ} {u : LevelVector p m} (hu : ∀ l, k l ≠ k a → u l = 0) :
    mapsLevels (transvectionElem a u) k k :=
  CoordinateModels.shear_preserves_grading (mem_grade_iff.2 fun l hl => by
    rcases eq_or_ne l a with rfl | h
    · exact Finsupp.erase_same
    · rw [Finsupp.erase_ne h]
      exact hu l hl)

omit [Fact p.Prime] in
theorem admissible_line (v : LevelVector p m) : isTame (toFamily2 v) := .inl (Submodule.fg_span_singleton v)

omit [Fact p.Prime] in
theorem modularAction_span_singleton (g : LinearGroup p m) (v : LevelVector p m) : modularAction g (toFamily2 v) = toFamily2 (g.1 v) := CoordinateModels.modularAction_span_singleton g v

omit [Fact p.Prime] in
theorem homogeneous_scaled_basisLine {a : ℕ} {v : LevelVector p m} (hWitness : v a = 0) : PositivelyHomogeneous (Finsupp.single a 1) (toFamily2 v) :=
  homogeneous_of_le_grade (c := 0) <| (Submodule.span_singleton_le_iff_mem _ _).2 <| mem_grade_iff.2 fun l hl => by
    rcases eq_or_ne l a with rfl | h
    · exact hWitness
    · simp [Finsupp.single_apply, h.symm] at hl

theorem packed_stages_of_cases {L : Type*} [CompleteValuedLattice L] {q : ℕ} {x y : ℕ → ι → Filtration2 L} (P : ι → Prop)
    (h : UniformGeometricApprox q (fun D (i : {i // P i}) => x D i) fun D i => y D i)
    (h' : UniformGeometricApprox q (fun D (i : {i // ¬ P i}) => x D i) fun D i => y D i) : UniformGeometricApprox q x y :=
  UniformGeometricApprox.of_finite_fibers2 P fun j => by
    by_cases hj : j
    · exact h.comp fun _ (i : {i // P i = j}) => ⟨i.1, cast i.2.symm hj⟩
    · exact h'.comp fun _ (i : {i // P i = j}) => ⟨i.1, fun hp => hj (cast i.2 hp)⟩

theorem packed_stages_conjugate {L : Type*} [CompleteValuedLattice L] {q : ℕ} {x x' : ℕ → ι → Filtration2 L}
    {T S U : ℕ → ι → ValPreservingAut L} {E : ValPreservingAut L}
    (A : UniformGeometricApprox q (fun D i => U D i • x D i) fun D i => (T D i * S D i) • x D i)
    (B : UniformGeometricApprox q (fun D i => U D i • x' D i) fun D i => (T D i * S D i) • x' D i)
    (hS : ∀ D i, S D i • x D i = x D i) (hE : ∀ D i, E • x D i = x' D i)
    (hU : ∀ D i, Commute E (U D i)) :
    UniformGeometricApprox q (fun D i => ((T D i)⁻¹ * E * T D i) • x D i) fun D i => S D i • x' D i :=
  (UniformGeometricApprox.of_eq2 fun D i => by simp only [mul_smul, hS]).trans <|
    (A.symm.smul fun D i => (T D i)⁻¹ * E).trans <|
    (UniformGeometricApprox.of_eq2 fun D i => by rw [mul_smul, ← mul_smul E, (hU D i).eq, mul_smul, hE]).trans <|
    (B.smul fun D i => (T D i)⁻¹).trans <|
    UniformGeometricApprox.of_eq2 fun D i => by rw [mul_smul, inv_smul_smul]

theorem grading_condition_of_coord_one {a : ℕ} {v : ι → LevelVector p m} (fin : (Set.range v).Finite) (h : ∀ i, v i a = 1) :
    PrimeEventualFamily (X.coordGrading a) p fun _ i => X.ζ (toFamily2 (v i)) := by
  have := fin.to_subtype
  refine PrimeEventualFamily.of_finite_fibers2 (fun i => (⟨v i, i, rfl⟩ : Set.range v)) fun j => ?_
  obtain ⟨_, i₀, rfl⟩ := j
  have e : ∀ i : {i // (⟨v i, i, rfl⟩ : Set.range v) = ⟨v i₀, i₀, rfl⟩}, v i.1 = v i₀ :=
    fun i => congrArg Subtype.val i.2
  simp only [e]
  exact (X.single_weight_line_of_coord_eq_one (h i₀)).weightedColumnBlocks _

theorem tor_smul_eq_of_cancels2 {N : GradingRep Ω} {y : Ω.F} (h : N.CancelsOnSteps y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    unitAction2 (N.tor p D t) • y = y :=
  smul_eq_self_of_stab fun c => GradingRep.stab_diagonal (h c) _

theorem commute_tor_of_preserves_grading {g : LinearGroup p m} {k : ℕ →₀ ℤ} (h : mapsLevels g k k) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    Commute (X.a g) (unitAction2 ((X.leftComponent k).tor p D t)) := by
  show _ * _ = _ * _
  rw [X.action_mul_torus, X.limitSmul_gradingOf h]

theorem uniformGeometricApprox_torusConj_transvection {a : ℕ} (ha : a ≠ 0) (t : ι → (PrimeFieldClosure p)ˣ) {s : ℕ → ι → (Compatibility Ω)ˣ} {v : ι → LevelVector p m}
    (fin : (Set.range v).Finite) (v0 : ∀ i, v i 0 = 0) (va : ∀ i, v i a = 0)
    (s0 : ∀ D i, (X.coordGrading 0).commutesWithCalc (s D i).1) (hCommutesA : ∀ D i, (X.coordGrading a).commutesWithCalc (s D i).1)
    (hCommute17 : ∀ D i, Commute (X.a (transvectionElem 0 (basisVector a))) (unitAction2 (s D i))) :
    UniformGeometricApprox p (fun D i => (unitAction2 ((X.coordGrading 0).tor p D (t i))⁻¹ * X.a (transvectionElem 0 (basisVector a)) *
            unitAction2 ((X.coordGrading 0).tor p D (t i))) • unitAction2 (s D i) • X.ζ (toFamily2 (basisVector 0 + v i)))
      fun D i => unitAction2 ((X.coordGrading a).tor p D (t i) * s D i) • X.ζ (toFamily2 (basisVector 0 + (basisVector a + v i))) := by
  have hMappedRangeFinite : ∀ f : LevelVector p m → LevelVector p m, (Set.range fun i => f (v i)).Finite := fun f =>
    (fin.image f).subset (Set.range_subset_iff.2 fun i => ⟨v i, ⟨i, rfl⟩, rfl⟩)
  have e0 : ∀ i, (basisVector 0 + v i : LevelVector p m) 0 = 1 := fun i => by simp [v0]
  have hBasisAddVAtAZero : ∀ i, (basisVector 0 + v i : LevelVector p m) a = 0 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, va]
  have hBasisSumAtZeroOne : ∀ i, (basisVector 0 + (basisVector a + v i) : LevelVector p m) 0 = 1 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, v0]
  have ea' : ∀ i, (basisVector 0 + (basisVector a + v i) : LevelVector p m) a = 1 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, va]
  have hHomog : ∀ D i, (X.coordGrading a).CancelsOnSteps (unitAction2 (s D i) • X.ζ (toFamily2 (basisVector 0 + v i))) := fun D i =>
    (hCommutesA D i).eval_pairing_cancels (X.gradingOf_cancels_zeta (admissible_line _) (homogeneous_scaled_basisLine (hBasisAddVAtAZero i)))
  have x0 : PrimeEventualFamily (X.coordGrading 0) p fun D i => unitAction2 (s D i) • X.ζ (toFamily2 (basisVector 0 + v i)) :=
    (grading_condition_of_coord_one X (hMappedRangeFinite (basisVector 0 + ·)) e0).scaleParameter s0
  have hShiftedZetaFamily : PrimeEventualFamily (X.coordGrading 0) p fun D i => unitAction2 (s D i) • X.ζ (toFamily2 (basisVector 0 + (basisVector a + v i))) :=
    (grading_condition_of_coord_one X (hMappedRangeFinite fun w => basisVector 0 + (basisVector a + w)) hBasisSumAtZeroOne).scaleParameter s0
  have hShiftedZeta : PrimeEventualFamily (X.coordGrading a) p fun D i => unitAction2 (s D i) • X.ζ (toFamily2 (basisVector 0 + (basisVector a + v i))) :=
    (grading_condition_of_coord_one X (hMappedRangeFinite fun w => basisVector 0 + (basisVector a + w)) ea').scaleParameter hCommutesA
  have A := TorusOrbits.stable_torus_add (k := Finsupp.single 0 1) (k' := Finsupp.single a 1) x0
    (PrimeEventualFamily.of_cancels hHomog) t
  have B := TorusOrbits.stable_torus_add (k := Finsupp.single 0 1) (k' := Finsupp.single a 1) hShiftedZetaFamily hShiftedZeta t
  simp only [map_mul] at A B
  have hE : ∀ D i, X.a (transvectionElem 0 (basisVector a)) • unitAction2 (s D i) • X.ζ (toFamily2 (basisVector 0 + v i)) =
      unitAction2 (s D i) • X.ζ (toFamily2 (basisVector 0 + (basisVector a + v i))) := fun D i => by
    rw [← mul_smul, (hCommute17 D i).eq, mul_smul, X.action_smul_zeta _ (admissible_line _), modularAction_span_singleton, transvectionElem_apply, e0 i,
      one_smul, Finsupp.erase_single_ne ha.symm, add_assoc, add_comm (v i)]
  have hU : ∀ D i, Commute (X.a (transvectionElem 0 (basisVector a)))
      (unitAction2 ((X.leftComponent (Finsupp.single 0 1 + Finsupp.single a 1)).tor p D (t i))) :=
    fun D i => commute_tor_of_preserves_grading X (shear_preserves_grading fun l hl => by
      rcases eq_or_ne l a with rfl | h
      · exact (hl (by simp [Finsupp.single_apply, ha, ha.symm])).elim
      · simp [Finsupp.single_apply, h.symm]) D (t i)
  refine (UniformGeometricApprox.of_eq2 fun D i => by rw [map_inv]).trans <|
    (packed_stages_conjugate (T := fun D i => unitAction2 ((X.coordGrading 0).tor p D (t i)))
      (S := fun D i => unitAction2 ((X.coordGrading a).tor p D (t i))) A B
      (fun D i => tor_smul_eq_of_cancels2 (hHomog D i) D (t i)) hE hU).trans <|
    UniformGeometricApprox.of_eq2 fun D i => by rw [map_mul, mul_smul]

section Right
open Classical in
def activeTorusProduct (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) (D : ℕ) (i : ι) : (Compatibility Ω)ˣ :=
  (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.coordGrading l.1).tor p D (Units.mk0 _ h)).prod
open Classical in
def activeBasisSum (m : ℕ) (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) (i : ι) : LevelVector p m :=
  (𝔞.map fun l => if l.2 i = 0 then 0 else basisVector l.1).sum
def rhs (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) (D : ℕ) (i : ι) : Ω.F :=
  unitAction2 (activeTorusProduct X 𝔞 D i) • X.ζ (toFamily2 (basisVector 0 + activeBasisSum m 𝔞 i))

variable {𝔞 levelList : List (ℕ × (ι → PrimeFieldClosure p))} {l : ℕ × (ι → PrimeFieldClosure p)} {i : ι}
theorem torus_product_cons_zero (h : l.2 i = 0) (D : ℕ) : activeTorusProduct X (l :: 𝔞) D i = activeTorusProduct X 𝔞 D i := by
  simp [activeTorusProduct, h]
theorem torus_product_cons_ne_zero (h : l.2 i ≠ 0) (D : ℕ) :
    activeTorusProduct X (l :: 𝔞) D i = (X.coordGrading l.1).tor p D (Units.mk0 _ h) * activeTorusProduct X 𝔞 D i := by
  simp [activeTorusProduct, h]
theorem active_sum_cons_zero (h : l.2 i = 0) : activeBasisSum m (l :: 𝔞) i = activeBasisSum m 𝔞 i := by
  simp [activeBasisSum, h]
theorem active_sum_cons_ne_zero (h : l.2 i ≠ 0) : activeBasisSum m (l :: 𝔞) i = basisVector l.1 + activeBasisSum m 𝔞 i := by
  simp [activeBasisSum, h]

theorem active_sum_finite_range (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) : (Set.range (activeBasisSum m 𝔞)).Finite := by
  induction 𝔞 with
  | nil => exact (Set.finite_singleton 0).subset (Set.range_subset_iff.2 fun i => by simp [activeBasisSum])
  | cons l 𝔞 ih =>
    refine (ih.union (ih.image (basisVector l.1 + ·))).subset (Set.range_subset_iff.2 fun i => ?_)
    by_cases h : l.2 i = 0
    · exact .inl ⟨i, (active_sum_cons_zero h).symm⟩
    · exact .inr ⟨_, ⟨i, rfl⟩, (active_sum_cons_ne_zero h).symm⟩

theorem active_sum_apply_of_absent {a : ℕ} (h : ∀ l ∈ 𝔞, l.1 ≠ a) (i : ι) : activeBasisSum m 𝔞 i a = 0 := by
  induction 𝔞 with
  | nil => simp [activeBasisSum]
  | cons l 𝔞 ih =>
    have ih := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 i = 0
    · rw [active_sum_cons_zero hl, ih]
    · rw [active_sum_cons_ne_zero hl, Finsupp.add_apply, ih, add_zero]
      simp [Finsupp.single_apply, h l (by simp)]

theorem torus_product_induction {P : (Compatibility Ω)ˣ → Prop} (one : P 1) (mul : ∀ u u', P u → P u' → P (u * u'))
    {D : ℕ} (tor : ∀ l ∈ 𝔞, ∀ t, P ((X.coordGrading l.1).tor p D t)) (i : ι) : P (activeTorusProduct X 𝔞 D i) := by
  unfold activeTorusProduct
  refine List.prod_induction P mul one fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  split_ifs
  exacts [one, tor l hl _]

theorem grading_commutes_torus_product (a D : ℕ) (i : ι) : (X.coordGrading a).commutesWithCalc (activeTorusProduct X 𝔞 D i).1 :=
  torus_product_induction X (P := fun u => (X.coordGrading a).commutesWithCalc u.1) (fun _ => Commute.one_right _)
    (fun _ _ h h' => h.mul h') (fun l _ t => X.gradingOf_compatible _ _ _) i

theorem shear_commutes_torus_product {a : ℕ} (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) (ha : ∀ l ∈ 𝔞, l.1 ≠ a) (D : ℕ) (i : ι) :
    Commute (X.a (transvectionElem 0 (basisVector a))) (unitAction2 (activeTorusProduct X 𝔞 D i)) :=
  torus_product_induction X (P := fun u => Commute (X.a (transvectionElem 0 (basisVector a))) (unitAction2 u))
    (by rw [map_one]; exact Commute.one_right _)
    (fun _ _ h h' => by rw [map_mul]; exact h.mul_right h')
    (fun l hl t => commute_tor_of_preserves_grading X (k := Finsupp.single l.1 1) (shear_preserves_grading fun l' hl' => by
      rcases eq_or_ne l' a with rfl | h
      · exact (hl' (by simp [Finsupp.single_apply, h0 l hl, ha l hl])).elim
      · simp [Finsupp.single_apply, h.symm]) D t) i

theorem rhs_grading_condition (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) : PrimeEventualFamily (X.coordGrading 0) p (rhs X 𝔞) :=
  (grading_condition_of_coord_one X (v := fun i => basisVector 0 + activeBasisSum m 𝔞 i)
    (((active_sum_finite_range 𝔞).image (basisVector 0 + ·)).subset
      (Set.range_subset_iff.2 fun i => ⟨_, ⟨i, rfl⟩, rfl⟩))
    fun i => by simp [active_sum_apply_of_absent h0]).scaleParameter fun D i => grading_commutes_torus_product X 0 D i

theorem rhs_eq_of_perm (h : 𝔞.Perm levelList) (D : ℕ) (i : ι) : rhs X 𝔞 D i = rhs X levelList D i := by
  have hWitness : activeBasisSum m 𝔞 i = activeBasisSum m levelList i := by
    unfold activeBasisSum
    exact (h.map _).sum_eq
  have ht : activeTorusProduct X 𝔞 D i = activeTorusProduct X levelList D i := by
    unfold activeTorusProduct
    refine (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun l l' => ?_))
    split_ifs <;> first | exact .one_left _ | exact .one_right _ |
      exact Commute.units_val_iff.1 (X.gradingOf_compatible _ _ _ _)
  unfold rhs
  rw [hWitness, ht]

theorem packed_shear_rhs_cons (h0 : ∀ l' ∈ l :: 𝔞, l'.1 ≠ 0) (ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1) :
    UniformGeometricApprox p (fun D i => X.indicatorWeight 0 (basisVector l.1) D (l.2 i) • rhs X 𝔞 D i) (rhs X (l :: 𝔞)) := by
  have hNonzeroFst : ∀ l' ∈ 𝔞, l'.1 ≠ 0 := fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')
  refine packed_stages_of_cases (fun i => l.2 i = 0) (UniformGeometricApprox.of_eq2 fun D i => ?_) ?_
  · rw [i.2, X.torusConjugate_zero, one_smul, rhs, rhs, torus_product_cons_zero X i.2, active_sum_cons_zero i.2]
  · have S := uniformGeometricApprox_torusConj_transvection X (h0 l (by simp)) (fun i : {i // ¬ l.2 i = 0} => Units.mk0 _ i.2)
      (s := fun D i => activeTorusProduct X 𝔞 D i.1) (v := fun i => activeBasisSum m 𝔞 i.1)
      ((active_sum_finite_range 𝔞).subset (Set.range_subset_iff.2 fun i => ⟨i.1, rfl⟩))
      (fun i => active_sum_apply_of_absent hNonzeroFst i.1) (fun i => active_sum_apply_of_absent ha i.1) (fun D i => grading_commutes_torus_product X 0 D i.1)
      (fun D i => grading_commutes_torus_product X l.1 D i.1) (fun D i => shear_commutes_torus_product X hNonzeroFst ha D i.1)
    refine (UniformGeometricApprox.of_eq2 fun D i => ?_).trans (S.trans (UniformGeometricApprox.of_eq2 fun D i => ?_))
    · rw [TorusOrbits.indicatorWeight, dite_eq_right i.2]
      rfl
    · rw [rhs, torus_product_cons_ne_zero X i.2, active_sum_cons_ne_zero i.2]
end Right

end AuxiliaryTheory.CoordinateModels.IteratedTorusShears
