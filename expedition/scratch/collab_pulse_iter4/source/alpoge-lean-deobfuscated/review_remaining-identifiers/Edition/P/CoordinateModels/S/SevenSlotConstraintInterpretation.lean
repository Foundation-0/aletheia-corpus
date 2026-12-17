/- Reading edition
Interprets integer constraint expressions as annihilator subspaces in the seven-slot
setting, proving monotonicity, reduction compatibility, and degree and evaluation facts
for signature polynomials over the integers.
-/

module
public import P.CoordinateModels.F.FirstStagePolynomialDecomposition
public import P.CoordinateModels.V.VanishingAtBoundedIntegerPoints
public import P.CoordinateModels.W.WeightedCountsAndTruncatedDualRanks
public import P.CoordinateModels.S.SevenSlotWittConstraintDimensionsPart2

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {N : ℝ}

theorem seven_slot_depth_le (m : ℕ) (l : Fin 7) : sevenSlotDepth (m + 1) l ≤ m + 1 := by unfold sevenSlotDepth; split_ifs <;> omega

theorem translatedWeightAbove_reduction_eq {z : CoordinateModels.CoordinateFamily (ZMod (p ^ (m + 1)))} {z' : CoordinateModels.CoordinateFamily ℤ} {ω : Fin 7 →
    ℝ} {θ : ℝ}
    (h : ∀ l, ω l ≠ 0 → z l = (z' l : ZMod (p ^ (m + 1)))) :
    translatedWeightAbove (sevenSlotDepth (m + 1)) K (liftWittFamily p K z) ω θ = translatedWeightAbove (sevenSlotDepth (m + 1)) K (integerWittPoint p K z') ω θ := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine vanishing_eq_of_truncate_eq fun l hl => truncate_integer_family_of_mod_eq ?_
  have e : ((z l).val : ℤ) ≡ z' l [ZMOD (p : ℤ) ^ (m + 1)] := by
    rw [h l hl, ZMod.val_intCast]
    exact_mod_cast Int.mod_modEq _ _
  exact e.of_dvd (pow_dvd_pow _ (seven_slot_depth_le m l))

variable (p K m N) in
def intConstraintSpace : Constraint (CoordinateModels.CoordinateFamily ℤ) → Submodule K (TruncatedDual p (sevenSlotDepth (m + 1)) K N)
  | .t z T θ => truncatedAnnihilator p _ K N (translatedWeightAbove _ K (integerWittPoint p K z) (indicatorWeight2 T) (θ * N))
  | .c ω γ => truncatedAnnihilator p _ K N (weightBelow p _ K (fun l => (ω l : ℝ)) (γ * N))

theorem eval_up_constraint_space (x : LatticeExpression (Constraint (CoordinateModels.CoordinateFamily ℤ))) :
    (up (ZMod (p ^ (m + 1))) x).eval (constraintSpace p K (m + 1) N) = x.eval (intConstraintSpace p K m N) := by
  rw [up, LatticeExpression.map, LatticeExpression.eval_compose]
  congr 1
  funext a
  cases a with
  | t z T θ =>
    simp only [LatticeExpression.eval.eq_1, Constraint.map, constraintSpace, intConstraintSpace]
    exact congrArg (truncatedAnnihilator p _ K N) (translatedWeightAbove_reduction_eq (K := K) fun _ _ => rfl)
  | c ω γ => rfl

theorem mem_coannihilator_join_iff {α : Type} {f : α → Submodule K (TruncatedDual p (sevenSlotDepth (m +
    1)) K N)} {x₀ : LatticeExpression α} {L : List (LatticeExpression α)}
    {Q : CoordPolynomial K (sevenSlotDepth (m + 1))} : Q ∈ boundedCoannihilator p _ K N ((LatticeExpression.joinExpressions x₀ L).eval f) ↔
      Q ∈ boundedCoannihilator p _ K N (x₀.eval f) ∧ ∀ x ∈ L, Q ∈ boundedCoannihilator p _ K N (x.eval f) := by
  induction L with
  | nil => simp [LatticeExpression.joinExpressions]
  | cons x L ih =>
    rw [show LatticeExpression.joinExpressions x₀ (x :: L) = x.sup (LatticeExpression.joinExpressions x₀ L) from rfl, LatticeExpression.eval.eq_2, bounded_coannihilator_sup,
        Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

theorem relative_dimension_eq_zero_of_le {V : Type} [AddCommGroup V] [Module K V] {A B : Submodule K V} (h : A ≤
    B) : dimensionGain A B = 0 := by
  rw [dimensionGain, sup_eq_right.2 h, sub_self]

theorem indicatorWeight_nonneg (T : Finset (Fin 7)) (l : Fin 7) : 0 ≤ indicatorWeight2 T l :=
    by unfold indicatorWeight2; split_ifs <;> norm_num

theorem translatedWeightAbove_mono_weight {y : CoordinateFamily p (Fin 7) K} {ω ω' : Fin 7 → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    translatedWeightAbove (sevenSlotDepth (m + 1)) K y ω θ ≤ translatedWeightAbove (sevenSlotDepth (m + 1)) K y ω' θ := by
  intro Q hQ
  rw [mem_vanishing_iff_ev_diff_eq_zero] at hQ ⊢
  exact fun I hI => hQ I ((indexWeight_mono h I).trans hI)

theorem indicator_weight_mono {T T' : Finset (Fin 7)} (h : T ⊆ T') (l : Fin 7) : indicatorWeight2 T l ≤ indicatorWeight2 T' l := by
  unfold indicatorWeight2
  by_cases hl : l ∈ T
  · simp [hl, h hl]
  · simp only [hl, ↓reduceIte]; split_ifs <;> norm_num

theorem translatedWeightAbove_indicator_congr {z z' : CoordinateModels.CoordinateFamily (ZMod (p ^ (m +
    1)))} {T : Finset (Fin 7)} {θ : ℝ} (h : ∀ l ∈ T, z l = z' l) :
    translatedWeightAbove (sevenSlotDepth (m + 1)) K (liftWittFamily p K z) (indicatorWeight2 T) θ = translatedWeightAbove (sevenSlotDepth (m +
        1)) K (liftWittFamily p K z') (indicatorWeight2 T) θ := by
  refine vanishing_eq_of_truncate_eq fun l hl => ?_
  have hT : l ∈ T := by_contra fun hn => hl (by simp [indicatorWeight2, hn])
  simp only [liftWittFamily, integerWittPoint, h l hT]

theorem tailWeights_eq_indicator : (fun l => (EstimateParameters.tailWeights l : ℝ)) = indicatorWeight2 {4, 5, 6} := by
  funext l; fin_cases l <;> simp [EstimateParameters.tailWeights, indicatorWeight2]

private theorem truncatedAnnihilator_antitone {A B : Submodule K (CoordPolynomial K (sevenSlotDepth (m + 1)))} (h : A ≤ B) :
    truncatedAnnihilator p _ K N B ≤ truncatedAnnihilator p _ K N A :=
  Submodule.dualAnnihilator_anti (Submodule.comap_mono h)

theorem constraintSpace_le_of_subset {z z' : CoordinateModels.CoordinateFamily (ZMod (p ^ (m +
    1)))} {T T' : Finset (Fin 7)} {θ : ℝ} (hT : T ⊆ T')
    (h : ∀ l ∈ T, z l = z' l) : constraintSpace p K (m + 1) N (.t z T' θ) ≤ constraintSpace p K (m + 1) N (.t z' T θ) := by
  refine truncatedAnnihilator_antitone ?_
  rw [← translatedWeightAbove_indicator_congr h]
  exact translatedWeightAbove_mono_weight (indicator_weight_mono hT)

theorem constraintSpace_le_sup_tail {z z' : CoordinateModels.CoordinateFamily (ZMod (p ^ (m +
    1)))} {T T' : Finset (Fin 7)} {θ θ' : ℝ} (hT : T ⊆ T')
    (h : ∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) :
    constraintSpace p K (m + 1) N (.t z T' θ') ≤ constraintSpace p K (m + 1) N (.t z' T (θ' + θ)) ⊔ constraintSpace p K (m +
            1) N (.c EstimateParameters.tailWeights θ) := by
  set S := T.filter fun l : Fin 7 => (l : ℕ) < 4
  have hS : ∀ l ∈ S, z' l = z l := fun l hl => ((Finset.mem_filter.1 hl).elim (h l)).symm
  have hw : ∀ l, indicatorWeight2 T l ≤ indicatorWeight2 S l + (EstimateParameters.tailWeights l : ℝ) := by
    intro l
    rw [congrFun tailWeights_eq_indicator l]
    unfold indicatorWeight2
    split_ifs with h1 h2 h3 <;> try norm_num
    exact h2 (Finset.mem_filter.2 ⟨h1, by fin_cases l <;> simp_all⟩)
  rw [le_iff_bounded_coannihilator_le]
  simp only [constraintSpace, bounded_coannihilator_sup, bounded_coannihilator_annihilator]
  rintro Q ⟨⟨h1, hO⟩, h2, -⟩
  refine ⟨?_, hO⟩
  rw [add_mul] at h1
  have h3 := mem_vanishing_of_weight_split (fun l => NNReal.coe_nonneg _) hw h1 h2
  rw [translatedWeightAbove_indicator_congr hS] at h3
  exact translatedWeightAbove_mono_weight (indicator_weight_mono ((Finset.filter_subset _ _).trans hT)) h3

theorem mem_boundedVectors_of_bounds {d B : ℕ} {ω : Fin d → ℤ} (h : ∀ i, 0 ≤ ω i ∧ ω i ≤ B) : ω ∈ boundedNonnegIntVectors d B := by
  simp only [boundedNonnegIntVectors, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  refine ⟨fun i => ⟨(ω i).toNat, by have := h i; omega⟩, funext fun i => ?_⟩
  simp [Int.toNat_of_nonneg (h i).1]

private theorem map_sig {A B : Type} [CommRing A] [CommRing B] (f : A →+*
    B) (v : Fin 3) (e : ℕ) (z : Fin 3 → A)
    (l : Fin 7) : f (sig v e z l) = sig v e (fun i => f (z i)) l := by
  fin_cases v <;> fin_cases l <;> simp [sig]

private theorem map_pairSignature {A B : Type} [CommRing A] [CommRing B] (f : A →+*
    B) (v : Fin 3) (z : Fin 2 → A)
    (l : Fin 7) : f (pairSignature v z l) = pairSignature v (fun i => f (z i)) l := by
  fin_cases v <;> fin_cases l <;> simp [pairSignature]

theorem eval_sig_X (v : Fin 3) (e : ℕ) (ω : Fin 3 → ℤ) :
    (fun l => eval ω (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) l)) = sig v e ω := by
  funext l
  rw [map_sig (eval ω)]
  simp

theorem eval_pairSignature_X (v : Fin 3) (ω : Fin 2 → ℤ) :
    (fun l => eval ω (pairSignature v (X : Fin 2 → MvPolynomial (Fin 2) ℤ) l)) = pairSignature v ω := by
  funext l
  rw [map_pairSignature (eval ω)]
  simp

theorem totalDegree_sig_le (v : Fin 3) (e : ℕ) (l : Fin 7) :
    (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) l).totalDegree ≤ e + 1 := by
  have hm : ((X 1 : MvPolynomial (Fin 3) ℤ) ^ e * X 2).totalDegree ≤ e + 1 :=
    (totalDegree_mul _ _).trans (add_le_add ((totalDegree_pow _ _).trans (by simp)) (by simp))
  have hs : ((X 1 : MvPolynomial (Fin 3) ℤ) ^ e * X 2 - X 0).totalDegree ≤ e + 1 :=
    (totalDegree_sub _ _).trans (max_le hm (by simp))
  fin_cases v <;> fin_cases l <;> simp [sig] <;> first | exact hm | exact hs

theorem totalDegree_pairSignature_le (v : Fin 3) (l : Fin 7) : (pairSignature v (X : Fin 2 →
    MvPolynomial (Fin 2) ℤ) l).totalDegree ≤ 1 := by
  fin_cases v <;> fin_cases l <;> simp [pairSignature]
  exact (totalDegree_add _ _).trans (max_le (by simp) (by simp))

theorem sig_intCast {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → ℤ) (l : Fin 7) :
    sig v e (fun i => (z i : A)) l = (sig v e z l : ℤ) := by
  simpa using (map_sig (Int.castRingHom A) v e z l).symm

theorem pairSignature_intCast {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → ℤ) (l : Fin 7) :
    pairSignature v (fun i => (z i : A)) l = (pairSignature v z l : ℤ) := by
  simpa using (map_pairSignature (Int.castRingHom A) v z l).symm

theorem truncatedSpace_le_weightAtMost : truncatedSpace p (sevenSlotDepth (m + 1)) K N ≤ weightAtMost p _ K 1 N :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weight_lt_iff.1 hQ a ha).le

theorem indexWeight_pair_linear (a b : ℝ) (x : WittMultiIndex (constantDepth 2 (m + 1))) :
    indexWeight p ![a, b] x = a * indexWeight p (indicatorWeight2 {0}) x + b * indexWeight p (indicatorWeight2 {1}) x := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l <;> simp [indicatorWeight2] <;> ring

theorem integerWittPoint_zero : integerWittPoint p K (0 : Fin 7 → ℤ) = 0 := by
  funext l
  simp [integerWittPoint]

end AuxiliaryTheory.CoordinateModels.WittPolynomials
