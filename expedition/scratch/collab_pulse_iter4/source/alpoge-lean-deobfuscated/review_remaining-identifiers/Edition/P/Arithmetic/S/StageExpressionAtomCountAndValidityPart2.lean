/- Reading edition
Bounds atom counts of iteratively built constraint expressions by powers of k+2, and shows
every atom satisfies the size and support validity predicate, using weight and coefficient
bounds.
-/

import P.Arithmetic.C.ConstantTupleReductionStatementsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

namespace StageExpressionBounds

theorem atom_count_inf3 {α : Type} (a b : LatticeExpression α) : atomCount (a ⊓ b) = atomCount a + atomCount b := rfl
theorem atom_count_atom2 {α : Type} (a : α) : atomCount (LatticeExpression.atom a) = 1 := rfl
theorem every_atom_inf_iff4 {α : Type} (q : α → Prop) (a b : LatticeExpression α) : (a ⊓ b).everyAtom q ↔ a.everyAtom q ∧ b.everyAtom q := Iff.rfl

theorem atom_count_join_expressions5 {α : Type} (x₀ : LatticeExpression α) : ∀ l : List (LatticeExpression α), atomCount (LatticeExpression.joinExpressions x₀ l) = atomCount x₀ + (l.map atomCount).sum
  | [] => by simp [LatticeExpression.joinExpressions]
  | a :: l => by
    have ih := atom_count_join_expressions5 x₀ l
    simp only [LatticeExpression.joinExpressions] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, atomCount, ih]
    omega

theorem everyAtom_supList {α : Type} {q : α → Prop} (x₀ : LatticeExpression α) (h₀ : x₀.everyAtom q) :
    ∀ l : List (LatticeExpression α), (∀ w ∈ l, w.everyAtom q) → (LatticeExpression.joinExpressions x₀ l).everyAtom q
  | [], _ => by simpa [LatticeExpression.joinExpressions] using h₀
  | a :: l, h => by
    have ih := everyAtom_supList x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [LatticeExpression.joinExpressions] at ih ⊢
    simp only [List.foldr_cons, LatticeExpression.everyAtom]
    exact ⟨h a (by simp), ih⟩

theorem atom_count_rule_K_le {ι V : Type} (o : V) (r : Rule2 ι V) (c : ℕ) (h : ∀ f ∈ r.pl, atomCount f.P ≤ c) :
    atomCount (r.K o) ≤ 1 + r.pl.length * (c + 1) := by
  have key : ∀ L : List (RulePiece ι V), (∀ f ∈ L, atomCount f.P ≤ c) →
      ((L.map fun f => f.P ⊓ LatticeExpression.atom (Constraint.t o {f.ϖ} (f.g + r.θ))).map atomCount).sum ≤ L.length * (c + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, atom_count_inf3, atom_count_atom2]
      nlinarith
  unfold Rule2.K
  rw [atom_count_join_expressions5, atom_count_atom2]
  exact Nat.add_le_add_left (key r.pl h) 1

theorem every_atom_rule_K {ι V : Type} (o : V) (r : Rule2 ι V) (q : Constraint ι V → Prop) (hc : q (Constraint.c r.ω r.γ))
    (hLiftedConstraints : ∀ f ∈ r.pl, f.P.everyAtom q ∧ q (Constraint.t o {f.ϖ} (f.g + r.θ))) : (r.K o).everyAtom q := by
  unfold Rule2.K
  refine everyAtom_supList (q := q) (LatticeExpression.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (every_atom_inf_iff4 q _ _).2 ⟨(hLiftedConstraints f hf).1, (hLiftedConstraints f hf).2⟩

section size_and_grid_log_bounds
variable {k s : ℕ}

private theorem inverse_twelve_square_pos5 (hk : 1 ≤ k) : 0 < hEvalAux7 k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold hEvalAux7; positivity

theorem inverse_twelve_square_le_one2 (hk : 1 ≤ k) : hEvalAux7 k ≤ 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold hEvalAux7
  rw [div_le_one (by positivity)]
  nlinarith

private theorem auxiliary_offset_nonneg (hk : 1 ≤ k) (j : ℕ) : 0 ≤ growthScale k s j := by
  have he := inverse_twelve_square_pos5 hk
  unfold growthScale quadraticFactor
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)

theorem auxiliary_offset_le_one (hk : 1 ≤ k) (j : ℕ) : growthScale k s j ≤ 1 := by
  have he0 := inverse_twelve_square_pos5 hk
  have he1 := inverse_twelve_square_le_one2 hk
  have hOneLeK18 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold growthScale quadraticFactor
  split_ifs
  · norm_num
  · have h1 : 1 / (4 * ((k : ℝ) ^ 2 + k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ hEvalAux7 k / (k : ℝ) ^ 2 := div_nonneg he0.le (by positivity)
    have h2 : hEvalAux7 k / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1 / (4 * ((k : ℝ) ^ 2 + k)) * (hEvalAux7 k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 * 1 :=
          mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1

theorem complex_equality_nonneg (hk : 1 ≤ k) : 0 ≤ errorThreshold2 k s := by
  unfold errorThreshold2
  exact div_nonneg (mul_nonneg (auxiliary_offset_nonneg hk 1) (inverse_twelve_square_pos5 hk).le) (by positivity)

theorem complex_equality_le_one (hk : 1 ≤ k) : errorThreshold2 k s ≤ 1 := by
  have hOneLeK18 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold errorThreshold2
  rw [div_le_one (by positivity)]
  have := mul_le_mul (auxiliary_offset_le_one (s := s) hk 1) (inverse_twelve_square_le_one2 hk) (inverse_twelve_square_pos5 hk).le zero_le_one
  nlinarith

theorem stage_error_nonneg2 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ stageError k s j :=
  mul_nonneg (by positivity) (complex_equality_nonneg hk)

theorem stage_error_le_one_add_two_mul2 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) : stageError k s j ≤ 1 + 2 * k := by
  unfold stageError
  have h1 : ((s - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0 : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := complex_equality_nonneg (s := s) hk
  have h3 := complex_equality_le_one (s := s) hk
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * ((s - j : ℕ) : ℝ)) (by linarith : (0 : ℝ) ≤ 1 - errorThreshold2 k s)]

theorem nonnegative_offset_gap_le_k (hk : 1 ≤ k) (j G : ℕ) (hG : G ≤ k) : nonnegativeOffsetGap k s j G ≤ k := by
  unfold nonnegativeOffsetGap hShiftEq3
  have hc := auxiliary_offset_le_one (s := s) hk j
  have hc' := auxiliary_offset_nonneg (s := s) hk (j - 1)
  have hθ := complex_equality_nonneg (s := s) hk
  have hGNonneg : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hGLeK : (G : ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith [mul_nonneg hGNonneg (by linarith : (0 : ℝ) ≤ 2 * growthScale k s (j - 1) + 4 * errorThreshold2 k s),
    mul_le_mul_of_nonneg_left hc hGNonneg]

theorem adjusted_weight_threshold_nonneg2 (hk : 1 ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') : 0 ≤ adjustedWeightThreshold k s j γ' := by
  unfold adjustedWeightThreshold
  have := mul_nonneg (auxiliary_offset_nonneg (s := s) hk j) hγ
  have := stage_error_nonneg2 (s := s) hk j
  have := complex_equality_nonneg (s := s) hk
  linarith

theorem adjusted_weight_threshold_le2 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') (hγ' : γ' ≤ (k : ℝ) ^ 2) :
    adjustedWeightThreshold k s j γ' ≤ (k : ℝ) ^ 2 + 2 * k + 2 := by
  unfold adjustedWeightThreshold
  have := mul_le_mul (auxiliary_offset_le_one (s := s) hk j) hγ' hγ zero_le_one
  have := stage_error_le_one_add_two_mul2 hk hs j
  have := complex_equality_le_one (s := s) hk
  linarith

theorem quadratic_le_constantSize (hTopLeftEqOne : ConstantTupleScaleBounds) (hk : 1 ≤ k) (hs : s ≤ k) : k ^ 2 + 2 * k + 2 ≤ importedConstantSizeC k := by
  have := (hTopLeftEqOne k s hk hs).2.2.2.2.2.1
  nlinarith

theorem add_le_mul_of_le (W K G k : ℕ) (h : K ≤ 1 + k * (W + G + 2)) : W + K + G + 3 ≤ (k + 2) * (W + G + 3) := by
  nlinarith

end size_and_grid_log_bounds


section indeterminateValues2
variable {ι V : Type}
theorem within_bounds_t_iff2 (R : ℕ) (z : V) (T : Finset ι) (θ : ℝ) :
    (Constraint.t z T θ : Constraint ι V).withinBounds R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
theorem within_bounds_c_iff2 (R : ℕ) (ω : ι → ℝ≥0) (γ : ℝ) :
    (Constraint.c ω γ : Constraint ι V).withinBounds R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R := Iff.rfl
theorem supportedOn_t_iff (A : Set V) (z : V) (T : Finset ι) (θ : ℝ) : (Constraint.t z T θ : Constraint ι V).Support2 A ↔ z ∈ A := Iff.rfl
theorem supported_on_c2 (A : Set V) (ω : ι → ℝ≥0) (γ : ℝ) : (Constraint.c ω γ : Constraint ι V).Support2 A := trivial
end indeterminateValues2

section ruleSystem
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def smallVertices (ι : Type) (s B : ℕ) : Set (VertexInputIndex ι s B) := {v | ∀ i, v ≠ .inr (.inl i)}

def TaggedIndex (ι κ φ : Type) (s B k : ℕ) (a : Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s B)) : Prop :=
  a.withinBounds (importedConstantSizeC k) ∧ a.Support2 (smallVertices ι s B)

theorem origin_mem_small_vertices (B : ℕ) : (Sum.inl () : VertexInputIndex ι s B) ∈ smallVertices ι s B := by simp [smallVertices]
theorem grid_vertex_mem_small_vertices (B : ℕ) (i : Fin s) (g : ι → Fin (B + 1)) :
    (Sum.inr (Sum.inr (i, g)) : VertexInputIndex ι s B) ∈ smallVertices ι s B := by simp [smallVertices]

theorem unit_mem_cover (i : Fin s) : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : AuxiliaryBounds ι κ φ s) ∈ stageSlots2 κ i := by
  simp [stageSlots2]
theorem unit_mem_base_constraint_slots : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : AuxiliaryBounds ι κ φ s) ∈ baseConstraintSlots κ := by
  simp [baseConstraintSlots]

theorem coordWeight_mem_interval (hR : 3 ≤ importedConstantSizeC k) (x : RuleParameters ι φ s k) (l : ι) :
    2 / (importedConstantSizeC k : ℝ) ≤ (roundedWeight x l : ℝ) ∧ (roundedWeight x l : ℝ) ≤ 1 - 1 / (importedConstantSizeC k : ℝ) := by
  have hWitness : (x.1 l : ℕ) < importedConstantSizeC k := (x.1 l).isLt
  have hTwoLeMax : 2 ≤ max 2 (x.1 l : ℕ) := le_max_left _ _
  have hm : max 2 (x.1 l : ℕ) + 1 ≤ importedConstantSizeC k := by
    have : max 2 (x.1 l : ℕ) ≤ importedConstantSizeC k - 1 := max_le (by omega) (by omega)
    omega
  have e : (roundedWeight x l : ℝ) = ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) / (importedConstantSizeC k : ℝ) := by
    rw [roundedWeight, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have hSizePos2 : (0 : ℝ) < importedConstantSizeC k := by exact_mod_cast (show 0 < importedConstantSizeC k by omega)
  have hTwoLeMaxReal : (2 : ℝ) ≤ ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) := by exact_mod_cast hTwoLeMax
  have hCastMaxSuccLeC : ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) + 1 ≤ importedConstantSizeC k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right hTwoLeMaxReal hSizePos2.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one hSizePos2]
  exact hCastMaxSuccLeC

theorem extendedWeight_eq_coord_or_one (x : RuleParameters ι φ s k) (l : AuxiliaryBounds ι κ φ s) : (∃ l', baseWeight3 x l = roundedWeight x l') ∨ baseWeight3 x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]

theorem extendedWeight_mem_interval (hR : 3 ≤ importedConstantSizeC k) (x : RuleParameters ι φ s k) (l : AuxiliaryBounds ι κ φ s) :
    2 / (importedConstantSizeC k : ℝ) ≤ (baseWeight3 x l : ℝ) ∧ (baseWeight3 x l : ℝ) ≤ 1 := by
  have hSizePos2 : (0 : ℝ) < importedConstantSizeC k := by exact_mod_cast (show 0 < importedConstantSizeC k by omega)
  have hThreeLe8 : (3 : ℝ) ≤ importedConstantSizeC k := by exact_mod_cast hR
  rcases extendedWeight_eq_coord_or_one x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := coordWeight_mem_interval hR x l'
    have hp : 0 ≤ 1 / (importedConstantSizeC k : ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one hSizePos2]; linarith, le_rfl⟩

private theorem extendedWeight_le_one (hR : 3 ≤ importedConstantSizeC k) (x : RuleParameters ι φ s k) (l : AuxiliaryBounds ι κ φ s) : baseWeight3 x l ≤ 1 := by
  have := (extendedWeight_mem_interval hR x l).2
  exact_mod_cast this

theorem heightRatio_nonneg_le_sq (hk : 1 ≤ k) (x : RuleParameters ι φ s k) (i : Fin s) : 0 ≤ roundedThreshold x i ∧ roundedThreshold x i ≤ (k : ℝ) ^ 2 := by
  have hSizePos2 : (0 : ℝ) < importedConstantSizeC k := by exact_mod_cast (show 0 < importedConstantSizeC k from Nat.one_le_two_pow)
  have hWitness : (x.2.1 i : ℕ) ≤ k * k * importedConstantSizeC k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have hSecondCoordLeKSqC : ((x.2.1 i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * importedConstantSizeC k := by
    rw [sq]; exact_mod_cast hWitness
  unfold roundedThreshold
  exact ⟨by positivity, by rw [div_le_iff₀ hSizePos2]; exact hSecondCoordLeKSqC⟩


theorem atom_count_product_le_sections (i : Fin s) :
    atomCount (stageTupleConstraintJoin κ n i : LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k)))) = 1 + (vertexInputBound ι n s k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ {β : Type} (L : List β) (f : β → LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k)))),
      (∀ b, atomCount (f b) = 1) → ((L.map f).map atomCount).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold stageTupleConstraintJoin
  rw [atom_count_join_expressions5, atom_count_atom2, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem stage_rule_piece_spec2 (x : RuleParameters ι φ s k) (i : Fin s) (P : LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k))))
    {f : RulePiece (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k))} (hf : f ∈ (stageRule2 κ n x i P).pl) :
    f.P = P ⊓ stageTupleConstraintJoin κ n i ⊓ baseConstraint κ n ∧
      ∃ f' : φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = nonnegativeOffsetGap k s j (x.2.2.1 i f') := by
  simp only [stageRule2, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩

theorem stage_rule_length_le_k (hφ : Fintype.card φ ≤ k) (x : RuleParameters ι φ s k) (i : Fin s)
    (P : LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k)))) : (stageRule2 κ n x i P).pl.length ≤ k := by
  simp only [stageRule2, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)

theorem atom_count_stage_rule_K_le (hφ : Fintype.card φ ≤ k) (x : RuleParameters ι φ s k) (i : Fin s)
    (P : LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k)))) :
    atomCount ((stageRule2 κ n x i P).K (.inl ())) ≤ 1 + k * (atomCount P + (1 + (vertexInputBound ι n s k + 1) ^ Fintype.card ι) + 2) := by
  have h := atom_count_rule_K_le (Sum.inl ()) (stageRule2 κ n x i P) (atomCount P + (1 + (vertexInputBound ι n s k + 1) ^ Fintype.card ι) + 1)
    (fun f hf => by rw [(stage_rule_piece_spec2 x i P hf).1, atom_count_inf3, atom_count_inf3, atom_count_product_le_sections]; exact le_rfl)
  have hl := stage_rule_length_le_k (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1

theorem stageExpression_succ (x : RuleParameters ι φ s k) (j : ℕ) : stageExpression2 κ n x (j + 1) =
    if h : j < s then stageExpression2 κ n x j ⊓ leftConstraintExpr κ n x ⟨j, h⟩ else stageExpression2 κ n x j := rfl

theorem atomCount_stageExpression_le_pow (hφ : Fintype.card φ ≤ k) (x : RuleParameters ι φ s k) : ∀ j : ℕ,
    atomCount (stageExpression2 κ n x j) + (1 + (vertexInputBound ι n s k + 1) ^ Fintype.card ι) + 3 ≤
      (k + 2) ^ j * ((1 + (vertexInputBound ι n s k + 1) ^ Fintype.card ι) + 4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1 + _ + 3 ≤ _
    omega
  | j + 1 => by
    have ih := atomCount_stageExpression_le_pow hφ x j
    rw [stageExpression_succ]
    split_ifs with h
    · rw [atom_count_inf3]
      have hK : atomCount (leftConstraintExpr κ n x ⟨j, h⟩) ≤
          1 + k * (atomCount (stageExpression2 κ n x j) + (1 + (vertexInputBound ι n s k + 1) ^ Fintype.card ι) + 2) :=
        atom_count_stage_rule_K_le hφ x ⟨j, h⟩ (stageExpression2 κ n x j)
      calc atomCount (stageExpression2 κ n x j) + atomCount (leftConstraintExpr κ n x ⟨j, h⟩) + (1 + (vertexInputBound ι n s k + 1) ^ Fintype.card ι) + 3
          ≤ (k + 2) * (atomCount (stageExpression2 κ n x j) + (1 + (vertexInputBound ι n s k + 1) ^ Fintype.card ι) + 3) := add_le_mul_of_le _ _ _ _ hK
        _ ≤ (k + 2) * ((k + 2) ^ j * ((1 + (vertexInputBound ι n s k + 1) ^ Fintype.card ι) + 4)) := Nat.mul_le_mul_left _ ih
        _ = (k + 2) ^ (j + 1) * ((1 + (vertexInputBound ι n s k + 1) ^ Fintype.card ι) + 4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem atomCount_stageExpression_eq_sum (x : RuleParameters ι φ s k) : ∀ j : ℕ, atomCount (stageExpression2 κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h : i < s then atomCount (leftConstraintExpr κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j + 1 => by
    rw [Finset.sum_range_succ, stageExpression_succ]
    split_ifs with h
    · rw [atom_count_inf3, atomCount_stageExpression_eq_sum x j]; omega
    · rw [atomCount_stageExpression_eq_sum x j]; omega

theorem quadratic_base_le_power (hTopLeftEqOne : ConstantTupleScaleBounds) (hk : 1 ≤ k) (hs : s ≤ k) (hι : Fintype.card ι ≤ k) (hφ : Fintype.card φ ≤ k)
    (hnk : n ≤ k) (x : RuleParameters ι φ s k) : ((List.finRange s).map fun i => atomCount (leftConstraintExpr κ n x i)).sum ≤ importedConstantSizeC k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1 : ∑ i : Fin s, atomCount (leftConstraintExpr κ n x i) =
      ∑ i ∈ Finset.range s, (if h : i < s then atomCount (leftConstraintExpr κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then atomCount (leftConstraintExpr κ n x ⟨i, h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := atomCount_stageExpression_eq_sum (κ := κ) (n := n) x s
  have h3 := atomCount_stageExpression_le_pow (κ := κ) (n := n) hφ x s
  have hB := ((hTopLeftEqOne k s hk hs).2.2.2.2.1 (Fintype.card ι) n hι hnk).2.2
  have h4 : (k + 2) ^ s ≤ (k + 2) ^ (2 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : (vertexInputBound ι n s k + 1) ^ Fintype.card ι ≤ (hRename2 (Fintype.card ι) n k s + 2) ^ k :=
    (Nat.pow_le_pow_left (by unfold vertexInputBound; omega) _).trans (Nat.pow_le_pow_right (by omega) hι)
  have hPowMulCardBound : (k + 2) ^ s * ((1 + (vertexInputBound ι n s k + 1) ^ Fintype.card ι) + 4) ≤
      (k + 2) ^ (2 * k + 2) * ((hRename2 (Fintype.card ι) n k s + 2) ^ k + 8) :=
    Nat.mul_le_mul h4 (by omega)
  omega

section hRelation3
variable (hk : 1 ≤ k) (hs : s ≤ k) (hR : (k : ℝ) ^ 2 + 2 * k + 2 ≤ importedConstantSizeC k) (hThreeLe8 : 3 ≤ importedConstantSizeC k)
include hk hR

theorem everyAtom_baseAtom_valid : (baseConstraint κ n : LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k)))).everyAtom (TaggedIndex ι κ φ s (vertexInputBound ι n s k) k) :=
  ⟨(within_bounds_t_iff2 _ _ _ _).2 ⟨⟨_, unit_mem_base_constraint_slots⟩, complex_equality_nonneg hk, by nlinarith [complex_equality_le_one (s := s) hk]⟩, origin_mem_small_vertices _⟩

theorem everyAtom_productGrid_valid (i : Fin s) :
    (stageTupleConstraintJoin κ n i : LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k)))).everyAtom (TaggedIndex ι κ φ s (vertexInputBound ι n s k) k) := by
  have h0 := complex_equality_nonneg (s := s) hk
  have h1 := complex_equality_le_one (s := s) hk
  unfold stageTupleConstraintJoin
  refine everyAtom_supList (q := TaggedIndex ι κ φ s (vertexInputBound ι n s k) k) _ ?_ _ ?_
  · exact ⟨(within_bounds_t_iff2 _ _ _ _).2 ⟨⟨_, unit_mem_cover i⟩, by linarith, by nlinarith⟩, grid_vertex_mem_small_vertices _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(within_bounds_t_iff2 _ _ _ _).2 ⟨⟨_, unit_mem_cover i⟩, by linarith, by nlinarith⟩, grid_vertex_mem_small_vertices _ i _⟩

include hs hThreeLe8 in
theorem everyAtom_stageRule_valid (x : RuleParameters ι φ s k) (i : Fin s) (P : LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k))))
    (hP : P.everyAtom (TaggedIndex ι κ φ s (vertexInputBound ι n s k) k)) :
    ((stageRule2 κ n x i P).K (.inl ())).everyAtom (TaggedIndex ι κ φ s (vertexInputBound ι n s k) k) := by
  have h0 := complex_equality_nonneg (s := s) hk
  have h1 := complex_equality_le_one (s := s) hk
  have hg := heightRatio_nonneg_le_sq hk x i
  apply every_atom_rule_K
  · refine ⟨(within_bounds_c_iff2 _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩, supported_on_c2 _ _ _⟩
    · show stageWeight3 κ x i l ≤ 1
      unfold stageWeight3
      split_ifs
      exacts [extendedWeight_le_one hThreeLe8 x l, zero_le_one]
    · show 1 / 2 ≤ stageWeight3 κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold stageWeight3
      rw [if_pos (unit_mem_cover i)]
      show (1 / 2 : ℝ≥0) ≤ 1
      norm_num
    · exact adjusted_weight_threshold_nonneg2 hk _ hg.1
    · exact (adjusted_weight_threshold_le2 hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := stage_rule_piece_spec2 x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, everyAtom_productGrid_valid hk hR i⟩, everyAtom_baseAtom_valid hk hR⟩
    · have hG := nonnegative_offset_gap_le_k (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(within_bounds_t_iff2 _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, origin_mem_small_vertices _⟩
      · show 0 ≤ f.g + errorThreshold2 k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g + errorThreshold2 k s ≤ _
        rw [hgf]
        nlinarith

include hs hThreeLe8 in
theorem everyAtom_stageExpression_valid (x : RuleParameters ι φ s k) : ∀ j : ℕ, (stageExpression2 κ n x j).everyAtom (TaggedIndex ι κ φ s (vertexInputBound ι n s k) k)
  | 0 => everyAtom_baseAtom_valid hk hR
  | j + 1 => by
    rw [stageExpression_succ]
    split_ifs with h
    · exact (every_atom_inf_iff4 _ _ _).2 ⟨everyAtom_stageExpression_valid x j, everyAtom_stageRule_valid hk hs hR hThreeLe8 x ⟨j, h⟩ _ (everyAtom_stageExpression_valid x j)⟩
    · exact everyAtom_stageExpression_valid x j
end hRelation3

end ruleSystem

end StageExpressionBounds

theorem constraint_size_statement_holds (hTopLeftEqOne : ConstantTupleScaleBounds) : SizeAndRuleSystemWellFormed := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs
  have hk : 1 ≤ k := by omega
  have hE := (hTopLeftEqOne k s hk hs).2.2.2.2.2.1
  have hR : k ^ 2 + 2 * k + 2 ≤ importedConstantSizeC k := by nlinarith
  have hThreeLe8 : 3 ≤ importedConstantSizeC k := by nlinarith
  have hQuadraticLeC : (k : ℝ) ^ 2 + 2 * k + 2 ≤ importedConstantSizeC k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ importedConstantSizeC k by omega), (show 0 < importedConstantSizeC k by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (AuxiliaryBounds ι κ φ s) ≤ importedConstantSizeC k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < coordinateDepth ι κ φ n s l ∧ coordinateDepth ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2 / ((importedConstantSizeC k : ℕ) : ℝ) ≤ (baseWeight3 x l : ℝ) ∧ (baseWeight3 x l : ℝ) ≤ 2 - 1 / ((importedConstantSizeC k : ℕ) : ℝ)
    have h := StageExpressionBounds.extendedWeight_mem_interval hThreeLe8 x l
    have hSizePos2 : (1 : ℝ) ≤ importedConstantSizeC k := by exact_mod_cast (show 1 ≤ importedConstantSizeC k by omega)
    have : 1 / ((importedConstantSizeC k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hSizePos2
    exact ⟨h.1, by linarith [h.2]⟩
  · exact StageExpressionBounds.origin_mem_small_vertices _
  · show (((List.finRange s).map fun i => stageRule2 κ n x i (stageExpression2 κ n x i)).map
      fun r => atomCount (r.K (Sum.inl ()))).sum ≤ importedConstantSizeC k
    rw [List.map_map]
    exact StageExpressionBounds.quadratic_base_le_power hTopLeftEqOne hk hs hι hφ hnk x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, StageExpressionBounds.everyAtom_stageRule_valid hk hs hQuadraticLeC hThreeLe8 x i _ (StageExpressionBounds.everyAtom_stageExpression_valid hk hs hQuadraticLeC hThreeLe8 x i), ?_⟩
    · show Constraint.withinBounds (importedConstantSizeC k) (Constraint.t (Sum.inr (Sum.inl i) : VertexInputIndex ι s (vertexInputBound ι n s k)) (stageSlots2 κ i) (errorThreshold2 k s))
      exact (StageExpressionBounds.within_bounds_t_iff2 _ _ _ _).2 ⟨⟨_, StageExpressionBounds.unit_mem_cover i⟩, StageExpressionBounds.complex_equality_nonneg hk,
        by nlinarith [StageExpressionBounds.complex_equality_le_one (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := StageExpressionBounds.stage_rule_piece_spec2 x i _ hf
      refine ⟨?_, ?_⟩
      · show coordinateDepth ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _

end ArithmeticCore.ConstantTuple2
