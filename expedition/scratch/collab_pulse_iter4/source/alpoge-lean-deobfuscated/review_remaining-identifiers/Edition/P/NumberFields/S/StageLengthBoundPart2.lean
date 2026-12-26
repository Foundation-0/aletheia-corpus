/- Reading edition
Combines normalized dimension inequalities, coordinate agreement, polynomial grid
evaluation and numerical estimates to bound the dimension gain at each stage.
-/

import P.NumberFields.S.StageLengthAndVanishingStatementsPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

namespace StageNormalizedDimensionGainBound

section lists

theorem sum_map_mul_eq_mul_of_const {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]

theorem sum_filter_map_eq_sum_map_ite {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem sum_univ_to_list_filter_map {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [sum_filter_map_eq_sum_map_ite, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section generic2
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ResidueClosureWittVectors p}

theorem normalized_dimension_gain_nonneg (h1 : NormalizedGainProperties) (x x' : LatticeExpression (Constraint ι V)) : 0 ≤ normalizedDimensionGain p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1

theorem normalized_dimension_gain_eq_zero_of_le (h1 : NormalizedGainProperties) {x x' : LatticeExpression (Constraint ι V)} (h : expressionSubspace p dep N y x' ≤ expressionSubspace p dep N y x) :
    normalizedDimensionGain p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h

theorem normalized_dimension_gain_triangle (h1 : NormalizedGainProperties) (x x' x'' : LatticeExpression (Constraint ι V)) :
    normalizedDimensionGain p dep N y x x'' ≤ normalizedDimensionGain p dep N y x x' + normalizedDimensionGain p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1

theorem normalized_dimension_gain_inf_le (h1 : NormalizedGainProperties) (x x' x'' : LatticeExpression (Constraint ι V)) :
    normalizedDimensionGain p dep N y x (x' ⊓ x'') ≤ normalizedDimensionGain p dep N y x x' + normalizedDimensionGain p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1

theorem atom_space_le_of_subset_of_eq_on (hloc : TranslatedAboveMono) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l = y w l) :
    expressionSubspace p dep N y (.atom (.t v T θ)) ≤ expressionSubspace p dep N y (.atom (.t w T' θ)) := by
  show (translatedWeightAbove dep _ (y v) (indicatorWeight2 T) (θ * N)).comap (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype ≤
    (translatedWeightAbove dep _ (y w) (indicatorWeight2 T') (θ * N)).comap (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype
  exact Submodule.comap_mono (hloc p dep (y v) (y w) T T' (θ * N) (fun l hl _ _ => by rw [hc l hl]) hT)

omit [Fintype ι] in
theorem join_expressions_space_le_of_mem {x₀ b : LatticeExpression (Constraint ι V)} {l : List (LatticeExpression (Constraint ι V))} (hb : b ∈ l) :
    expressionSubspace p dep N y (LatticeExpression.joinExpressions x₀ l) ≤ expressionSubspace p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change expressionSubspace p dep N y a ⊓ expressionSubspace p dep N y (LatticeExpression.joinExpressions x₀ t) ≤ expressionSubspace p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

end generic2

theorem weighted_length_le_of_local_bounds {ι V : Type} {len : LatticeExpression (Constraint ι V) → LatticeExpression (Constraint ι V) → ℝ} {r : Rule2 ι V} {o : V}
    {dp : V → ι → ℝ} {e D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e)
    (hP : ∀ f ∈ r.pl, len r.S f.P = D) (hz : ∀ f ∈ r.pl, len r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + e := by
  have h : (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    sum_map_mul_eq_mul_of_const r.pl (fun f => dp r.z f.ϖ * f.g) (fun f => len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [h] at hR
  exact hR

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem coordinate_depth_le (hn : 0 < n) (l : AuxiliaryBounds ι κ φ s) : coordinateDepth ι κ φ n s l ≤ n := by
  rcases l with m | c | depthCase2 | liftCase | u <;> simp [coordinateDepth]; omega

theorem plan_slot_mem_stage_slots (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : AuxiliaryBounds ι κ φ s) ∈ (stageSlots2 κ i : Finset (AuxiliaryBounds ι κ φ s)) := by
  simp [stageSlots2]

theorem stage_slots_mono {i j : Fin s} (h : j ≤ i) : (stageSlots2 κ j : Finset (AuxiliaryBounds ι κ φ s)) ⊆ stageSlots2 κ i := by
  intro l hl
  rcases l with m | c | depthCase2 | ⟨j', m⟩ | u <;> simp [stageSlots2] at hl ⊢
  exact hl.trans h

theorem base_constraint_slots_subset_stage_slots (i : Fin s) : (baseConstraintSlots κ : Finset (AuxiliaryBounds ι κ φ s)) ⊆ stageSlots2 κ i := by
  intro l hl
  rcases l with m | c | depthCase2 | ⟨j', m⟩ | u <;> simp [stageSlots2, baseConstraintSlots] at hl ⊢

end spec

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype κ] in
theorem vertex_witt_eq_of_coordinate_eq {z : ι → ResidueClosureWittVectors p} {ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)} {pl : ℕ → ι}
    {v w : VertexInputIndex ι s (vertexInputBound ι n s k)} {l : AuxiliaryBounds ι κ Unit s}
    (h : inputTupleValue (s := s) (k := k) n z ρ pl v l = inputTupleValue (s := s) (k := k) n z ρ pl w l) :
    vertexWittFamily (s := s) (k := k) n z ρ pl v l = vertexWittFamily (s := s) (k := k) n z ρ pl w l := by
  simp only [vertexWittFamily, CoordinateFamily.iterateFrobenius2, h]

theorem vertex_coordinate_eq_on_earlier_slots (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) {i j : Fin s}
    (h : j ≤ i) (l : AuxiliaryBounds ι κ Unit s) (hl : l ∈ (stageSlots2 κ j : Finset (AuxiliaryBounds ι κ Unit s))) :
    inputTupleValue (s := s) (k := k) n z ρ pl (.inr (.inl j)) l = inputTupleValue (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u
  all_goals first
    | rfl
    | (simp [stageSlots2] at hl; simp [inputTupleValue, hl, hl.trans h])

theorem vertex_coordinate_eq_on_base_slots (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (i : Fin s)
    (l : AuxiliaryBounds ι κ Unit s) (hl : l ∈ (baseConstraintSlots κ : Finset (AuxiliaryBounds ι κ Unit s))) :
    inputTupleValue (s := s) (k := k) n z ρ pl (.inl ()) l = inputTupleValue (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u <;> simp [baseConstraintSlots] at hl <;> rfl

def stageCoordinatePolynomial {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (i : Fin s) :
    AuxiliaryBounds ι κ Unit s → MvPolynomial (Fin d) (ResidueClosureWittVectors p)
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, _))) => X (e (pl j))
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

omit [Fintype κ] in
theorem eval_stage_polynomial_at_grid {d : ℕ} (e : ι ≃ Fin d) (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (vertexInputBound ι n s k + 1)) (l : AuxiliaryBounds ι κ Unit s) :
    eval (fun a => ((g (e.symm a) : ℕ) : ResidueClosureWittVectors p)) (stageCoordinatePolynomial e ρ pl i l) =
      inputTupleValue (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [stageCoordinatePolynomial, inputTupleValue] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

omit [Fintype κ] in
theorem eval_stage_polynomial_at_solution {d : ℕ} (e : ι ≃ Fin d) {z : ι → ResidueClosureWittVectors p} {ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)}
    (pl : ℕ → ι) (i : Fin s) (hρ : ∀ c, eval z (ρ c) = 0) (l : AuxiliaryBounds ι κ Unit s) :
    eval (fun a => z (e.symm a)) (stageCoordinatePolynomial e ρ pl i l) =
      inputTupleValue (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [stageCoordinatePolynomial, inputTupleValue] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def, hρ]

end values


section main
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem stage_space_bound_of_locality (hloc : TranslatedAboveMono) (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (N : ℝ)
    (i : Fin s) :
    expressionSubspace p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl) (baseConstraint (ι := ι) (φ := Unit) (s := s) (k := k) κ n) ≤
      expressionSubspace p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl) (stageConstraint (ι := ι) (φ := Unit) (k := k) κ n i) :=
  atom_space_le_of_subset_of_eq_on hloc (base_constraint_slots_subset_stage_slots i) (fun l hl => vertex_witt_eq_of_coordinate_eq (vertex_coordinate_eq_on_base_slots z ρ pl i l hl))

theorem stage_space_comparison_of_le (hloc : TranslatedAboveMono) (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (N : ℝ)
    {i j : Fin s} (h : j ≤ i) :
    expressionSubspace p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl) (stageConstraint (ι := ι) (φ := Unit) (k := k) κ n j) ≤
      expressionSubspace p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl) (stageConstraint (ι := ι) (φ := Unit) (k := k) κ n i) :=
  atom_space_le_of_subset_of_eq_on hloc (stage_slots_mono h) (fun l hl => vertex_witt_eq_of_coordinate_eq (vertex_coordinate_eq_on_earlier_slots z ρ pl h l hl))

theorem stage_space_bound_of_polynomial_evaluation (hNull2 : FiltrationTransfer) (hTopLeftEqOne : ConstantTupleScaleBounds) (hk : 1 ≤ k) (hsk : s ≤ k) (hι : Fintype.card ι ≤ k)
    (hn : 0 < n) (hnk : n ≤ k) {z : ι → ResidueClosureWittVectors p} {ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)} (pl : ℕ → ι)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) (hp : importedConstantSizeC k < p) {N : ℝ} (hN : (importedConstantSizeC k : ℝ) ≤ N)
    (i : Fin s) :
    expressionSubspace p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl) (stageTupleConstraintJoin (ι := ι) (φ := Unit) (k := k) κ n i) ≤
      expressionSubspace p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl) (stageConstraint (ι := ι) (φ := Unit) (k := k) κ n i) := by
  obtain ⟨-, hθ, -, -, hE, -, -⟩ := hTopLeftEqOne k s hk hsk
  have hR : (0 : ℝ) < importedConstantSizeC k := by unfold importedConstantSizeC; positivity
  have hNPos : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have hThresholdLtP : dimensionDepthBound (Fintype.card ι) n (depthScaleCeiling k s) < p := lt_trans (hE _ _ hι hnk).1 hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((depthScaleCeiling k s : ℕ) : ℝ) * (errorThreshold2 k s * N) := by
    have h0 : (k : ℝ) / errorThreshold2 k s ≤ depthScaleCeiling k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  set e := Fintype.equivFin ι
  have hStageTotalDegreeLeK : ∀ l, (stageCoordinatePolynomial e ρ pl i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
    · simp only [stageCoordinatePolynomial, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · simp only [stageCoordinatePolynomial, totalDegree_X]; exact hk
    · simp only [stageCoordinatePolynomial]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [stageCoordinatePolynomial]
  intro q hq
  change (q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) ∈ translatedWeightAbove (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p)
    (vertexWittFamily (s := s) (k := k) n z ρ pl (.inr (.inl i))) (indicatorWeight2 (stageSlots2 κ i)) (errorThreshold2 k s * N)
  have hQ : (q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) ∈ weightAtMost p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) 1 N :=
    mem_weightAtMost_iff.2 fun a ha => (mem_weight_lt_iff.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤ dimensionDepthBound (Fintype.card ι) n (depthScaleCeiling k s)) →
      (q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) ∈ translatedWeightAbove (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p)
        (CoordinateFamily.iterateFrobenius2 (fun l => n - coordinateDepth ι κ Unit n s l) fun l => eval (fun a => ((ω a : ℤ) : ResidueClosureWittVectors p)) (stageCoordinatePolynomial e ρ pl i l))
        (indicatorWeight2 (stageSlots2 κ i)) (errorThreshold2 k s * N + errorThreshold2 k s * N) := by
    intro ω hω
    let g : ι → Fin (vertexInputBound ι n s k + 1) := fun m =>
      ⟨(ω (e m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    have hg : ∀ a, ((ω a : ℤ) : ResidueClosureWittVectors p) = ((g (e.symm a) : ℕ) : ResidueClosureWittVectors p) := by
      intro a
      have h0 : ((g (e.symm a) : ℕ) : ℤ) = ω a := by
        simp only [g, Equiv.apply_symm_apply]
        exact Int.toNat_of_nonneg (hω a).1
      rw [← h0, Int.cast_natCast]
    have hStageEvalOmega : (fun l => eval (fun a => ((ω a : ℤ) : ResidueClosureWittVectors p)) (stageCoordinatePolynomial e ρ pl i l)) =
        inputTupleValue (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) := by
      funext l
      simp only [hg]
      exact eval_stage_polynomial_at_grid e z ρ pl i g l
    rw [hStageEvalOmega]
    unfold stageTupleConstraintJoin at hq
    have hmem := join_expressions_space_le_of_mem (p := p) (dep := coordinateDepth ι κ Unit n s) (N := N)
      (y := vertexWittFamily (s := s) (k := k) n z ρ pl) (List.mem_map.2 ⟨g, by simp, rfl⟩) hq
    change (q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) ∈ translatedWeightAbove (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p)
      (vertexWittFamily (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))) (indicatorWeight2 (stageSlots2 κ i)) (2 * errorThreshold2 k s * N) at hmem
    rwa [show 2 * errorThreshold2 k s * N = errorThreshold2 k s * N + errorThreshold2 k s * N by ring] at hmem
  have key := hNull2 (Fintype.card ι) n (depthScaleCeiling k s) p hThresholdLtP (AuxiliaryBounds ι κ Unit s) (coordinateDepth ι κ Unit n s)
    (stageCoordinatePolynomial e ρ pl i) k (stageSlots2 κ i) N (errorThreshold2 k s * N) (errorThreshold2 k s * N) q (coordinate_depth_le hn) hStageTotalDegreeLeK
    (mul_pos hθ hNPos) hM hQ hgr (fun a => z (e.symm a))
  have hStageEvalZ : (fun l => eval (fun a => z (e.symm a)) (stageCoordinatePolynomial e ρ pl i l)) =
      inputTupleValue (s := s) (k := k) n z ρ pl (.inr (.inl i)) :=
    funext (eval_stage_polynomial_at_solution e pl i fun c => (hρ c).2)
  rw [hStageEvalZ] at key
  exact key

end main

section size_and_grid_log_bounds

def stageLengthScale (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * hEvalAux7 k)

def inverseStageScale2 (k s : ℕ) : ℝ := 1 / ((importedConstantSizeC k : ℝ) * (growthScale k s 1 * hEvalAux7 k))

theorem inverse_twelve_square_pos {k : ℕ} (hk : 1 ≤ k) : 0 < hEvalAux7 k := by
  have hkReal : (0 : ℝ) < k := by exact_mod_cast hk
  unfold hEvalAux7
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hkReal 2))

theorem inverse_twelve_square_div_sq_le_one {k : ℕ} (hk : 1 ≤ k) : hEvalAux7 k / (k : ℝ) ^ 2 ≤ 1 := by
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkOne
  rw [div_le_one (by linarith)]
  unfold hEvalAux7
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem auxiliary_offset_pos {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < growthScale k s j := by
  have hkReal : (0 : ℝ) < k := by exact_mod_cast hk
  unfold growthScale
  simp only [hj, ↓reduceIte]
  apply mul_pos
  · unfold quadraticFactor
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) hkReal))
  · exact pow_pos (div_pos (inverse_twelve_square_pos hk) (pow_pos hkReal 2)) _

theorem auxiliary_offset_one_le {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : growthScale k s 1 ≤ growthScale k s j := by
  unfold growthScale
  simp only [one_ne_zero, show j ≠ 0 by omega, ↓reduceIte]
  apply mul_le_mul_of_nonneg_left _ (by unfold quadraticFactor; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (inverse_twelve_square_pos hk).le (sq_nonneg _)) (inverse_twelve_square_div_sq_le_one hk) (by omega)

end size_and_grid_log_bounds

end StageNormalizedDimensionGainBound

open StageNormalizedDimensionGainBound in
theorem stage_normalized_dimension_gain_bound : StageNormalizedDimensionGainBound := by
  intro h1 hloc hNull2 hTopLeftEqOne ι κ _ _ n s k hι hκ hn hnk hsk p _ z ρ pl x N dp dq hρ hp hN hNCubeLe hDeg hGapLe hR
  have hk : 1 ≤ k := by omega
  have he := inverse_twelve_square_pos hk
  have hc1 : 0 < growthScale k s 1 := auxiliary_offset_pos hk one_ne_zero
  have hScalePos : (0 : ℝ) < importedConstantSizeC k := by unfold importedConstantSizeC; positivity
  have hA : 0 ≤ stageLengthScale k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ inverseStageScale2 k s := (one_div_pos.2 (mul_pos hScalePos (mul_pos hc1 he))).le
  set Y := vertexWittFamily (s := s) (k := k) n z ρ pl
  have hDpEqDq : ∀ (i : Fin s) (f : Unit), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f := by
    intro i f
    cases f
    exact hDeg i
  let r : ℕ → ℝ := fun j =>
    if h : j < s then normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n ⟨j, h⟩) (leftConstraintExpr κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (leftConstraintExpr κ n x i) :=
    fun i => by simp only [r, i.2, ↓reduceDIte]
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact normalized_dimension_gain_nonneg h1 _ _
    · exact le_rfl
  have hStageBaseZero : ∀ i : Fin s, normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (baseConstraint κ n) = 0 :=
    fun i => normalized_dimension_gain_eq_zero_of_le h1 (stage_space_bound_of_locality hloc z ρ pl N i)
  have hStagePairZero : ∀ i j : Fin s, j ≤ i → normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (stageConstraint κ n j) = 0 :=
    fun i j h => normalized_dimension_gain_eq_zero_of_le h1 (stage_space_comparison_of_le hloc z ρ pl N h)
  have hStageDiagZero : ∀ i : Fin s, normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (stageTupleConstraintJoin κ n i) = 0 :=
    fun i => normalized_dimension_gain_eq_zero_of_le h1 (stage_space_bound_of_polynomial_evaluation hNull2 hTopLeftEqOne hk hsk hι hn hnk pl hρ hp hN i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (stageExpression2 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      exact (hStageBaseZero i).le
    | succ j ih =>
      intro hj
      have hi := i.2
      have hjs : j < s := by omega
      have hji : (⟨j, hjs⟩ : Fin s) ≤ i := show j ≤ (i : ℕ) by omega
      rw [stageExpression2]
      simp only [hjs, ↓reduceDIte]
      rw [Finset.sum_range_succ]
      refine (normalized_dimension_gain_inf_le h1 _ _ _).trans ?_
      have h2' := normalized_dimension_gain_triangle (p := p) (dep := coordinateDepth ι κ Unit n s) (N := N) (y := Y) h1 (stageConstraint κ n i)
        (stageConstraint κ n ⟨j, hjs⟩) (leftConstraintExpr κ n x ⟨j, hjs⟩)
      rw [hStagePairZero i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have hStageRecurrence : ∀ i : Fin s, r i ≤ stageLengthScale k * ∑ j ∈ Finset.range i, r j + inverseStageScale2 k s := by
    intro i
    rw [hrj i]
    have hD : normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (stageExpression2 κ n x i ⊓ stageTupleConstraintJoin κ n i ⊓ baseConstraint κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (normalized_dimension_gain_inf_le h1 _ _ _).trans ?_
      rw [hStageBaseZero i, add_zero]
      refine (normalized_dimension_gain_inf_le h1 _ _ _).trans ?_
      rw [hStageDiagZero i, add_zero]
      exact hpre i i le_rfl
    have hD0 := normalized_dimension_gain_nonneg (p := p) (dep := coordinateDepth ι κ Unit n s) (N := N) (y := Y) h1 (stageConstraint κ n i)
      (stageExpression2 κ n x i ⊓ stageTupleConstraintJoin κ n i ⊓ baseConstraint κ n)
    have hStageComparison := normalized_dimension_gain_nonneg (p := p) (dep := coordinateDepth ι κ Unit n s) (N := N) (y := Y) h1 (stageConstraint κ n i) (leftConstraintExpr κ n x i)
    have hmem : stageRule2 κ n x i (stageExpression2 κ n x i) ∈ (ruleSystem ι κ Unit n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((stageRule2 κ n x i (stageExpression2 κ n x i)).pl.map fun f =>
        dp (stageRule2 κ n x i (stageExpression2 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f) := by
      simp only [stageRule2, List.map_map, Function.comp_def, hDpEqDq]
      exact sum_univ_to_list_filter_map _ _
    have hFilteredSum : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f)) - adjustedWeightThreshold k s (i + 1) (roundedThreshold x i)) *
          normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (leftConstraintExpr κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f)) *
          normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (stageExpression2 κ n x i ⊓ stageTupleConstraintJoin κ n i ⊓ baseConstraint κ n) + 1 / (importedConstantSizeC k : ℝ) := by
      have h := weighted_length_le_of_local_bounds (len := normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y) (o := (.inl () : VertexInputIndex ι s (vertexInputBound ι n s k)))
        (dp := dp) (e := 1 / (importedConstantSizeC k : ℝ))
        (D := normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (stageExpression2 κ n x i ⊓ stageTupleConstraintJoin κ n i ⊓ baseConstraint κ n)) (hR _ hmem)
        (fun f hf => by obtain ⟨hAtZero3, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨hAtZero3, -, rfl⟩ := List.mem_map.1 hf
          exact normalized_dimension_gain_eq_zero_of_le h1 (atom_space_le_of_subset_of_eq_on hloc (Finset.singleton_subset_iff.2 (plan_slot_mem_stage_slots i i hAtZero3))
            (fun l _ => rfl)))
      rw [hsum] at h
      exact h
    have hGapAtI := hGapLe.2.2 i
    have hc : growthScale k s 1 ≤ growthScale k s (i + 1) := auxiliary_offset_one_le hk (by omega)
    have hcpos : 0 < growthScale k s (i + 1) := auxiliary_offset_pos hk (by omega)
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f)
    set X := normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (leftConstraintExpr κ n x i)
    set D := normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (stageExpression2 κ n x i ⊓ stageTupleConstraintJoin κ n i ⊓ baseConstraint κ n)
    set prefixSum := ∑ j ∈ Finset.range i, r j
    set c := growthScale k s (i + 1)
    have h3 : c * hEvalAux7 k * X ≤ c * (k : ℝ) ^ 2 / 3 * prefixSum + 1 / (importedConstantSizeC k : ℝ) := by
      have h4 : c * hEvalAux7 k * X ≤ (S0 - adjustedWeightThreshold k s (i + 1) (roundedThreshold x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith [hGapLe.2.1 i]) hStageComparison
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * prefixSum := mul_le_mul hGapAtI hD hD0 (div_nonneg (mul_nonneg hcpos.le (sq_nonneg _)) (by norm_num))
      linarith
    have hce : 0 < c * hEvalAux7 k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * hEvalAux7 k * (stageLengthScale k * prefixSum + inverseStageScale2 k s) =
        c * (k : ℝ) ^ 2 / 3 * prefixSum + c / ((importedConstantSizeC k : ℝ) * growthScale k s 1) := by
      have heNeZero : hEvalAux7 k ≠ 0 := he.ne'
      have hOffsetNeZero : growthScale k s 1 ≠ 0 := hc1.ne'
      have hR' : (importedConstantSizeC k : ℝ) ≠ 0 := hScalePos.ne'
      unfold stageLengthScale inverseStageScale2
      field_simp
    have e2 : 1 / (importedConstantSizeC k : ℝ) ≤ c / ((importedConstantSizeC k : ℝ) * growthScale k s 1) := by
      rw [div_le_div_iff₀ hScalePos (mul_pos hScalePos hc1)]
      nlinarith
    rw [e1]
    linarith
  have hPartialSumErrorLe : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + inverseStageScale2 k s ≤ (stageLengthScale k + 2) ^ j * inverseStageScale2 k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ stageLengthScale k * ∑ j' ∈ Finset.range j, r j' + inverseStageScale2 k s := hStageRecurrence ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ stageLengthScale k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := hStageRecurrence i
  have hPrefixSumAtI := hPartialSumErrorLe i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left hPrefixSumAtI (by linarith : (0 : ℝ) ≤ stageLengthScale k + 2)
  have hFactorEq : baseSet2 k s i / (importedConstantSizeC k : ℝ) = (stageLengthScale k + 2) ^ ((i : ℕ) + 1) * inverseStageScale2 k s := by
    unfold baseSet2 stageLengthScale inverseStageScale2
    rw [mul_one_div, div_div]
    ring
  rw [hFactorEq, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]

end ArithmeticCore.NumberFields.PrimeSelectionBound
