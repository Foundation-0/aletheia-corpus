/- Reading edition
Combines normalized dimension gain inequalities, agreement of stage coordinates and
polynomial parametrizations of grid points to bound the length at each stage.
-/

import P.Arithmetic.W.WittPointNullMembershipIngredients

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)
variable [Size2]

namespace StageLengthBound

section lists

theorem sum_map_mul_of_constant {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]

theorem sum_map_filter_eq_sum_map_ite3 {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem sum_univ_to_list_filter_eq_sum_filter2 {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [sum_map_filter_eq_sum_map_ite3, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section generic2
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ResidueClosureWittVectors p}

theorem length_nonneg (h1 : NormalizedGainProperties) (x x' : LatticeExpression (Constraint ι V)) : 0 ≤ normalizedDimensionGain p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1

theorem length_eq_zero_of_submodule_le (h1 : NormalizedGainProperties) {x x' : LatticeExpression (Constraint ι V)}
    (h : expressionSubspace p dep N y x' ≤ expressionSubspace p dep N y x) :
    normalizedDimensionGain p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h

theorem length_triangle (h1 : NormalizedGainProperties) (x x' x'' : LatticeExpression (Constraint ι V)) :
    normalizedDimensionGain p dep N y x x'' ≤ normalizedDimensionGain p dep N y x x' + normalizedDimensionGain p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1

theorem length_inf_right_le_add (h1 : NormalizedGainProperties) (x x' x'' : LatticeExpression (Constraint ι V)) :
    normalizedDimensionGain p dep N y x (x' ⊓ x'') ≤ normalizedDimensionGain p dep N y x x' + normalizedDimensionGain p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1

theorem translation_space_mono_of_agree (hloc : TranslatedAboveMono) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l = y w l) :
    expressionSubspace p dep N y (.atom (.t v T θ)) ≤ expressionSubspace p dep N y (.atom (.t w T' θ)) := by
  show (translatedWeightAbove dep _ (y v) (indicatorWeight2 T) (θ * N)).comap (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype ≤
    (translatedWeightAbove dep _ (y w) (indicatorWeight2 T') (θ * N)).comap (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype
  exact Submodule.comap_mono (hloc p dep (y v) (y w) T T' (θ * N)
      (fun l hl _ _ => by rw [hc l hl]) hT)

omit [Fintype ι] in
theorem joinExpressions_space_le_of_mem {x₀ b : LatticeExpression (Constraint ι V)} {l : List (LatticeExpression (Constraint ι V))} (hb : b ∈ l) :
    expressionSubspace p dep N y (LatticeExpression.joinExpressions x₀ l) ≤ expressionSubspace p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change expressionSubspace p dep N y a ⊓ expressionSubspace p dep N y (LatticeExpression.joinExpressions x₀ t) ≤ expressionSubspace p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

end generic2

theorem weighted_rule_length_le {ι V : Type} {len : LatticeExpression (Constraint ι V) → LatticeExpression (Constraint ι V) → ℝ} {r : Rule2 ι V} {o : V}
    {dp : V → ι → ℝ} {e D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
          (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e)
    (hP : ∀ f ∈ r.pl, len r.S f.P = D) (hz : ∀ f ∈ r.pl, len r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + e := by
  have h : (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    sum_map_mul_of_constant r.pl (fun f => dp r.z f.ϖ * f.g)
        (fun f => len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [h] at hR
  exact hR

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem coordinate_depth_le6 (hn : 0 < n) (l : AuxiliaryBounds ι κ φ s) : coordinateDepth ι κ φ n s l ≤ n := by
  rcases l with m | c | coord13 | liftCase | u <;> simp [coordinateDepth]; omega

theorem stage_label_mem_cover (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : AuxiliaryBounds ι κ φ s) ∈ (stageSlots2 κ i : Finset (AuxiliaryBounds ι κ φ s)) := by
  simp [stageSlots2]

theorem stage_slots_subset_of_le2 {i j : Fin s} (h : j ≤ i) : (stageSlots2 κ j : Finset (AuxiliaryBounds ι κ φ s)) ⊆ stageSlots2 κ i := by
  intro l hl
  rcases l with m | c | coord13 | ⟨j', m⟩ | u <;> simp [stageSlots2] at hl ⊢
  exact hl.trans h

theorem base_constraint_slots_subset_cover (i : Fin s) : (baseConstraintSlots κ : Finset (AuxiliaryBounds ι κ φ s)) ⊆ stageSlots2 κ i := by
  intro l hl
  rcases l with m | c | coord13 | ⟨j', m⟩ | u <;> simp [stageSlots2, baseConstraintSlots] at hl ⊢

end spec

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype κ] in
theorem point_eq_of_coordinate_eq {z : ι → ResidueClosureWittVectors p} {ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)} {pl : ℕ → ι}
    {v w : VertexInputIndex ι s (vertexInputBound ι n s k)} {l : AuxiliaryBounds ι κ Unit s}
    (h : inputTupleValue (s := s) (k := k) n z ρ pl v l = inputTupleValue (s := s) (k := k) n z ρ pl w l) :
    vertexWittFamily (s := s) (k := k) n z ρ pl v l = vertexWittFamily (s := s) (k := k) n z ρ pl w l := by
  simp only [vertexWittFamily, CoordinateFamily.iterateFrobenius2, h]

theorem stage_coordinates_agree (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι)
    {i j : Fin s}
    (h : j ≤ i) (l : AuxiliaryBounds ι κ Unit s) (hl : l ∈ (stageSlots2 κ j : Finset (AuxiliaryBounds ι κ Unit s))) :
    inputTupleValue (s := s) (k := k) n z ρ pl (.inr (.inl j)) l =
        inputTupleValue (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u
  all_goals first
    | rfl
    | (simp [stageSlots2] at hl; simp [inputTupleValue, hl, hl.trans h])

theorem stage_agrees_with_origin_on_base (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι)
    (i : Fin s)
    (l : AuxiliaryBounds ι κ Unit s) (hl : l ∈ (baseConstraintSlots κ : Finset (AuxiliaryBounds ι κ Unit s))) :
    inputTupleValue (s := s) (k := k) n z ρ pl (.inl ()) l =
        inputTupleValue (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u <;> simp [baseConstraintSlots] at hl <;> rfl

def stageCoordinatePolynomial {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (i : Fin s) :
    AuxiliaryBounds ι κ Unit s → MvPolynomial (Fin d) (ResidueClosureWittVectors p)
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, _))) => X (e (pl j))
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

omit [Fintype κ] in
theorem eval_stage_polynomial_at_grid {d : ℕ} (e : ι ≃ Fin d) (z : ι → ResidueClosureWittVectors p)
    (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (vertexInputBound ι n s k + 1)) (l : AuxiliaryBounds ι κ Unit s) :
    eval (fun a => ((g (e.symm a) : ℕ) : ResidueClosureWittVectors p)) (stageCoordinatePolynomial e ρ pl i l) =
      inputTupleValue (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [stageCoordinatePolynomial, inputTupleValue] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

omit [Fintype κ] in
theorem eval_stage_polynomial_at_root {d : ℕ} (e : ι ≃ Fin d) {z : ι → ResidueClosureWittVectors p}
    {ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)}
    (pl : ℕ → ι) (i : Fin s) (hρ : ∀ c, eval z (ρ c) = 0) (l : AuxiliaryBounds ι κ Unit s) :
    eval (fun a => z (e.symm a)) (stageCoordinatePolynomial e ρ pl i l) =
      inputTupleValue (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [stageCoordinatePolynomial, inputTupleValue] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def, hρ]

end values

section main
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem base_space_le_stage_space (hloc : TranslatedAboveMono) (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p))
    (pl : ℕ → ι) (N : ℝ)
    (i : Fin s) :
    expressionSubspace p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl)
        (baseConstraint (ι := ι) (φ := Unit) (s := s) (k := k) κ n) ≤
      expressionSubspace p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl)
          (stageConstraint (ι := ι) (φ := Unit) (k := k) κ n i) :=
  translation_space_mono_of_agree hloc (base_constraint_slots_subset_cover i) (fun l hl => point_eq_of_coordinate_eq (stage_agrees_with_origin_on_base z ρ pl i l hl))

theorem earlier_stage_space_le_later (hloc : TranslatedAboveMono) (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p))
    (pl : ℕ → ι) (N : ℝ)
    {i j : Fin s} (h : j ≤ i) :
    expressionSubspace p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl)
        (stageConstraint (ι := ι) (φ := Unit) (k := k) κ n j) ≤
      expressionSubspace p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl)
          (stageConstraint (ι := ι) (φ := Unit) (k := k) κ n i) :=
  translation_space_mono_of_agree hloc (stage_slots_subset_of_le2 h) (fun l hl => point_eq_of_coordinate_eq (stage_coordinates_agree z ρ pl h l hl))

theorem grid_space_le_stage_of_span (hDepthBound4 : GridInterpolationBound Size2.exists_bounded_coeffs_det_ne_zero) (hL : ScaleBounds3 ι κ Unit n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → ResidueClosureWittVectors p} {ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)} (pl : ℕ → ι)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) (hp : Size2.sz k < p) {N : ℝ}
    (hN : (Size2.sz k : ℝ) ≤ N)
    (i : Fin s) :
    expressionSubspace p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl)
        (coordinateStageConstraint (ι := ι) (φ := Unit) (k := k) κ n i) ≤
      expressionSubspace p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl)
          (stageConstraint (ι := ι) (φ := Unit) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < Size2.sz k := by exact_mod_cast
                                           (show 0 < Size2.sz k by have := Size2.hundred_le_lam k; omega)
  have hNPos : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have hSizeBoundLtP : Size2.exists_bounded_coeffs_det_ne_zero (Fintype.card ι) n (depthScaleCeiling k s) < p := lt_trans hL.exists_bounded_coeffs_det_ne_zero hp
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
  have hQ : (q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) ∈ weightAtMost p (coordinateDepth ι κ Unit n s)
      (PrimeCoordinates.PrimeFieldClosure p) 1 N :=
    mem_weightAtMost_iff.2 fun a ha => (mem_weight_lt_iff.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ,
      (∀ a, 0 ≤ ω a ∧ ω a ≤ Size2.exists_bounded_coeffs_det_ne_zero (Fintype.card ι) n (depthScaleCeiling k s)) →
      (q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) ∈ translatedWeightAbove (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p)
        (CoordinateFamily.iterateFrobenius2 (fun l => n - coordinateDepth ι κ Unit n s l) fun l =>
            eval (fun a => ((ω a : ℤ) : ResidueClosureWittVectors p)) (stageCoordinatePolynomial e ρ pl i l))
        (indicatorWeight2 (stageSlots2 κ i)) (errorThreshold2 k s * N + errorThreshold2 k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (gridIndexBound ι n s k + 1) := fun m =>
      ⟨(ω (e m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (vertexInputBound ι n s k + 1) := extendGridIndex2 g₀
    have hg : ∀ a, ((ω a : ℤ) : ResidueClosureWittVectors p) = ((g (e.symm a) : ℕ) : ResidueClosureWittVectors p) := by
      intro a
      have h0 : ((g (e.symm a) : ℕ) : ℤ) = ω a := by
        conv_rhs => rw [← e.apply_symm_apply a]
        exact Int.toNat_of_nonneg (hω _).1
      rw [← h0, Int.cast_natCast]
    have hStageEvalOmega : (fun l => eval (fun a => ((ω a : ℤ) : ResidueClosureWittVectors p)) (stageCoordinatePolynomial e ρ pl i l)) =
        inputTupleValue (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) := by
      funext l
      simp only [hg]
      exact eval_stage_polynomial_at_grid e z ρ pl i g l
    rw [hStageEvalOmega]
    unfold coordinateStageConstraint at hq
    have hmem := joinExpressions_space_le_of_mem (p := p) (dep := coordinateDepth ι κ Unit n s) (N := N)
      (y := vertexWittFamily (s := s) (k := k) n z ρ pl) (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) ∈ translatedWeightAbove (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p)
      (vertexWittFamily (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))) (indicatorWeight2 (stageSlots2 κ i))
          (2 * errorThreshold2 k s * N) at hmem
    rwa [show 2 * errorThreshold2 k s * N = errorThreshold2 k s * N + errorThreshold2 k s * N by ring] at hmem
  have key := hDepthBound4 (Fintype.card ι) n (depthScaleCeiling k s) p hSizeBoundLtP (AuxiliaryBounds ι κ Unit s) (coordinateDepth ι κ Unit n s)
    (stageCoordinatePolynomial e ρ pl i) k (stageSlots2 κ i) N (errorThreshold2 k s * N) (errorThreshold2 k s * N) q (coordinate_depth_le6 hn) hStageTotalDegreeLeK
    (mul_pos hθ hNPos) hM hQ hgr (fun a => z (e.symm a))
  have hStageEvalZ : (fun l => eval (fun a => z (e.symm a)) (stageCoordinatePolynomial e ρ pl i l)) =
      inputTupleValue (s := s) (k := k) n z ρ pl (.inr (.inl i)) :=
    funext (eval_stage_polynomial_at_root e pl i fun c => (hρ c).2)
  rw [hStageEvalZ] at key
  exact key

end main

section size_and_grid_log_bounds2

def stageGrowthCoefficient2 (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * hEvalAux7 k)

def stageLengthError (k s : ℕ) : ℝ := 1 / ((Size2.sz k : ℝ) * (growthScale k s 1 * hEvalAux7 k))

theorem inverse_twelve_square_pos7 {k : ℕ} (hk : 1 ≤ k) : 0 < hEvalAux7 k := by
  have hkPosReal : (0 : ℝ) < k := by exact_mod_cast hk
  unfold hEvalAux7
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hkPosReal 2))

theorem inverse_twelve_square_div_sq_le_one5 {k : ℕ} (hk : 1 ≤ k) : hEvalAux7 k / (k : ℝ) ^ 2 ≤ 1 := by
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkOne
  rw [div_le_one (by linarith)]
  unfold hEvalAux7
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem auxiliary_offset_pos2 {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < growthScale k s j := by
  have hkPosReal : (0 : ℝ) < k := by exact_mod_cast hk
  unfold growthScale
  simp only [hj, ↓reduceIte]
  apply mul_pos
  · unfold quadraticFactor
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) hkPosReal))
  · exact pow_pos (div_pos (inverse_twelve_square_pos7 hk) (pow_pos hkPosReal 2)) _

theorem auxiliary_offset_one_le3 {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : growthScale k s 1 ≤ growthScale k s j := by
  unfold growthScale
  simp only [one_ne_zero, show j ≠ 0 by omega, ↓reduceIte]
  apply mul_le_mul_of_nonneg_left _ (by unfold quadraticFactor; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (inverse_twelve_square_pos7 hk).le (sq_nonneg _)) (inverse_twelve_square_div_sq_le_one5 hk) (by omega)

end size_and_grid_log_bounds2

end StageLengthBound

open StageLengthBound in
theorem stage_length_bound_of_grid_span : StageLengthBound := by
  intro h1 hloc hDepthBound4 ι κ _ _ n s k hι hκ hn hnk hL p _ z ρ pl x N dp dq hρ hp hN hDpCondition hDqCondition hGapLe hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := inverse_twelve_square_pos7 hk
  have hc1 : 0 < growthScale k s 1 := auxiliary_offset_pos2 hk one_ne_zero
  have hSzPos : (0 : ℝ) < Size2.sz k := by exact_mod_cast
                                                (show 0 < Size2.sz k by have := Size2.hundred_le_lam k; omega)
  have hA : 0 ≤ stageGrowthCoefficient2 k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ stageLengthError k s := (one_div_pos.2 (mul_pos hSzPos (mul_pos hc1 he))).le
  set Y := vertexWittFamily (s := s) (k := k) n z ρ pl
  have hDpEq : ∀ (i : Fin s) (f : Unit), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) =
      dq i f := by
    intro i f
    cases f
    exact hDqCondition i
  let r : ℕ → ℝ := fun j =>
    if h : j < s then normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n ⟨j, h⟩) (LeadIndex κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (LeadIndex κ n x i) :=
    fun i => by simp only [r, i.2, ↓reduceDIte]
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact length_nonneg h1 _ _
    · exact le_rfl
  have hStageBaseZero : ∀ i : Fin s, normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (baseConstraint κ n) = 0 :=
    fun i => length_eq_zero_of_submodule_le h1 (base_space_le_stage_space hloc z ρ pl N i)
  have hStagePairZero : ∀ i j : Fin s, j ≤ i → normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (stageConstraint κ n j) = 0 :=
    fun i j h => length_eq_zero_of_submodule_le h1 (earlier_stage_space_le_later hloc z ρ pl N h)
  have hStageDiagZero : ∀ i : Fin s, normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (coordinateStageConstraint κ n i) = 0 :=
    fun i => length_eq_zero_of_submodule_le h1 (grid_space_le_stage_of_span hDepthBound4 hL hk hn pl hρ hp hN i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (prefixExpression2 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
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
      rw [prefixExpression2]
      simp only [hjs, ↓reduceDIte]
      rw [Finset.sum_range_succ]
      refine (length_inf_right_le_add h1 _ _ _).trans ?_
      have h2' := length_triangle (p := p) (dep := coordinateDepth ι κ Unit n s) (N := N) (y := Y) h1
          (stageConstraint κ n i)
        (stageConstraint κ n ⟨j, hjs⟩) (LeadIndex κ n x ⟨j, hjs⟩)
      rw [hStagePairZero i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have hStageRecurrence : ∀ i : Fin s, r i ≤ stageGrowthCoefficient2 k * ∑ j ∈ Finset.range i, r j + stageLengthError k s := by
    intro i
    rw [hrj i]
    have hD : normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (prefixExpression2 κ n x i ⊓ coordinateStageConstraint κ n i ⊓ baseConstraint κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (length_inf_right_le_add h1 _ _ _).trans ?_
      rw [hStageBaseZero i, add_zero]
      refine (length_inf_right_le_add h1 _ _ _).trans ?_
      rw [hStageDiagZero i, add_zero]
      exact hpre i i le_rfl
    have hD0 := length_nonneg (p := p) (dep := coordinateDepth ι κ Unit n s) (N := N) (y := Y) h1 (stageConstraint κ n i)
      (prefixExpression2 κ n x i ⊓ coordinateStageConstraint κ n i ⊓ baseConstraint κ n)
    have hYIndex := length_nonneg (p := p) (dep := coordinateDepth ι κ Unit n s) (N := N) (y := Y) h1 (stageConstraint κ n i)
        (LeadIndex κ n x i)
    have hmem : stageRule2 κ n x i (prefixExpression2 κ n x i) ∈ (Auxiliary4 ι κ Unit n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((stageRule2 κ n x i (prefixExpression2 κ n x i)).pl.map fun f =>
        dp (stageRule2 κ n x i (prefixExpression2 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f) := by
      simp only [stageRule2, List.map_map, Function.comp_def, hDpEq]
      exact sum_univ_to_list_filter_eq_sum_filter2 _ _
    have hFilteredSum : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f)) - adjustedWeightThreshold k s (i + 1) (roundedGamma x i)) *
          normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (LeadIndex κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f)) *
          normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (prefixExpression2 κ n x i ⊓ coordinateStageConstraint κ n i ⊓ baseConstraint κ n) + 1 /
              (Size2.sz k : ℝ) := by
      have h := weighted_rule_length_le (len := normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y)
          (o := (.inl () : VertexInputIndex ι s (vertexInputBound ι n s k)))
        (dp := dp) (e := 1 / (Size2.sz k : ℝ))
        (D := normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (prefixExpression2 κ n x i ⊓ coordinateStageConstraint κ n i ⊓ baseConstraint κ n))
            (hR _ hmem)
        (fun f hf => by obtain ⟨hAtZero3, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨hAtZero3, -, rfl⟩ := List.mem_map.1 hf
          exact length_eq_zero_of_submodule_le h1 (translation_space_mono_of_agree hloc
              (Finset.singleton_subset_iff.2 (stage_label_mem_cover i i hAtZero3))
            (fun l _ => rfl)))
      rw [hsum] at h
      exact h
    have hGapAtI := hGapLe.2.2 i
    have hc : growthScale k s 1 ≤ growthScale k s (i + 1) := auxiliary_offset_one_le3 hk (by omega)
    have hcpos : 0 < growthScale k s (i + 1) := auxiliary_offset_pos2 hk (by omega)
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f)
    set X := normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (LeadIndex κ n x i)
    set D := normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N Y (stageConstraint κ n i) (prefixExpression2 κ n x i ⊓ coordinateStageConstraint κ n i ⊓ baseConstraint κ n)
    set prefixSum := ∑ j ∈ Finset.range i, r j
    set c := growthScale k s (i + 1)
    have h3 : c * hEvalAux7 k * X ≤ c * (k : ℝ) ^ 2 / 3 * prefixSum + 1 / (Size2.sz k : ℝ) := by
      have h4 : c * hEvalAux7 k * X ≤ (S0 - adjustedWeightThreshold k s (i + 1) (roundedGamma x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith [hGapLe.2.1 i]) hYIndex
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * prefixSum :=
          mul_le_mul hGapAtI hD hD0 (div_nonneg (mul_nonneg hcpos.le (sq_nonneg _)) (by norm_num))
      linarith
    have hce : 0 < c * hEvalAux7 k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * hEvalAux7 k * (stageGrowthCoefficient2 k * prefixSum + stageLengthError k s) =
        c * (k : ℝ) ^ 2 / 3 * prefixSum + c / ((Size2.sz k : ℝ) * growthScale k s 1) := by
      have heNeZero : hEvalAux7 k ≠ 0 := he.ne'
      have hOffsetOneNeZero : growthScale k s 1 ≠ 0 := hc1.ne'
      have hR' : (Size2.sz k : ℝ) ≠ 0 := hSzPos.ne'
      unfold stageGrowthCoefficient2 stageLengthError
      field_simp
    have e2 : 1 / (Size2.sz k : ℝ) ≤ c / ((Size2.sz k : ℝ) * growthScale k s 1) := by
      rw [div_le_div_iff₀ hSzPos (mul_pos hSzPos hc1)]
      nlinarith
    rw [e1]
    linarith
  have hPartialSumBound : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + stageLengthError k s ≤
      (stageGrowthCoefficient2 k + 2) ^ j * stageLengthError k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ stageGrowthCoefficient2 k * ∑ j' ∈ Finset.range j, r j' + stageLengthError k s := hStageRecurrence ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega))
          (by linarith : (0 : ℝ) ≤ stageGrowthCoefficient2 k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := hStageRecurrence i
  have hPrefixSumAtI := hPartialSumBound i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left hPrefixSumAtI (by linarith : (0 : ℝ) ≤ stageGrowthCoefficient2 k + 2)
  have hStageDivSizeEq : baseSet2 k s i / (Size2.sz k : ℝ) = (stageGrowthCoefficient2 k + 2) ^ ((i : ℕ) + 1) * stageLengthError k s := by
    unfold baseSet2 stageGrowthCoefficient2 stageLengthError
    rw [mul_one_div, div_div]
    ring
  rw [hStageDivSizeEq, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]

end ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
