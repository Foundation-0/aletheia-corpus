/- Reading edition
Proves list-sum identities, basic properties of relative dimension gain, stage-set
monotonicity and evaluation congruences for stage polynomials, then combines them to bound
the relative gain of each stage lead expression.
-/

import P.Arithmetic.I.InertiaArgumentStepStatementsPart2
import P.CoordinateModels.W.WittWeightFiltrationsAndTruncatedDuality

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

variable [Size2]

section lists

theorem sum_map_mul_eq_sum_mul_of_const {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]

theorem sum_filter_map_eq_sum_map_ite2 {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem sum_univ_to_list_filter_eq_sum_filter {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [sum_filter_map_eq_sum_map_ite2, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section generic2
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ℤ}

theorem relative_dimension_gain_nonneg2 (h1 : PointMorphisms) (x x' : LatticeExpression (Constraint ι V)) : 0 ≤ relativeDimensionGain p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1

theorem relative_dimension_gain_eq_zero_of_le2 (h1 : PointMorphisms) {x x' : LatticeExpression (Constraint ι V)} (h : expressionSubmodule p dep N y x' ≤ expressionSubmodule p dep N y x) :
    relativeDimensionGain p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h

theorem relative_dimension_gain_triangle2 (h1 : PointMorphisms) (x x' x'' : LatticeExpression (Constraint ι V)) :
    relativeDimensionGain p dep N y x x'' ≤ relativeDimensionGain p dep N y x x' + relativeDimensionGain p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1

theorem relative_dimension_gain_inf_le_add (h1 : PointMorphisms) (x x' x'' : LatticeExpression (Constraint ι V)) :
    relativeDimensionGain p dep N y x (x' ⊓ x'') ≤ relativeDimensionGain p dep N y x x' + relativeDimensionGain p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1

theorem expression_submodule_t_le_of_mod_eq (h1f : TranslatedWeightCongruenceMonotonicity) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l ≡ y w l [ZMOD (p : ℤ) ^ dep l]) :
    expressionSubmodule p dep N y (.atom (.t v T θ)) ≤ expressionSubmodule p dep N y (.atom (.t w T' θ)) := by
  show (translatedWeightAbove dep _ (integerWittPoint p _ (y v)) (indicatorWeight2 T) (θ * N)).comap (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype ≤
    (translatedWeightAbove dep _ (integerWittPoint p _ (y w)) (indicatorWeight2 T') (θ * N)).comap (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype
  exact Submodule.comap_mono (h1f p dep (y v) (y w) T T' (θ * N) hc hT)

theorem expression_submodule_join_le_of_mem2 {x₀ b : LatticeExpression (Constraint ι V)} {l : List (LatticeExpression (Constraint ι V))} (hb : b ∈ l) :
    expressionSubmodule p dep N y (LatticeExpression.joinExpressions x₀ l) ≤ expressionSubmodule p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change expressionSubmodule p dep N y a ⊓ expressionSubmodule p dep N y (LatticeExpression.joinExpressions x₀ t) ≤ expressionSubmodule p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

theorem weighted_rule_gain_le_sum_mul_add_inv {r : Rule2 ι V} {o : V} {dp : V → ι → ℝ} {R D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * relativeDimensionGain p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (relativeDimensionGain p dep N y r.S f.P + relativeDimensionGain p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / R)
    (hP : ∀ f ∈ r.pl, relativeDimensionGain p dep N y r.S f.P = D)
    (hz : ∀ f ∈ r.pl, relativeDimensionGain p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * relativeDimensionGain p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + 1 / R := by
  have e : (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (relativeDimensionGain p dep N y r.S f.P + relativeDimensionGain p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    sum_map_mul_eq_sum_mul_of_const r.pl (fun f => dp r.z f.ϖ * f.g)
      (fun f => relativeDimensionGain p dep N y r.S f.P + relativeDimensionGain p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [e] at hR
  exact hR

end generic2

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem coordinate_depth_le_n2 (hn : 0 < n) (l : AuxiliaryBounds ι κ φ s) : coordinateDepth ι κ φ n s l ≤ n := by
  rcases l with m | c | idx5 | chart3 | u <;> simp [coordinateDepth] <;> omega

theorem rule_piece_slot_mem_stage_slots (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : AuxiliaryBounds ι κ φ s) ∈ (stageSlots2 κ i : Finset (AuxiliaryBounds ι κ φ s)) := by
  simp [stageSlots2]

theorem stage_slots_subset_of_le {i j : Fin s} (h : j ≤ i) : (stageSlots2 κ j : Finset (AuxiliaryBounds ι κ φ s)) ⊆ stageSlots2 κ i := by
  intro l hl
  rcases l with m | c | idx5 | ⟨j', m⟩ | u <;> simp [stageSlots2] at hl ⊢
  exact hl.trans h

theorem base_constraint_slots_subset_stage_slots3 (i : Fin s) : (baseConstraintSlots κ : Finset (AuxiliaryBounds ι κ φ s)) ⊆ stageSlots2 κ i := by
  intro l hl
  rcases l with m | c | idx5 | ⟨j', m⟩ | u <;> simp [stageSlots2, baseConstraintSlots] at hl ⊢

def stageCoordinatePolynomial2 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) :
    AuxiliaryBounds ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

def family_residue_sum_mem (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    AuxiliaryBounds ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0

theorem eval_stage_coordinate_polynomial {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : AuxiliaryBounds ι κ φ s) :
    eval (fun a => w (e.symm a)) (stageCoordinatePolynomial2 e ρ u i l) = family_residue_sum_mem ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [stageCoordinatePolynomial2, family_residue_sum_mem] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

theorem conic_param_grid_vertex (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (vertexInputBound ι n s k + 1)) (l : AuxiliaryBounds ι κ φ s) :
    vertexInput (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = family_residue_sum_mem ρ u i (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [vertexInput, family_residue_sum_mem]; split_ifs <;> rfl)

theorem stage_evaluation_mod_eq_conic_param (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : AuxiliaryBounds ι κ φ s) :
    family_residue_sum_mem ρ u i z l ≡ vertexInput (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^ n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [family_residue_sum_mem, vertexInput]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _

theorem conic_param_eq_on_earlier_stage (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : AuxiliaryBounds ι κ φ s) (hl : l ∈ (stageSlots2 κ j : Finset (AuxiliaryBounds ι κ φ s))) :
    vertexInput (s := s) (k := k) n z ρ u (.inr (.inl j)) l = vertexInput (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [stageSlots2] at hl; simp [vertexInput, hl, hl.trans h])

theorem conic_param_eq_on_base_slots (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : AuxiliaryBounds ι κ φ s) (hl : l ∈ (baseConstraintSlots κ : Finset (AuxiliaryBounds ι κ φ s))) :
    vertexInput (s := s) (k := k) n z ρ u (.inl ()) l = vertexInput (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [baseConstraintSlots] at hl <;> rfl

theorem near_integer_conic_param_congr (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ} (hy : IsNearInteger p n y' (vertexInput (s := s) (k := k) n z ρ u))
    {v w : VertexInputIndex ι s (vertexInputBound ι n s k)} {l : AuxiliaryBounds ι κ φ s}
    (h : vertexInput (s := s) (k := k) n z ρ u v l = vertexInput (s := s) (k := k) n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ coordinateDepth ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (coordinate_depth_le_n2 hn l))

end spec

section main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem stage_submodule_le_of_near_integer2 (h1f : TranslatedWeightCongruenceMonotonicity) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ}
    (hy : IsNearInteger p n y' (vertexInput (s := s) (k := k) n z ρ u)) (i : Fin s) :
    expressionSubmodule p (coordinateDepth ι κ φ n s) N y' (baseConstraint (ι := ι) (φ := φ) (s := s) (k := k) κ n) ≤
      expressionSubmodule p (coordinateDepth ι κ φ n s) N y' (stageConstraint (ι := ι) (φ := φ) (k := k) κ n i) :=
  expression_submodule_t_le_of_mod_eq h1f (base_constraint_slots_subset_stage_slots3 i) (fun l hl => near_integer_conic_param_congr hn hy (conic_param_eq_on_base_slots z ρ u i l hl))

theorem base_submodule_le_of_near_integer (h1f : TranslatedWeightCongruenceMonotonicity) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ}
    (hy : IsNearInteger p n y' (vertexInput (s := s) (k := k) n z ρ u)) {i j : Fin s} (h : j ≤ i) :
    expressionSubmodule p (coordinateDepth ι κ φ n s) N y' (stageConstraint (ι := ι) (φ := φ) (k := k) κ n j) ≤
      expressionSubmodule p (coordinateDepth ι κ φ n s) N y' (stageConstraint (ι := ι) (φ := φ) (k := k) κ n i) :=
  expression_submodule_t_le_of_mod_eq h1f (stage_slots_subset_of_le h) (fun l hl => near_integer_conic_param_congr hn hy (conic_param_eq_on_earlier_stage z ρ u h l hl))

theorem stage_gain_bound_of_near_integer (h1f : TranslatedWeightCongruenceMonotonicity) (h2 : hTwoLeC) (hL : ScaleBounds3 ι κ φ n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) (hp : Size2.sz k < p) {N : ℝ} (hN : (Size2.sz k : ℝ) ≤ N)
    {y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ} (hy : IsNearInteger p n y' (vertexInput (s := s) (k := k) n z ρ u))
    (i : Fin s) :
    expressionSubmodule p (coordinateDepth ι κ φ n s) N y' (stageGridConstraintJoin (ι := ι) (φ := φ) (k := k) κ n i) ≤
      expressionSubmodule p (coordinateDepth ι κ φ n s) N y' (stageConstraint (ι := ι) (φ := φ) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < Size2.sz k := by exact_mod_cast (show 0 < Size2.sz k by have := Size2.hundred_le_lam k; omega)
  have hNPos : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have hSizeBoundLtP : Size2.exists_bounded_coeffs_det_ne_zero (Fintype.card ι) n (depthScaleCeiling k s) < p := lt_trans hL.exists_bounded_coeffs_det_ne_zero hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((depthScaleCeiling k s : ℕ) : ℝ) * (errorThreshold2 k s * N) := by
    have h0 : (k : ℝ) / errorThreshold2 k s ≤ depthScaleCeiling k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  have hTotalDegLe : ∀ l, (stageCoordinatePolynomial2 (Fintype.equivFin ι) ρ u i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
    · simp only [stageCoordinatePolynomial2, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · exact (totalDegree_rename_le _ _).trans (hu j j.2 f)
    · simp only [stageCoordinatePolynomial2]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [stageCoordinatePolynomial2]
  intro q hq
  change (q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) ∈ translatedWeightAbove (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p)
    (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (y' (.inr (.inl i)))) (indicatorWeight2 (stageSlots2 κ i)) (errorThreshold2 k s * N)
  have hQ : (q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) ∈ weightAtMost p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) 1 N :=
    mem_weightAtMost_iff.2 fun a ha => (mem_weight_lt_iff.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤ Size2.exists_bounded_coeffs_det_ne_zero (Fintype.card ι) n (depthScaleCeiling k s)) →
      (q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) ∈ translatedWeightAbove (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p)
        (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) fun l => eval ω (stageCoordinatePolynomial2 (Fintype.equivFin ι) ρ u i l)) (indicatorWeight2 (stageSlots2 κ i))
        (errorThreshold2 k s * N + errorThreshold2 k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (amplifiedGridBound ι n s k + 1) := fun m =>
      ⟨(ω (Fintype.equivFin ι m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (vertexInputBound ι n s k + 1) := extendGridIndex2 g₀
    have hg : ∀ m, (g m : ℤ) = ω (Fintype.equivFin ι m) := fun m => Int.toNat_of_nonneg (hω _).1
    have hOmegaEq : ω = fun a => (g ((Fintype.equivFin ι).symm a) : ℤ) := by
      funext a
      rw [hg, Equiv.apply_symm_apply]
    have hEvalEq : ∀ l, eval ω (stageCoordinatePolynomial2 (Fintype.equivFin ι) ρ u i l) =
        vertexInput (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l := by
      intro l
      rw [conic_param_grid_vertex, hOmegaEq]
      exact eval_stage_coordinate_polynomial (Fintype.equivFin ι) ρ u i (fun m => (g m : ℤ)) l
    unfold stageGridConstraintJoin at hq
    have hmem := expression_submodule_join_le_of_mem2 (p := p) (dep := coordinateDepth ι κ φ n s) (N := N) (y := y')
      (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) ∈ translatedWeightAbove (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p)
      (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (y' (.inr (.inr (i, g))))) (indicatorWeight2 (stageSlots2 κ i)) (2 * errorThreshold2 k s * N) at hmem
    have h3 := h1f p (coordinateDepth ι κ φ n s) (y' (.inr (.inr (i, g))))
      (fun l => eval ω (stageCoordinatePolynomial2 (Fintype.equivFin ι) ρ u i l)) (stageSlots2 κ i) (stageSlots2 κ i) (2 * errorThreshold2 k s * N)
      (fun l _ => by
        show y' (.inr (.inr (i, g))) l ≡ eval ω (stageCoordinatePolynomial2 (Fintype.equivFin ι) ρ u i l) [ZMOD (p : ℤ) ^ coordinateDepth ι κ φ n s l]
        rw [hEvalEq]
        exact (hy _ l).of_dvd (pow_dvd_pow _ (coordinate_depth_le_n2 hn l))) subset_rfl hmem
    rwa [show 2 * errorThreshold2 k s * N = errorThreshold2 k s * N + errorThreshold2 k s * N by ring] at h3
  have key := h2 (Fintype.card ι) n (depthScaleCeiling k s) p hSizeBoundLtP (PrimeCoordinates.PrimeFieldClosure p) (AuxiliaryBounds ι κ φ s) (coordinateDepth ι κ φ n s)
    (stageCoordinatePolynomial2 (Fintype.equivFin ι) ρ u i) k (stageSlots2 κ i) N (errorThreshold2 k s * N) (errorThreshold2 k s * N) q (coordinate_depth_le_n2 hn) hTotalDegLe
    (mul_pos hθ hNPos) hM hQ hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine h1f p (coordinateDepth ι κ φ n s) (fun l => eval (fun a => z ((Fintype.equivFin ι).symm a))
    (stageCoordinatePolynomial2 (Fintype.equivFin ι) ρ u i l)) (y' (.inr (.inl i))) (stageSlots2 κ i) (stageSlots2 κ i) (errorThreshold2 k s * N)
    (fun l _ => ?_) subset_rfl key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (stageCoordinatePolynomial2 (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ coordinateDepth ι κ φ n s l]
  rw [eval_stage_coordinate_polynomial]
  exact ((stage_evaluation_mod_eq_conic_param (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd
    (pow_dvd_pow _ (coordinate_depth_le_n2 hn l))

end main

section size_and_grid_log_bounds

def stageGrowthCoefficient (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * hEvalAux7 k)
def initialGrowthFactor (k s : ℕ) : ℝ := 1 / ((Size2.sz k : ℝ) * (growthScale k s 1 * hEvalAux7 k))

private theorem inverse_twelve_square_pos6 {k : ℕ} (hk : 1 ≤ k) : 0 < hEvalAux7 k := by
  have hkReal : (0 : ℝ) < k := by exact_mod_cast hk
  unfold hEvalAux7
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hkReal 2))

theorem inverse_twelve_square_div_sq_le_one4 {k : ℕ} (hk : 1 ≤ k) : hEvalAux7 k / (k : ℝ) ^ 2 ≤ 1 := by
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkOne
  rw [div_le_one (by linarith)]
  unfold hEvalAux7
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

private theorem auxiliary_offset_pos_of_ne_zero {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < growthScale k s j := by
  have hkReal : (0 : ℝ) < k := by exact_mod_cast hk
  unfold growthScale
  rw [if_neg hj]
  apply mul_pos
  · unfold quadraticFactor
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) hkReal))
  · exact pow_pos (div_pos (inverse_twelve_square_pos6 hk) (pow_pos hkReal 2)) _

theorem auxiliary_offset_one_le2 {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : growthScale k s 1 ≤ growthScale k s j := by
  have hkReal : (0 : ℝ) < k := by exact_mod_cast hk
  unfold growthScale
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold quadraticFactor; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (inverse_twelve_square_pos6 hk).le (sq_nonneg _)) (inverse_twelve_square_div_sq_le_one4 hk) (by omega)

end size_and_grid_log_bounds

theorem stage_relative_dimension_gain_bound2 : StageRelativeDimensionGainBound := by
  intro h1 h1f h2 ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL z ρ u x p _ N y' dp dq hρ hu hp hN hNCubeLe hy hDeg
    hGap2 hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := inverse_twelve_square_pos6 hk
  have hc1 : 0 < growthScale k s 1 := auxiliary_offset_pos_of_ne_zero hk one_ne_zero
  have hSzPos : (0 : ℝ) < Size2.sz k := by exact_mod_cast (show 0 < Size2.sz k by have := Size2.hundred_le_lam k; omega)
  have hA : 0 ≤ stageGrowthCoefficient k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ initialGrowthFactor k s := (one_div_pos.2 (mul_pos hSzPos (mul_pos hc1 he))).le
  let r : ℕ → ℝ := fun j =>
    if h : j < s then relativeDimensionGain p (coordinateDepth ι κ φ n s) N y' (stageConstraint κ n ⟨j, h⟩) (leftConstraintExpr κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = relativeDimensionGain p (coordinateDepth ι κ φ n s) N y' (stageConstraint κ n i) (leftConstraintExpr κ n x i) :=
    fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact relative_dimension_gain_nonneg2 h1 _ _
    · exact le_rfl
  have hStageBaseGainZero : ∀ i : Fin s, relativeDimensionGain p (coordinateDepth ι κ φ n s) N y' (stageConstraint κ n i) (baseConstraint κ n) = 0 :=
    fun i => relative_dimension_gain_eq_zero_of_le2 h1 (stage_submodule_le_of_near_integer2 h1f hn hy i)
  have hStageGainZeroOfLe : ∀ i j : Fin s, j ≤ i → relativeDimensionGain p (coordinateDepth ι κ φ n s) N y' (stageConstraint κ n i) (stageConstraint κ n j) = 0 :=
    fun i j h => relative_dimension_gain_eq_zero_of_le2 h1 (base_submodule_le_of_near_integer h1f hn hy h)
  have hStagePairGainZero : ∀ i : Fin s, relativeDimensionGain p (coordinateDepth ι κ φ n s) N y' (stageConstraint κ n i) (stageGridConstraintJoin κ n i) = 0 :=
    fun i => relative_dimension_gain_eq_zero_of_le2 h1 (stage_gain_bound_of_near_integer h1f h2 hL hk hn hρ hu hp hN hy i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      relativeDimensionGain p (coordinateDepth ι κ φ n s) N y' (stageConstraint κ n i) (stageExpression2 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      exact (hStageBaseGainZero i).le
    | succ j ih =>
      intro hj
      have hi := i.2
      have hjs : j < s := by omega
      have hji : (⟨j, hjs⟩ : Fin s) ≤ i := show j ≤ (i : ℕ) by omega
      rw [stageExpression2, dif_pos hjs, Finset.sum_range_succ]
      refine (relative_dimension_gain_inf_le_add h1 _ _ _).trans ?_
      have h2' := relative_dimension_gain_triangle2 (p := p) (dep := coordinateDepth ι κ φ n s) (N := N) (y := y') h1 (stageConstraint κ n i)
        (stageConstraint κ n ⟨j, hjs⟩) (leftConstraintExpr κ n x ⟨j, hjs⟩)
      rw [hStageGainZeroOfLe i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have hrRecurrence : ∀ i : Fin s, r i ≤ stageGrowthCoefficient k * ∑ j ∈ Finset.range i, r j + initialGrowthFactor k s := by
    intro i
    rw [hrj i]
    have hSumNonneg : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : relativeDimensionGain p (coordinateDepth ι κ φ n s) N y' (stageConstraint κ n i) (stageExpression2 κ n x i ⊓ stageGridConstraintJoin κ n i ⊓ baseConstraint κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (relative_dimension_gain_inf_le_add h1 _ _ _).trans ?_
      rw [hStageBaseGainZero i, add_zero]
      refine (relative_dimension_gain_inf_le_add h1 _ _ _).trans ?_
      rw [hStagePairGainZero i, add_zero]
      exact hpre i i le_rfl
    have hD0 := relative_dimension_gain_nonneg2 (p := p) (dep := coordinateDepth ι κ φ n s) (N := N) (y := y') h1 (stageConstraint κ n i)
      (stageExpression2 κ n x i ⊓ stageGridConstraintJoin κ n i ⊓ baseConstraint κ n)
    have hAtI := relative_dimension_gain_nonneg2 (p := p) (dep := coordinateDepth ι κ φ n s) (N := N) (y := y') h1 (stageConstraint κ n i) (leftConstraintExpr κ n x i)
    have hmem : stageRule2 κ n x i (stageExpression2 κ n x i) ∈ (ruleSystem ι κ φ n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((stageRule2 κ n x i (stageExpression2 κ n x i)).pl.map fun f =>
        dp (stageRule2 κ n x i (stageExpression2 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f) := by
      simp only [stageRule2, List.map_map, Function.comp_def, hDeg]
      exact sum_univ_to_list_filter_eq_sum_filter _ _
    have hFilteredSum : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f)) - adjustedWeightThreshold k s (i + 1) (roundedThreshold x i)) *
          relativeDimensionGain p (coordinateDepth ι κ φ n s) N y' (stageConstraint κ n i) (leftConstraintExpr κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f)) *
          relativeDimensionGain p (coordinateDepth ι κ φ n s) N y' (stageConstraint κ n i) (stageExpression2 κ n x i ⊓ stageGridConstraintJoin κ n i ⊓ baseConstraint κ n) + 1 / (Size2.sz k : ℝ) := by
      have h := weighted_rule_gain_le_sum_mul_add_inv (dep := coordinateDepth ι κ φ n s) (N := N) (y := y') (o := (.inl () : VertexInputIndex ι s (vertexInputBound ι n s k)))
        (dp := dp) (R := (Size2.sz k : ℝ))
        (D := relativeDimensionGain p (coordinateDepth ι κ φ n s) N y' (stageConstraint κ n i) (stageExpression2 κ n x i ⊓ stageGridConstraintJoin κ n i ⊓ baseConstraint κ n)) (hR _ hmem)
        (fun f hf => by obtain ⟨hAtZero3, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨hAtZero3, -, rfl⟩ := List.mem_map.1 hf
          exact relative_dimension_gain_eq_zero_of_le2 h1 (expression_submodule_t_le_of_mod_eq h1f (Finset.singleton_subset_iff.2 (rule_piece_slot_mem_stage_slots i i hAtZero3))
            (fun l _ => Int.ModEq.refl _)))
      rw [hsum] at h
      exact h
    have hGapFirst := hGap2.2.1 i
    have hStageI := hGap2.2.2 i
    have hS0 : 0 ≤ ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f) :=
      Finset.sum_nonneg fun f hf => mul_nonneg (hGap2.1 i f (Finset.mem_filter.1 hf).2) (le_max_left _ _)
    have hc : growthScale k s 1 ≤ growthScale k s (i + 1) := auxiliary_offset_one_le2 hk (by omega)
    have hcpos : 0 < growthScale k s (i + 1) := auxiliary_offset_pos_of_ne_zero hk (by omega)
    have heNeZero : hEvalAux7 k ≠ 0 := he.ne'
    have hOffsetOneNeZero : growthScale k s 1 ≠ 0 := hc1.ne'
    have hR' : (Size2.sz k : ℝ) ≠ 0 := hSzPos.ne'
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f)
    set X := relativeDimensionGain p (coordinateDepth ι κ φ n s) N y' (stageConstraint κ n i) (leftConstraintExpr κ n x i)
    set D := relativeDimensionGain p (coordinateDepth ι κ φ n s) N y' (stageConstraint κ n i) (stageExpression2 κ n x i ⊓ stageGridConstraintJoin κ n i ⊓ baseConstraint κ n)
    set prefixSum := ∑ j ∈ Finset.range i, r j
    set c := growthScale k s (i + 1)
    have h3 : c * hEvalAux7 k * X ≤ c * (k : ℝ) ^ 2 / 3 * prefixSum + 1 / (Size2.sz k : ℝ) := by
      have h4 : c * hEvalAux7 k * X ≤ (S0 - adjustedWeightThreshold k s (i + 1) (roundedThreshold x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith) hAtI
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * prefixSum := mul_le_mul hStageI hD hD0 (by linarith)
      linarith
    have hce : 0 < c * hEvalAux7 k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * hEvalAux7 k * (stageGrowthCoefficient k * prefixSum + initialGrowthFactor k s) = c * (k : ℝ) ^ 2 / 3 * prefixSum + c / ((Size2.sz k : ℝ) * growthScale k s 1) := by
      unfold stageGrowthCoefficient initialGrowthFactor
      field_simp
    have e2 : 1 / (Size2.sz k : ℝ) ≤ c / ((Size2.sz k : ℝ) * growthScale k s 1) := by
      rw [div_le_div_iff₀ hSzPos (mul_pos hSzPos hc1)]
      nlinarith
    rw [e1]
    linarith
  have hPrefixSumLe : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + initialGrowthFactor k s ≤ (stageGrowthCoefficient k + 2) ^ j * initialGrowthFactor k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ stageGrowthCoefficient k * ∑ j' ∈ Finset.range j, r j' + initialGrowthFactor k s := hrRecurrence ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ stageGrowthCoefficient k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := hrRecurrence i
  have hPrefixSumAtI := hPrefixSumLe i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left hPrefixSumAtI (by linarith : (0 : ℝ) ≤ stageGrowthCoefficient k + 2)
  have hFactorEq : baseSet2 k s i / (Size2.sz k : ℝ) = (stageGrowthCoefficient k + 2) ^ ((i : ℕ) + 1) * initialGrowthFactor k s := by
    unfold baseSet2 stageGrowthCoefficient initialGrowthFactor
    rw [mul_one_div, div_div]
    ring
  rw [hFactorEq, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]

end ArithmeticCore.ConstantTuple2.CoordinateVanishing
