/- Reading edition
Builds explicit parameter packages from integers and a scale t, then proves arithmetic
parameter inequalities, a unit-divisibility fact, vanishing of normalized dimension under
evaluation comparison, and a lower bound for homogeneous constraints.
-/

module
public import P.CoordinateModels.C.ConstraintCoannihilatorMembership
public import P.CoordinateModels.H.HomogeneousFrobeniusLiftMembership
public import P.CoordinateModels.G.GaloisImageLiftInput

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MvPolynomial WittPolynomials
open scoped NNReal

def constantLift (m r₀ B l s κ : ℕ) (alpha exponent9 : ℝ≥0) (t : ℝ) : EstimateParameters where
  n := m + 1
  r₀ := r₀
  B := B
  θ := t / (20 * (m + 1))
  g e := t * ((e - 1) * l - (s + 2) * e)
  alpha := alpha
  exponent9 := exponent9
  γ₁ := t * ((alpha + exponent9) * (l + s) + 1)
  g₂ := t * (2 * κ + 4 - 1 / 2)
  γ₂ := t * (3 / 5 * (3 * κ + 5))
  twistedBlock := (t / (20 * (m + 1)) / 2) ^ Fintype.card (WittPolynomials.CoordIndex (sevenSlotDepth (m + 1)))

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {N : ℝ}

theorem normalized_dim_eq_zero_of_eval_le {x y : LatticeExpression (Constraint (CoordinateFamily (ZMod (p ^ (m + 1)))))}
    (h : x.eval (constraintSpace p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) N) ≤ y.eval (constraintSpace p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) N)) : normalizedConstraintDimension p (m + 1) N x y = 0 := by
  rw [normalizedConstraintDimension, relative_dimension_eq_zero_of_le h, zero_div]

theorem le_of_component_bounds {K : Type} [Field K] [CharP K p] {d B : ℕ} {Ξ : (Fin d → ℤ) → CoordinateFamily ℤ} {T : Finset (Fin 7)} {θ θ' : ℝ}
    {y : CoordinateFamily (ZMod (p ^ (m + 1)))} {z : Fin d → ℤ} (hy : ∀ l, y l = (Ξ z l : ZMod (p ^ (m + 1))))
    (h : ∀ Q ∈ weightAtMost p (sevenSlotDepth (m + 1)) K 1 N, (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
      Q ∈ translatedWeightAbove _ K (integerWittPoint p K (Ξ ω)) (indicatorWeight2 T) (θ * N)) → Q ∈ translatedWeightAbove _ K (integerWittPoint p K (Ξ z)) (indicatorWeight2 T) (θ' * N)) :
    (LatticeExpression.atom (Constraint.t y T θ')).eval (constraintSpace p K (m + 1) N) ≤
      (up _ (LatticeExpression.joinExpressions (.atom (.t (Ξ 0) T θ)) ((boundedNonnegIntVectors d B).map fun ω => .atom (.t (Ξ ω) T θ)))).eval
        (constraintSpace p K (m + 1) N) := by
  rw [eval_up_constraint_space, le_iff_bounded_coannihilator_le]
  intro Q hQ
  have hω : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ translatedWeightAbove _ K (integerWittPoint p K (Ξ ω)) (indicatorWeight2 T) (θ * N) ⊓ truncatedSpace p _ K N := by
    intro ω hb
    have := (mem_coannihilator_join_iff.1 hQ).2 _ (List.mem_map.2 ⟨ω, mem_boundedVectors_of_bounds hb, rfl⟩)
    rwa [LatticeExpression.eval_atom, intConstraintSpace, bounded_coannihilator_annihilator] at this
  have hO := (hω 0 fun _ => ⟨le_rfl, Int.natCast_nonneg B⟩).2
  rw [LatticeExpression.eval_atom, constraintSpace, bounded_coannihilator_annihilator, translatedWeightAbove_reduction_eq fun l _ => hy l]
  exact ⟨h Q (truncatedSpace_le_weightAtMost hO) fun ω hb => (hω ω hb).1, hO⟩

theorem not_dvd_of_isUnit_cast {z : ℤ} (h : IsUnit (z : ZMod (p ^ (m + 1)))) : ¬ (p : ℤ) ∣ z := by
  intro hz
  have h1 := h.map (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p))
  rw [map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd z p).2 hz] at h1
  exact not_isUnit_zero h1

theorem exists_block_parameters {l κ δ T₁ : ℕ} {T : ℝ} (hOneLeT20 : 1 ≤ T₁) (hδ : δ ≤ κ) (hT : T₁ * (l + 1) + 20 ≤ T) :
    20 ≤ T ∧ ∃ k G G' : ℕ, (k : ℝ) * T₁ ≤ T ∧ (T - k * T₁) * l ≤ T ∧ δ * k ≤ G' ∧ δ * k + G ≤ 2 * G' ∧
      (2 * κ + 4) * T ≤ G ∧ 2 * (G' : ℝ) ≤ (3 * κ + 4) * T + 3 := by
  have h1 : (1 : ℝ) ≤ T₁ := by exact_mod_cast hOneLeT20
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hDeltaLeKappa : (δ : ℝ) ≤ κ := by exact_mod_cast hδ
  have hTwentyLeT : 20 ≤ T := by nlinarith
  have hq : 0 ≤ T / T₁ := div_nonneg (by linarith) (by linarith)
  set k := ⌊T / T₁⌋₊
  set G := ⌈(2 * κ + 4) * T⌉₊
  have hKLe19 : (k : ℝ) * T₁ ≤ T := (le_div_iff₀ (by linarith)).1 (Nat.floor_le hq)
  have hTLt2 : T < (k + 1) * T₁ := (div_lt_iff₀ (by linarith)).1 (Nat.lt_floor_add_one _)
  have hkNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkLeT : (k : ℝ) ≤ T := by nlinarith
  have hGLower : (2 * κ + 4) * T ≤ G := Nat.le_ceil _
  have hGUpper : (G : ℝ) < (2 * κ + 4) * T + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdk : (δ : ℝ) * k ≤ κ * T := mul_le_mul hDeltaLeKappa hkLeT hkNonneg (Nat.cast_nonneg κ)
  have hDeltaMulLe3 : δ * k ≤ G := by
    have : ((δ * k : ℕ) : ℝ) ≤ G := by push_cast; nlinarith
    exact_mod_cast this
  refine ⟨hTwentyLeT, k, G, (δ * k + G + 1) / 2, hKLe19, ?_, by omega, by omega, hGLower, ?_⟩
  · have : (T - k * T₁) * l ≤ T₁ * l := mul_le_mul_of_nonneg_right (by linarith) hl
    nlinarith
  · have h2 : 2 * ((δ * k + G + 1) / 2) ≤ δ * k + G + 1 := Nat.mul_div_le _ _
    have h3 : ((2 * ((δ * k + G + 1) / 2) : ℕ) : ℝ) ≤ ((δ * k + G + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    nlinarith

theorem homogeneous_constraint_dim_lower_bound {r₀ B₀ l s κ : ℕ} {alpha exponent9 : ℝ≥0} {t : ℝ} (ha : alpha ≤ 3 / 5) (hb : exponent9 ≤ 3 / 5) (ht : 0 < t)
    (hK : t * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s + 1 : ℕ)) + 3 * κ + 6) = 1)
    (hN : (8 * (m + 1) ^ 2 : ℕ) * (l + 1) + 20 ≤ t * N) (hN' : (Fintype.card (WittPolynomials.CoordIndex (sevenSlotDepth (m + 1))) : ℝ) ≤ N)
    {h : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)} {δ : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) (hδ : δ ≤ κ)
    (hc : wittFrobeniusSubstitution p _ _ h ∈ auxiliaryProductSpace p (PrimeCoordinates.PrimeFieldClosure p) m (r₀ ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ)
    (x y : ZMod (p ^ (m + 1))) (hy : IsUnit y) (hxy : IsUnit (x + y)) :
    (constantLift m r₀ B₀ l (s + 1) κ alpha exponent9 t).twistedBlock ≤ normalizedConstraintDimension p (m + 1) N
      (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ (constantLift m r₀ B₀ l (s + 1) κ alpha exponent9 t).θ))
      (up _ (constantLift m r₀ B₀ l (s + 1) κ alpha exponent9 t).k₂) := by
  set c := constantLift m r₀ B₀ l (s + 1) κ alpha exponent9 t
  obtain ⟨hu, k, G, G', hKLe19, hTLt2, hFirstBound, hSecondBound, hG, hG'⟩ :=
    exists_block_parameters (T₁ := 8 * (m + 1) ^ 2) (Nat.one_le_iff_ne_zero.2 (by positivity)) hδ hN
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hNPos7 : 0 < N := by nlinarith
  have hθ : 0 < c.θ := by show 0 < t / (20 * (m + 1)); positivity
  have hw : 0 < c.θ * N := mul_pos hθ hNPos7
  have hScaleEq25 : 20 * ((m + 1) * (c.θ * N)) = t * N := by
    show 20 * ((m + 1) * (t / (20 * (m + 1)) * N)) = t * N
    field_simp
  have hw1 : c.θ * N ≤ (m + 1) * (c.θ * N) := by nlinarith
  have hKN : t * N * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s + 1 : ℕ)) + 3 * κ + 6) = N := by
    rw [mul_comm t N, mul_assoc, hK, mul_one]
  have hPowMem : wittFrobeniusSubstitution p _ _ (h ^ k) ∈ auxiliaryProductSpace p (PrimeCoordinates.PrimeFieldClosure p) m (r₀ ^ 2) l (t * N) (s + 1) (δ * k : ℕ) := by
    have := pow_mem_auxiliary_product_space hc k
    rw [← map_pow] at this
    refine auxiliary_product_space_mono (auxiliary_space_le_of_scale_gap hl (Nat.cast_nonneg s) (by positivity) hKLe19 hTLt2) (le_of_eq (by push_cast; ring)) this
  have key : ∀ Q ∈ weightBelow p (sevenSlotDepth (m + 1)) (PrimeCoordinates.PrimeFieldClosure p) 1 (c.θ * N),
      liftedProductPower p _ m G' * Q ∈ boundedCoannihilator p _ _ N (c.k₂.eval (intConstraintSpace p (PrimeCoordinates.PrimeFieldClosure p) m N)) := fun Q hQ =>
    secondStage_mul_mem_coannihilator c (pow_ne_zero k h0) (hh.pow k) hFirstBound hSecondBound hPowMem hw.le ha hb (by positivity)
      (fun e he _ => by
        have hOneLeE4 : (1 : ℝ) ≤ e := by exact_mod_cast he
        have h2 : (m + 1) * (c.θ * N) ≤ e * ((m + 1) * (c.θ * N)) := le_mul_of_one_le_left (by positivity) hOneLeE4
        have h3 : e * (c.θ * N) ≤ e * ((m + 1) * (c.θ * N)) := mul_le_mul_of_nonneg_left hw1 (by positivity)
        show (t * ((e - 1) * l - ((s + 1 : ℕ) + 2) * e) + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤ _
        push_cast
        nlinarith)
      (by
        show (alpha + exponent9 : ℝ) * (t * N * (l + (s + 1))) + 4 * (c.θ * N) < t * ((alpha + exponent9) * (l + (s + 1 : ℕ)) + 1) * N
        push_cast
        nlinarith)
      (by
        simp only [show c.r₀ = r₀ from rfl]
        push_cast at hKN ⊢
        nlinarith)
      (by
        show (t * (2 * κ + 4 - 1 / 2) + 2 * c.θ) * N + 3 * (c.θ * N) < G
        nlinarith)
      (by
        show 3 / 5 * (2 * (G' : ℝ)) + c.θ * N ≤ t * (3 / 5 * (3 * κ + 5)) * N
        nlinarith) hQ
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hF : ev _ _ (liftWittFamily p (PrimeCoordinates.PrimeFieldClosure p) ![x, y, x, y, 0, 0, 0]) (liftedProductPower p _ m G') ≠ 0 :=
    ev_first_stage_value_ne_zero G' (not_dvd_of_isUnit_cast (m := m) (by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_zero] using hy)) (not_dvd_of_isUnit_cast (m := m) (by simpa only [Int.cast_add, Int.cast_natCast,
      ZMod.natCast_zmod_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hxy))
  have hpos : (0 : ℝ) < Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (TruncatedDual p (sevenSlotDepth (m + 1)) (PrimeCoordinates.PrimeFieldClosure p) N) := by
    have hfin : {a : WittMultiIndex (sevenSlotDepth (m + 1)) | indexWeight p 1 a < N}.Finite :=
      (finite_index_weight_le (p := p) (dep := sevenSlotDepth (m + 1)) N).subset fun a (h : indexWeight p 1 a < N) => le_of_lt h
    have h0 : (0 : WittMultiIndex (sevenSlotDepth (m + 1))) ∈ {a : WittMultiIndex (sevenSlotDepth (m + 1)) | indexWeight p 1 a < N} := by
      show Finsupp.weight _ 0 < N
      rw [map_zero]
      exact hNPos7
    rw [Subspace.dual_finrank_eq, finrank_weight_lt]
    exact Nat.cast_pos.2 ((Set.ncard_pos hfin).2 ⟨0, h0⟩)
  have hr := finrank_weightBelow_le_dimensionGain2 hF key
  rw [normalizedConstraintDimension, eval_up_constraint_space, LatticeExpression.eval_atom, le_div_iff₀ hpos]
  exact (scaled_dual_finrank_le_weight_lt hθ hNPos7 hN').trans hr

theorem exists_uniform_scale_bound : HasUniformConstants normalizedConstraintDimension := by
  obtain ⟨s₀, hs₀⟩ := exists_homogeneous_frobenius_lift_mem
  refine ⟨2 * s₀ + 3, fun r₀ L alpha exponent9 _ ha _ hb => ?_⟩
  have ha' : (alpha : ℝ) ≤ 3 / 5 := by exact_mod_cast ha
  have hb' : (exponent9 : ℝ) ≤ 3 / 5 := by exact_mod_cast hb
  have hs : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg s₀
  obtain ⟨m, κ, hsSpec⟩ := hs₀ ⌈L⌉₊
  have hKappaNonneg : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set l := ⌈L⌉₊
  have hden : (0 : ℝ) < 2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6 := by positivity
  set t : ℝ := 1 / (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6)
  have ht : 0 < t := one_div_pos.2 hden
  have hK : t * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6) = 1 := one_div_mul_cancel hden.ne'
  set M := ⌈20 * (m + 1) * ((r₀ ^ 2 : ℕ) + 1) / t⌉₊
  obtain ⟨B₁, hB₁⟩ := exists_combination_of_coefficients 3 (m + 1) M
  obtain ⟨B₂, hB₂⟩ := exists_combination_of_coefficients 2 (m + 1) M
  set c := constantLift m r₀ (max B₁ B₂) l (s₀ + 1) κ alpha exponent9 t
  have hθ : 0 < c.θ := by show 0 < t / (20 * (m + 1)); positivity
  have hThetaBound : ((r₀ ^ 2 + 1 : ℕ) : ℝ) ≤ M * c.θ := by
    push_cast
    have hM : 20 * (m + 1) * ((r₀ ^ 2 : ℕ) + 1) / t ≤ (M : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ ht] at hM
    show _ ≤ (M : ℝ) * (t / (20 * (m + 1)))
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    push_cast at hM
    linarith
  set relationBound : ℝ := (8 * (m + 1) ^ 2 : ℕ) * (l + 1) + 20
  refine ⟨c, t, l, relationBound / t + Fintype.card (WittPolynomials.CoordIndex (sevenSlotDepth (m + 1))), (max B₁ B₂ + r₀ ^ 2 + κ + 1 : ℕ),
    rfl, rfl, rfl, Nat.succ_pos m, ht, Nat.le_ceil L, hθ, by show 0 < (c.θ / 2) ^ _; positivity, fun e he _ => ?_,
    by show 0 ≤ t * _; positivity, ?_, by show 0 ≤ t * _; positivity, ?_, fun p _ N hp hN _ => ?_⟩
  · have hOneLeE4 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    show t * ((e - 1) * l - (2 * s₀ + 3) * e) ≤ t * ((e - 1) * l - ((s₀ + 1 : ℕ) + 2) * e)
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) ht.le
  · show t * ((alpha + exponent9) * (l + (s₀ + 1 : ℕ)) + 1) ≤ t * ((alpha + exponent9) * l + (2 * s₀ + 3))
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) ht.le
  · show t * (3 / 5 * (3 * κ + 5)) < t * (2 * κ + 4 - 1 / 2)
    exact mul_lt_mul_of_pos_left (by linarith) ht
  have hp' : max B₁ B₂ + r₀ ^ 2 + κ + 1 ≤ p := by exact_mod_cast hp
  have hRelPos : 0 < relationBound := by positivity
  have hN' : (Fintype.card (WittPolynomials.CoordIndex (sevenSlotDepth (m + 1))) : ℝ) ≤ N := by
    have := div_pos hRelPos ht
    linarith
  have hNPos7 : 0 < N := by
    have := div_pos hRelPos ht
    have := (Nat.cast_nonneg (Fintype.card (WittPolynomials.CoordIndex (sevenSlotDepth (m + 1)))) : (0 : ℝ) ≤ _)
    linarith
  have hRelLeTN : relationBound ≤ t * N := by
    have : relationBound / t ≤ N := by linarith
    rw [div_le_iff₀ ht] at this
    linarith
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hScaleEq25 : 0 < c.θ * N := mul_pos hθ hNPos7
  have hCastVal : ∀ {d : ℕ} (z : Fin d → ZMod (p ^ (m + 1))), (fun i => (((z i).val : ℤ) : ZMod (p ^ (m + 1)))) = z :=
    fun z => funext fun i => by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨fun z z' T T' θ' hT hz _ => normalized_dim_eq_zero_of_eval_le ?_, fun z z' T T' θ' hT hz _ => normalized_dim_eq_zero_of_eval_le ?_,
    fun q hq z => normalized_dim_eq_zero_of_eval_le ?_, fun v z => normalized_dim_eq_zero_of_eval_le ?_, fun x y hy hxy => ?_⟩
  · exact constraintSpace_le_of_subset hT hz
  · exact constraintSpace_le_sup_tail hT hz
  · have he : q.2 ≤ r₀ ^ 2 := (Finset.mem_Icc.1 (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).2).2
    rw [EstimateParameters.a]
    refine le_of_component_bounds (Ξ := sig q.1 q.2) (z := fun i => ((z i).val : ℤ))
      (fun l => (congrArg (fun w => sig q.1 q.2 w l) (hCastVal z)).symm.trans (sig_intCast _ _ _ l)) fun Q hQ hω => ?_
    have hg : ∀ ω : Fin 3 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B₁) → Q ∈ translatedWeightAbove _ _
        (integerWittPoint p _ fun l => eval ω (sig q.1 q.2 X l)) (indicatorWeight2 one2) (4 * c.θ * N + c.θ * N) := fun ω hb => by
      rw [eval_sig_X, show 4 * c.θ * N + c.θ * N = 5 * c.θ * N by ring]
      exact hω ω fun i => ⟨(hb i).1, (hb i).2.trans (by exact_mod_cast le_max_left B₁ B₂)⟩
    have := hB₁ p (by omega) _ (Fin 7) (sevenSlotDepth (m + 1)) (fun l => sig q.1 q.2 X l) (r₀ ^ 2 + 1) one2 N (c.θ * N)
      (4 * c.θ * N) Q (seven_slot_depth_le m) (fun l => (totalDegree_sig_le _ _ l).trans (by omega)) hScaleEq25
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hThetaBound hNPos7.le) hQ hg (fun i => ((z i).val : ℤ))
    rwa [eval_sig_X] at this
  · rw [EstimateParameters.d]
    refine le_of_component_bounds (Ξ := pairSignature v) (z := fun i => ((z i).val : ℤ))
      (fun l => (congrArg (fun w => pairSignature v w l) (hCastVal z)).symm.trans (pairSignature_intCast _ _ l)) fun Q hQ hω => ?_
    have hg : ∀ ω : Fin 2 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B₂) → Q ∈ translatedWeightAbove _ _
        (integerWittPoint p _ fun l => eval ω (pairSignature v X l)) (indicatorWeight2 Finset.univ) (2 * c.θ * N + c.θ * N) := fun ω hb => by
      rw [eval_pairSignature_X, show 2 * c.θ * N + c.θ * N = 3 * c.θ * N by ring]
      exact hω ω fun i => ⟨(hb i).1, (hb i).2.trans (by exact_mod_cast le_max_right B₁ B₂)⟩
    have := hB₂ p (by omega) _ (Fin 7) (sevenSlotDepth (m + 1)) (fun l => pairSignature v X l) 1 Finset.univ N (c.θ * N)
      (2 * c.θ * N) Q (seven_slot_depth_le m) (totalDegree_pairSignature_le v) hScaleEq25
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((by simp : ((1 : ℕ) : ℝ) ≤ ((r₀ ^ 2 + 1 : ℕ) : ℝ)).trans hThetaBound) hNPos7.le) hQ hg (fun i => ((z i).val : ℤ))
    rwa [eval_pairSignature_X] at this
  · obtain ⟨h, δ, h0, hh, hδ, hc⟩ := hsSpec p (PrimeCoordinates.PrimeFieldClosure p) (r₀ ^ 2) (by omega) (by omega)
    exact homogeneous_constraint_dim_lower_bound ha hb ht hK hRelLeTN hN' h0 hh hδ hc x y hy hxy

end AuxiliaryTheory.CoordinateModels
