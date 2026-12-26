/- Reading edition
Defines approximate orbit relations for paired map sequences on a unit-interval model,
proves power-of-W arithmetic bounds, and shows by descending induction that their Zariski
closures have transcendence degree at most N.
-/

import P.AdditionalResults.O.OrbitCollisionsAndAlgebraicClosure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.K
open MvPolynomial Module
open ArithmeticBackground (Qbar)
open BoundContext (defectIdeal Over maxValuation2)
open BoundContext.D BoundContext.exists_common_evaluation_bases Set
variable {N L W c₀ p₀ : ℕ}
theorem pow_le_pow_of_le (h : 2 ≤ W) {a b : ℕ} (k : a ≤ b) : W ^ a ≤ W ^ b := Nat.pow_le_pow_right (by omega) k
theorem add_le_pow_of_lt (h : 2 ≤ W) {x y a b c : ℕ} (p : x ≤ W ^ a) (q : y ≤ W ^ b) (k : a < c ∧ b < c) : x + y ≤ W ^ c := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt k.1)
  have := p.trans (pow_le_pow_of_le h (Nat.le_of_lt_succ k.1))
  have := q.trans (pow_le_pow_of_le h (Nat.le_of_lt_succ k.2))
  rw [pow_succ]; nlinarith
theorem mul_le_pow_of_le (h : 2 ≤ W) {x y a b c : ℕ} (p : x ≤ W ^ a) (q : y ≤ W ^ b) (k : a + b ≤ c) : x * y ≤ W ^ c :=
  (Nat.mul_le_mul p q).trans ((pow_add W a b).ge.trans (pow_le_pow_of_le h k))
theorem pow_le_pow_of_mul_le2 (h : 2 ≤ W) {x a b c : ℕ} (p : x ≤ W ^ a) (k : a * b ≤ c) : x ^ b ≤ W ^ c :=
  (Nat.pow_le_pow_left p b).trans ((pow_mul W a b).ge.trans (pow_le_pow_of_le h k))
theorem two_le_pow_of_one_le (h : 2 ≤ W) {a : ℕ} (k : 1 ≤ a) : 2 ≤ W ^ a := h.trans (Nat.le_self_pow (by omega) W)
namespace OrbitPairSetup
variable (w : OrbitPairSetup N L W c₀ p₀) {I : Type} (cc : I → w.μ.X → Qbar) (ε : ℝ)
def coordinateForm4 (j : ℕ) (t : Fin (w.n j)) : (Fin N → Qbar) → Qbar := totalVariationDistance (w.f' j) (w.A j t) (w.m j)
def IsRelativelyClose (j : ℕ) : PairRel N := fun a b => ∀ t i, w.μ.pairDistance (cc i) (w.coordinateForm4 j t) a b ≤ ε
def shadowingRelation (j n : ℕ) : PairRel N := fun a b => (∃ a₀ b₀, w.Dg a₀ b₀ ∧ a = shiftedOrbit w.f 0 a₀ j) ∧ withinBounds w.f' j n b ∧
  projLogHeight (shiftedOrbit w.f' j b n) ≤ w.U + w.U ∧ ∀ i < n, w.IsRelativelyClose cc ε (j + i) (shiftedOrbit w.f j a i) (shiftedOrbit w.f' j b i)
def CloseFiberInjective : Prop := ∀ j < L, ∀ a₀ b₀, w.Dg a₀ b₀ → ∀ y y', den (w.f' j) y ≠ 0 → den (w.f' j) y' ≠ 0 →
  act2 (w.f' j) y = act2 (w.f' j) y' → w.IsRelativelyClose cc ε j (shiftedOrbit w.f 0 a₀ j) y → w.IsRelativelyClose cc ε j (shiftedOrbit w.f 0 a₀ j) y' → y = y'
structure SeparatedCoveringData [Fintype I] (e : ℕ) : Prop where
  s : HeightGrowthHyp w.f L W w.U
  s' : HeightGrowthHyp w.f' L W w.U
  e1 : c₀ + 2 ≤ e
  mem : ∀ i x, cc i x ∈ w.E
  card : W ^ c₀ * Fintype.card I ≤ W ^ e
  sumBound5 : w.CloseFiberInjective cc (1 / (W ^ e : ℕ) + 1 / (W ^ e : ℕ))
theorem test_function_bounded_quotient (h : 2 ≤ W) {j : ℕ} (hj : j < L) (t) {e : ℕ} (he : c₀ + 2 ≤ e) :
    IsRationalOver w.E (W ^ e) (w.coordinateForm4 j t) (affineComponent (w.f' j) 0 ^ w.m j) :=
  have d := w.deg j hj
  have k := w.stageBounds j hj
  ⟨w.A j t, (k.2.2.2 t).1, pow_mem (S := coeffSubring4 w.E _) (affineChart_coeffs_mem d.2.2.2 0) _, (k.2.2.2 t).2.trans (pow_le_pow_of_le h (by omega)),
    (totalDegree_pow _ _).trans (mul_le_pow_of_le h k.2.1 ((totalDegree_affineChart_le _ _).trans (d.2.2.1.trans_le d.2.1)) he),
    fun y _ => by rw [map_pow]; exact congrArg (_ / · ^ _) (aeval_affineComponent _ _ y).symm⟩
theorem hScaledSum4 (h : 2 ≤ W) {e : ℕ} (he : c₀ + 1 ≤ e) : w.U + w.U ≤ w.θ * (W ^ e : ℕ) := by
  have t : 0 < w.θ := pos_of_mul_pos_left (one_pos.trans_le (w.hU.1.trans w.hU.2)) (by positivity)
  have : ((W ^ c₀ + W ^ c₀ : ℕ) : ℝ) ≤ (W ^ e : ℕ) := Nat.cast_le.2 (add_le_pow_of_lt h le_rfl le_rfl ⟨he, he⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this t.le)
  push_cast; linarith [w.hU.2]
theorem exists_admissible_test_family (hq : HeightAxioms2) (routingBound : PigeonholeApproximation) (hPseudometric : AdelicDistancePseudometric) (h : 2 ≤ W) (hp : W ^ c₀ ≤ p₀) :
    ∃ (I : Type) (_ : Fintype I) (cc : I → w.μ.X → Qbar), w.SeparatedCoveringData cc (8 * (c₀ + 2)) := by
  haveI := w.fin
  have u := w.hScaledSum4 h (e := c₀ + 2) (by omega)
  have u1 := w.hU.1
  have hProductNonneg2 : 4 ≤ W ^ (c₀ + 2) := mul_le_pow_of_le h (two_le_pow_of_one_le h le_rfl) (two_le_pow_of_one_le h le_rfl) (by omega)
  obtain ⟨cc, c1, c2⟩ := exists_separating_coefficients routingBound hPseudometric w.μ w.hDegreeBounds.2 N hProductNonneg2 (by linarith)
  refine ⟨_, _, cc, ⟨h, u1, fun a => (hq.2.1 N a).1, fun j k => ⟨(w.deg j k).1, (w.deg j k).2.1⟩, fun j k a => (w.cr j k a).1⟩,
    ⟨h, u1, fun a => (hq.2.1 N a).1, fun j k => (w.deg j k).2.2.1 ▸ ⟨(w.deg j k).1, (w.deg j k).2.1⟩,
      fun j k a => (w.cr j k a).2⟩, by omega, c1, mul_le_pow_of_le h le_rfl ((Fintype.card_fin _).trans_le (add_le_pow_of_lt h (mul_le_pow_of_le h
        (two_le_pow_of_one_le h le_rfl) (pow_le_pow_of_mul_le2 h le_rfl le_rfl) le_rfl) (pow_zero W).ge (c := 4 * c₀ + 10) (by omega))) (by omega),
    fun j hj a₀ b₀ d y y' n n' e k k' => ?_⟩
  obtain ⟨-, o, d⟩ := w.dg _ _ d
  obtain ⟨-, -, d1, d2, d3⟩ := d j hj.le
  have o := o j hj
  rw [zero_add] at o
  have le : 1 / ((W ^ (8 * (c₀ + 2)) : ℕ) : ℝ) + 1 / (W ^ (8 * (c₀ + 2)) : ℕ) ≤ 1 / ((W ^ (c₀ + 2) : ℕ) : ℝ) ^ 7 := by
    have p : (4 : ℝ) ≤ (W ^ (c₀ + 2) : ℕ) := by exact_mod_cast hProductNonneg2
    rw [mul_comm 8, pow_mul, Nat.cast_pow _ 8, ← add_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ _ 7]
    nlinarith [pow_pos (show (0 : ℝ) < (W ^ (c₀ + 2) : ℕ) by linarith) 7]
  obtain ⟨x, hx⟩ := c2 (Fin (w.n j) × Bool) Finset.univ (fun p => w.coordinateForm4 j p.1) _ _ (fun p => cond p.2 y' y)
    (by simpa using mul_le_pow_of_le h (w.stageBounds j hj).1 (two_le_pow_of_one_le h le_rfl) (by omega)) d2 fun p _ =>
      ⟨div_mem (eval_mem_of_coeffs ((w.stageBounds j hj).2.2.2 _).1 fun l => (d1 l).2) (pow_mem ((congrArg (· ∈ w.E) (aeval_affineComponent _ 0 _)).mp
        (eval_mem_of_coeffs (affineChart_coeffs_mem (w.deg j hj).2.2.2 0) fun l => (d1 l).2)) _), div_ne_zero (d3 hj _).1 (pow_ne_zero _ o),
        (d3 hj _).2.trans (by linarith), fun i => le_trans (by rcases p with ⟨t, _ | _⟩; exacts [k t i, k' t i]) le⟩
  exact (w.stageBounds j hj).2.2.1 _ (w.μ.nonarchimedean2 x) (fun m a b => w.μ.int x m a (b.trans hp)) y y' n n' e fun t =>
    ⟨_, hx (t, false) (Finset.mem_univ _), hx (t, true) (Finset.mem_univ _)⟩
variable {w cc ε} {j n : ℕ} {a b : Fin N → Qbar}
theorem shadowingRelation.left (h : w.shadowingRelation cc ε j n a b) (k : j + n ≤ L) : withinBounds w.f j n a ∧ projLogHeight (shiftedOrbit w.f j a n) ≤ w.U + w.U := by
  obtain ⟨⟨a₀, b₀, d, rfl⟩, -⟩ := h
  obtain ⟨o, -, d⟩ := w.dg _ _ d
  have := o.shift k
  have e := (d _ k).1
  rw [iterate_add3] at e
  rw [zero_add] at this e
  exact ⟨this, by linarith [w.hU.1]⟩
theorem shadowingRelation.shift (s : HeightGrowthHyp w.f' L W w.U) (h : w.shadowingRelation cc ε j n a b) (k : j + n ≤ L) {i t : ℕ} (l : i + t ≤ n) :
    w.shadowingRelation cc ε (j + i) t (shiftedOrbit w.f j a i) (shiftedOrbit w.f' j b i) := by
  obtain ⟨⟨a₀, b₀, d, rfl⟩, o, e, c⟩ := h
  refine ⟨⟨a₀, b₀, d, by rw [iterate_add3, zero_add]⟩, o.shift l, ?_, fun u hu => ?_⟩
  · rw [← iterate_add3]; exact s.iterate_height_le_of_final_le (zero_le_one.trans s.one) k o e l
  · rw [← iterate_add3 (j := j), ← iterate_add3 (j := j), add_assoc]; exact c _ (by omega)
theorem shadowingRelation.le (s : HeightGrowthHyp w.f' L W w.U) (h : w.shadowingRelation cc ε j n a b) (k : j + n ≤ L) {t : ℕ} (l : t ≤ n) : w.shadowingRelation cc ε j t a b :=
  h.shift s k (i := 0) (by omega)
theorem iterate_degree_eq (w : OrbitPairSetup N L W c₀ p₀) (k : j + n ≤ L) : (iterComp w.f' j n).d = (iterComp w.f j n).d :=
  iterComp_degree_congr fun i _ => (w.deg _ (by omega)).2.2.1
end OrbitPairSetup
theorem iterate_congr_of_action_eq {f : ℕ → ArithmeticBackground.HomogeneousSelfMap Qbar N} {j n : ℕ} {b b' : Fin N → Qbar} (e : act2 (f j) b = act2 (f j) b')
    (d : den (f j) b' ≠ 0) (o : withinBounds f j (n + 1) b) : withinBounds f j (n + 1) b' ∧ shiftedOrbit f j b' (n + 1) = shiftedOrbit f j b (n + 1) := by
  have k : ∀ t, shiftedOrbit f j b' (t + 1) = shiftedOrbit f j b (t + 1) := fun t => by
    induction t with
    | zero => exact e.symm
    | succ t ih => exact congrArg (act2 _) ih
  refine ⟨fun i hi => ?_, k n⟩
  cases i with
  | zero => exact d
  | succ i => rw [k]; exact o _ hi
def ClosureRankBound (N e n κ m : ℕ) : Prop := ∀ L W c₀ p₀ (w : OrbitPairSetup N L W c₀ p₀) (I : Type) [Fintype I] (cc : I → w.μ.X → Qbar), w.SeparatedCoveringData cc e →
  ∀ j, j + n ≤ L → TranscendenceDegreeBound (vanishingPolys (w.shadowingRelation cc (1 / (W ^ e : ℕ)) j n) (W ^ κ)) m
theorem rank_bound_descent_step (g1 : GenericSpecializationBound2) (int : GenericIntegralityTransfer) (dom : MapAlgebraicOverSource) (deg : DegreeBoundOfNonAlgebraic) (fix : GaloisFixedDescent) (hLogRatio2 : ProximityReduction) {e n κ m : ℕ} (hm : N ≤ m) (hκ : 1 ≤ κ)
    (H : ClosureRankBound N e n κ (m + 1)) : ∃ n' κ', 1 ≤ κ' ∧ ClosureRankBound N e n' κ' m := by
  obtain ⟨c₁, g1⟩ := dense_specializations_of_vanishing g1 N
  obtain ⟨c₂, nb⟩ := exists_collision_of_large_degree deg dom fix N
  obtain ⟨c₃, hLogRatio2⟩ := distance_bound_for_family hLogRatio2 N
  obtain ⟨c₄, co⟩ := exists_distinct_preimage_specialization int dom N
  obtain ⟨a, hFactorEq2⟩ : ∃ a, a = κ * c₂ + 1 := ⟨_, rfl⟩
  obtain ⟨n₁, en⟩ : ∃ a, a = e * c₃ := ⟨_, rfl⟩
  obtain ⟨t, intervalProjection2⟩ : ∃ t, t = κ + e + 2 * (n₁ + 1) * c₃ + 4 := ⟨_, rfl⟩
  refine ⟨a + n + (n₁ + 1), t * c₄ + t + 2 * a + 1 + κ * c₁ + 1, by omega, fun L W c₀ p₀ w I _ cc B j hj Ω _ _ _ ξ η i o => ?_⟩
  haveI := w.fin
  have h := B.s.two
  have hMulLe17 := two_le_pow_of_one_le h hκ
  by_contra! r
  replace r : ((m + 1 : ℕ) : ℕ∞) ≤ growthRate Qbar (Sum.elim ξ η) := Order.add_one_le_of_lt r
  have H := H L W c₀ p₀ w I cc B
  have hStepAux5 := g1 _ (W ^ (t * c₄ + t + 2 * a + 1)) _ _ Ω ξ η hMulLe17 ((H j (by omega)).top i (o.mono_of_le3 (fun _ _ p => p.le B.s' hj
    (by omega)) (pow_le_pow_of_le h (by omega))) r) (fun _ _ p => p.le B.s' hj (by omega))
    (o.mono_of_le3 (fun _ _ p => p) (add_le_pow_of_lt h le_rfl (pow_le_pow_of_mul_le2 h le_rfl le_rfl) (by omega)))
  obtain ⟨one_le_I_one, three_le_two_pow_I_one⟩ := hStepAux5.withinBounds_of_dense fun _ _ p => ⟨(p.left hj).1, p.2.1⟩
  have level2 : ∀ s ≤ a, denseSpecializations (shiftedOrbit w.f j ξ s) (shiftedOrbit w.f' j η s) (W ^ (t * c₄ + t)) (w.shadowingRelation cc _ (j + s) (n + (n₁ + 1))) ∧
      AlgIndependent (shiftedOrbit w.f j ξ s) ∧ ((m + 1 : ℕ) : ℕ∞) ≤ growthRate Qbar (Sum.elim (shiftedOrbit w.f j ξ s) (shiftedOrbit w.f' j η s)) ∧
      Top (vanishingPolys (w.shadowingRelation cc (1 / (W ^ e : ℕ)) (j + s) n) (W ^ κ)) (Sum.elim (shiftedOrbit w.f j ξ s) (shiftedOrbit w.f' j η s)) := fun s hs => by
    have l : s ≤ a + n + (n₁ + 1) := by omega
    have g := denseSpecializations.push (w.iterate_degree_eq (j := j) (n := s) (by omega)) (hStepAux5.mono (fun _ _ p => p) (mul_le_pow_of_le h le_rfl (mul_le_pow_of_le h
      (two_le_pow_of_one_le h le_rfl) (B.s.composite_degree_bounds (by omega)).2 le_rfl) (a := t * c₄ + t) (by omega))) (one_le_I_one.le l).iterComp.1 (three_le_two_pow_I_one.le l).iterComp.1
      (P' := w.shadowingRelation cc _ (j + s) (n + (n₁ + 1))) fun x y p => ⟨((p.left hj).1.le l).iterComp.1, (p.2.1.le l).iterComp.1, by
        rw [((p.left hj).1.le l).iterComp.2, (p.2.1.le l).iterComp.2]; exact p.shift B.s' hj (by omega)⟩
    rw [(one_le_I_one.le l).iterComp.2, (three_le_two_pow_I_one.le l).iterComp.2] at g
    have i' := algIndep_iff_card_le_rank.2 ((algIndep_iff_card_le_rank.1 i).trans (rank_le_of_range_subset_closure (range_subset_closure_iterate dom (one_le_I_one.le l))))
    have r' := r.trans (rank_le_of_range_subset_closure (range_sumElim_subset_closure (range_subset_closure_iterate dom (one_le_I_one.le l)) (range_subset_closure_iterate dom (three_le_two_pow_I_one.le l))))
    exact ⟨g, i', r', (H _ (by omega)).top i' (g.mono (fun _ _ p => p.le B.s' (by omega) (by omega))
      (pow_le_pow_of_le h (by omega))).on r'⟩
  obtain ⟨s, hs, η', one_le_y, y2, hCubeAux⟩ := nb _ _ w.f w.f' j a Ω ξ η hMulLe17 (fun _ h => h.1) (one_le_I_one.le (by omega)) (three_le_two_pow_I_one.le (by omega))
    (level2 a le_rfl).2.2.2 (lt_of_lt_of_le (by norm_cast; omega) (level2 a le_rfl).2.2.1)
    ((pow_le_pow_of_mul_le2 h le_rfl le_rfl).trans_lt ((Nat.pow_lt_pow_right h (by omega)).trans_le (B.s'.composite_degree_bounds (by omega)).1))
  obtain ⟨g, i', -, htPos2⟩ := level2 s hs.le
  have coordDeriv := three_le_two_pow_I_one s (by omega)
  have l1 : j + s + (n₁ + 1) ≤ L := by omega
  have exists_closureRankBound : j + s + (n + (n₁ + 1)) ≤ L := by omega
  have routing_index_count_le_two_pow_T : j + s < L := by omega
  replace g := g.mono (fun _ _ p => p.le B.s' exists_closureRankBound (Nat.le_add_left _ n)) le_rfl
  have d := B.s.composite_degree_bounds l1
  have d' := pow_le_pow_of_mul_le2 h d.2 (b := c₃) le_rfl
  have e1 := B.e1
  have scaleChain : ∀ x y, w.shadowingRelation cc (1 / (W ^ e : ℕ)) (j + s) (n₁ + 1) x y → Condition (iterComp w.f (j + s) (n₁ + 1)) (w.U + w.U) x :=
    fun x y p => B.s.scaleChain l1 (p.left l1).1 (p.left l1).2
  obtain ⟨q, hFirstProduct, hSecondProduct, hDeltaLe4⟩ := hLogRatio2 _ _ _ _ w.μ _ _ Ω _ _ (W ^ e) _ (1 / (W ^ e : ℕ)) (Fin (w.n (j + s)) × I) (fun p => cc p.2)
    (fun p => w.coordinateForm4 _ p.1) (two_le_pow_of_one_le h (by omega)) ((pow_le_pow_of_mul_le2 h le_rfl (by omega)).trans d.1) (w.iterate_degree_eq l1)
    (w.hDegreeBounds.1.trans (Nat.le_self_pow (by omega) W)) (by linarith [w.hU.1]) (w.hScaledSum4 h (by omega)) i'
    (fun p => ⟨_, w.test_function_bounded_quotient h routing_index_count_le_two_pow_T p.1 e1, by rw [map_pow, aeval_affineComponent]; exact pow_ne_zero _ coordDeriv⟩)
    (g.mono (fun x y p => ⟨scaleChain x y p, B.s'.scaleChain l1 p.2.1 p.2.2.1, fun u => p.2.2.2 0 (by omega) u.1 u.2⟩)
      (d'.trans (pow_le_pow_of_le h (by omega))))
  rw [Fintype.card_prod, Fintype.card_fin] at hFirstProduct
  obtain ⟨ρ, r1, r2, hImageEq2⟩ := co (W ^ t) _ _ Ω _ _ η' q (two_le_pow_of_one_le h (by omega)) (fun _ p => p.1.trans (pow_le_pow_of_le h (by omega)))
    (add_le_pow_of_lt h (hFirstProduct.trans (mul_le_pow_of_le h ((Nat.mul_le_mul_right _ (w.stageBounds _ routing_index_count_le_two_pow_T).1).trans B.card) d' le_rfl))
      (mul_le_pow_of_le h (two_le_pow_of_one_le h le_rfl) (B.s'.deg _ routing_index_count_le_two_pow_T).2 le_rfl) (by omega)) htPos2 coordDeriv one_le_y y2 hCubeAux hSecondProduct
  obtain ⟨x, y, p, k1_2, k2⟩ := g ρ (r1.trans (pow_le_pow_of_mul_le2 h le_rfl (by omega))) r2
  obtain ⟨y', hOneLeZ2, topGram, three_term_ratio_bound, derivativeFourthPowerValue, hZAux3⟩ := hImageEq2 x y k1_2 k2 (p.2.1 0 (by omega))
  obtain ⟨hSBound5, hCompare6⟩ := iterate_congr_of_action_eq hZAux3 derivativeFourthPowerValue p.2.1
  have := hDeltaLe4 x y' topGram three_term_ratio_bound (scaleChain x y p) (B.s'.scaleChain l1 hSBound5 (hCompare6 ▸ p.2.2.1))
  obtain ⟨⟨a₀, b₀, dg, rfl⟩, p1, -, p2⟩ := p
  exact hOneLeZ2 (B.sumBound5 _ routing_index_count_le_two_pow_T a₀ b₀ dg y y' (p1 0 (by omega)) derivativeFourthPowerValue hZAux3
    (fun u v => (p2 0 (by omega) u v).trans (le_add_of_nonneg_right (by positivity))) fun u v => this (u, v)).symm
theorem exists_closureRankBound (g1 : GenericSpecializationBound2) (int : GenericIntegralityTransfer) (dom : MapAlgebraicOverSource) (deg : DegreeBoundOfNonAlgebraic) (fix : GaloisFixedDescent) (hLogRatio2 : ProximityReduction) (N e : ℕ) :
    ∃ n κ, 1 ≤ κ ∧ ClosureRankBound N e n κ N := by
  have : ∀ t ≤ N, ∃ n κ, 1 ≤ κ ∧ ClosureRankBound N e n κ (N + t) := fun t ht => by
    induction ht using Nat.decreasingInduction with
    | self => exact ⟨0, 1, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ξ η _ _ => by simpa using rank_le_card2 (Sum.elim ξ η)⟩
    | of_succ t _ ih =>
      obtain ⟨n, κ, a, b⟩ := ih
      exact rank_bound_descent_step g1 int dom deg fix hLogRatio2 (by omega) a b
  exact this 0 N.zero_le

end SupplementaryConditions.K
