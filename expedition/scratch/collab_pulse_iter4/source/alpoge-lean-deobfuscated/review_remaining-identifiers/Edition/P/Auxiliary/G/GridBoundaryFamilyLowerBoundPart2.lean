/- Reading edition
Embeds coordinate grids with a marked vertex, defines boundary grid tensor families, and
combines spread gain and label cost estimates to bound binary contractions of tensor
powers from below.
-/

module

public import P.Auxiliary.W.WeightedContractionLowerBoundPart2
public import P.Auxiliary.R.ReplicatedTensorSpreadGainPart2
import P.Auxiliary.R.ReplicationAndSupportIntegralsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
set_option linter.unusedSectionVars false
variable {V : Type} {Wi2 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Wi2 v)]
  [∀ v, Fintype (Wo v)]

def gridEmbedding {m : ℕ} (q : V → Fin m) (v : V) : V → Fin (m + 1) :=
  fun u => if u = v then (q u).castSucc else (q u).succ

abbrev GridBoundary (V : Type) [DecidableEq V] (m : ℕ) : Type :=
  {s : (V → Fin (m + 1)) × V // ¬ ∃ q : V → Fin m, gridEmbedding q s.2 = s.1}

def gridLabel (y : V → EuclideanPlane) {m : ℕ} (s : (V → Fin (m + 1)) × V) : EuclideanPlane :=
  ∑ u, ((s.1 u : ℕ) : ℝ) • y u + y s.2

def gridFamily (T : (∀ v, Wi2 v × Wo v) → ℚ) (m R : ℕ) :
    StructuralData (V → Fin m) ((∀ v, Wi2 v) × Fin R) (∀ v, Wo v) (GridBoundary V m)
      fun s => Wi2 s.1.2 × Wo s.1.2 :=
  fun z w x => ∏ t : V → Fin (m + 1), T fun v =>
    if h : ∃ q : V → Fin m, gridEmbedding q v = t then ((z h.choose).1 v, w h.choose v)
    else x ⟨(t, v), h⟩

theorem grid_embedding_injective {m : ℕ} (v : V) : Function.Injective fun q : V → Fin m => gridEmbedding q v :=
  fun q q' h => funext fun u => by
    have := congrFun h u
    by_cases hu : u = v <;> simpa [gridEmbedding, hu] using this

instance [Nonempty V] (m : ℕ) : Nonempty (GridBoundary V m) :=
  ⟨⟨(fun _ => Fin.last m, Classical.arbitrary V), fun ⟨q, hq⟩ => by
    simpa [gridEmbedding, (Fin.castSucc_lt_last _).ne] using congrFun hq (Classical.arbitrary V)⟩⟩

theorem grid_boundary_card_bound (m : ℕ) :
    Fintype.card (GridBoundary V m) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
  choose u hu using fun s : GridBoundary V m => show ∃ u, s.1.1 u = if u = s.1.2 then Fin.last m else 0 by
    by_contra h
    push_neg at h
    choose q hq using fun u =>
      show ∃ j : Fin m, (if u = s.1.2 then j.castSucc else j.succ) = s.1.1 u by
      have := h u
      split_ifs at this ⊢ <;> simpa [Fin.exists_castSucc_eq, Fin.exists_succ_eq]
    exact s.2 ⟨q, funext hq⟩
  have := Fintype.card_le_of_injective (fun p : GridBoundary V m × Fin (m + 1) =>
    ((p.1.1.2, u p.1), Function.update p.1.1.1 (u p.1) p.2)) fun ⟨s, j⟩ ⟨s', j'⟩ h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨hWitness, hus⟩, ht⟩ := h
    rw [hus] at ht
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun w => ?_) hWitness))
      (by simpa using congrFun ht (u s'))
    by_cases hw : w = u s'
    · have h1 := hu s
      rw [hus, hWitness] at h1
      rw [hw, h1, hu]
    · simpa [hw] using congrFun ht w
  simpa [sq] using this

theorem grid_label_norm_le (y : V → EuclideanPlane) {m : ℕ} (s : (V → Fin (m + 1)) × V) :
    ‖gridLabel y s‖ ≤ (m + 1) * ∑ u, ‖y u‖ := by
  rw [gridLabel, add_mul, one_mul, mul_sum]
  refine norm_add_le_of_le (norm_sum_le_of_le _ fun u _ => ?_)
    (single_le_sum (f := fun u => ‖y u‖) (fun _ _ => norm_nonneg _) (mem_univ _))
  rw [norm_smul, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (s.1 u).is_le) (norm_nonneg _)

section LocalResults
open FlatValuationAveraging
variable {m : ℕ} {A : Type} [Fintype A] [DecidableEq A] {node : A → V → Fin m}

private def gridNode (node : A → V → Fin m) (t : V → Fin (m + 1)) (p : V × FiberSelection node) :
    GridBoundary V m ⊕ A :=
  if h : ∃ q : V → Fin m, gridEmbedding q p.1 = t then .inr (p.2 h.choose) else .inl ⟨(t, p.1), h⟩

private theorem grid_node_embedding (q : V → Fin m) (v : V) (a : FiberSelection node) :
    gridNode node (gridEmbedding q v) (v, a) = .inr (a q) := by
  have h : ∃ q', gridEmbedding q' v = gridEmbedding q v := ⟨q, rfl⟩
  simp only [gridNode, dif_pos h]
  exact congrArg (fun b => Sum.inr (a b).1) (grid_embedding_injective v h.choose_spec)

open Classical in
private theorem evaluate_of_fiber_section {B Z W P : Type} {X : P → Type} [Fintype B] [DecidableEq B]
    [Fintype Z] [Fintype W] (S : StructuralData B Z W P X) {node : A → B} (a₀ : FiberSelection node)
    (x : ∀ p, sumFamily X (fun _ : A => Z × W) p) :
    S.exposeGrades node x = if ∀ b a, node a = b → x (.inr a) = x (.inr (a₀ b)) then
      S (fun b => (x (.inr (a₀ b))).1) (fun b => (x (.inr (a₀ b))).2) fun v => x (.inl v)
    else 0 := by
  rw [StructuralData.exposeGrades, ← Fintype.sum_prod_type',
    Fintype.sum_eq_single ((fun b => (x (.inr (a₀ b))).1), fun b => (x (.inr (a₀ b))).2)]
  · congr 1
    exact propext
      ⟨fun h b a ha => by subst ha; simpa using h a, fun h a => by simpa using h _ a rfl⟩
  · rintro ⟨z, w⟩ hNonzero
    refine if_neg fun h => hNonzero ?_
    simp only [h, (a₀ _).2]

private theorem grid_family_rat_restriction (T : (∀ v, Wi2 v × Wo v) → ℚ) (R : ℕ)
    (hn : Function.Surjective node) :
    RatRestricts (tensor2 (bigTensor (X := fun _ _ => ∀ v, Wi2 v × Wo v) fun t => pullbackReplicate (gridNode node t) T)
      (bigTensor (X := fun _ _ => Fin R) fun q => diagonalIndicator (({a | node a = q} : Finset A).map .inr)))
      ((gridFamily T m R).exposeGrades node) := by
  obtain ⟨a₀⟩ := nonempty_fiber_selection hn
  have ha₀ b : node (a₀ b : A) = b := (a₀ b).2
  refine RatRestricts.sub' (fun
    | .inl s => fun x => x.1 s.1.1 s.1.2
    | .inr a => fun x => ((fun v => (x.1 (gridEmbedding (node a) v) v).1, x.2 (node a)),
        fun v => (x.1 (gridEmbedding (node a) v) v).2)) fun x => ?_
  rw [evaluate_of_fiber_section _ a₀]
  simp only [tensor2, bigTensor]
  split_ifs with hP
  · refine Eq.trans ?_ (mul_one _)
    congr 1
    · simp only [gridFamily]
      refine prod_congr rfl fun t _ => ?_
      rw [pullbackReplicate, replicated_tensor_apply T a₀, if_pos]
      · congr 1
        funext v
        by_cases h : ∃ q, gridEmbedding q v = t
        · rw [gridNode, dif_pos h, dif_pos h]
          simp [ha₀, h.choose_spec]
        · rw [gridNode, dif_neg h, dif_neg h]
      · intro v a
        by_cases h : ∃ q, gridEmbedding q v = t
        · obtain ⟨q, rfl⟩ := h
          have := hP q (a q) (a q).2
          simp only [Prod.mk.injEq, funext_iff, grid_node_embedding, (a q).2, ha₀] at this ⊢
          exact Prod.ext (this.1.1 v) (this.2 v)
        · simp [gridNode, dif_neg h]
    · refine prod_eq_one fun q _ => ?_
      rw [diagonalIndicator, if_pos]
      simp only [Finset.mem_map, Finset.mem_filter, mem_univ, true_and,
        Function.Embedding.inr_apply]
      rintro _ ⟨a, rfl, rfl⟩ _ ⟨a', ha', rfl⟩
      have h1 := hP _ a rfl
      have h2 := hP _ a' ha'
      simp only [Prod.mk.injEq, ha₀, ha'] at h1 h2
      rw [h1.1.2, h2.1.2]
  ·
    push_neg at hP
    obtain ⟨_, a, rfl, hNonzero⟩ := hP
    by_cases hWitness : ∀ v, (x (.inr a)).1 (gridEmbedding (node a) v) v =
      (x (.inr (a₀ (node a)))).1 (gridEmbedding (node a) v) v
    · refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (node a)) ?_)
      rw [diagonalIndicator, if_neg]
      intro h
      have hl := h (.inr a) (by simp) (.inr (a₀ (node a))) (by simp [ha₀])
      exact hNonzero (by simp [ha₀, hWitness, hl])
    · push_neg at hWitness
      obtain ⟨v, hWitness⟩ := hWitness
      refine mul_eq_zero_of_left (prod_eq_zero (mem_univ (gridEmbedding (node a) v)) ?_) _
      rw [pullbackReplicate, replicated_tensor_apply T a₀, if_neg]
      intro h
      exact hWitness (by simpa [grid_node_embedding] using h v (Function.update a₀ (node a) ⟨a, rfl⟩))

private theorem grid_family_value_lower_bound (G : Flat) {T : (∀ v, Wi2 v × Wo v) → ℚ} (h0 : T ≠ 0) (R : ℕ)
    [Nonempty (Fin R)] (hn : Function.Surjective node) (y : GridBoundary V m → EuclideanPlane) (pos : A → EuclideanPlane) :
    ∑ t, G.val (mkLabeled (replicate3 T (FiberSelection node)) (Sum.elim y pos ∘ gridNode node t)) +
      (∑ q, halfSupportIntegral2 (nodePositions node pos q)) * Real.log R ≤
        G.val (mkLabeled ((gridFamily T m R).exposeGrades node) (Sum.elim y pos)) := by
  haveI := nonempty_fiber_selection hn
  have h1 t : pullbackReplicate (gridNode node t) T ≠ 0 := regrouped_tensor_ne_zero _ h0
  have h2 q :
      diagonalIndicator (V := GridBoundary V m ⊕ A) (A := Fin R) (({a | node a = q} : Finset A).map .inr) ≠ 0 :=
    diagonal_ne_zero _
  refine le_trans ?_
    (G.mono _ _ _ (grid_family_rat_restriction T R hn) (tensor_ne_zero (bigTensor_ne_zero h1) (bigTensor_ne_zero h2)))
  rw [G.mul _ _ _ (bigTensor_ne_zero h1) (bigTensor_ne_zero h2), G.bigTensor _ h1, G.bigTensor _ h2, sum_mul]
  exact add_le_add (sum_le_sum fun t _ => copied_val_le_regrouped_val G.toTensorValuation _ T _)
    (sum_congr rfl fun q _ => by rw [flat_val_fiber_diagonal G hn, Fintype.card_fin]).le

private theorem sum_grid_label_difference (y : V → EuclideanPlane) (pos : A → EuclideanPlane) (p : V × FiberSelection node) :
    ∑ t, (Sum.elim (fun s : GridBoundary V m => gridLabel y s.1) pos (gridNode node t p) -
      gridLabel y (t, p.1)) =
      ∑ q, pos (p.2 q) - ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  obtain ⟨v, a⟩ := p
  rw [← sum_sub_distrib]
  refine (Fintype.sum_of_injective _ (grid_embedding_injective v) _ _ (fun t ht => ?_) fun q => ?_).symm
  · simp [gridNode, fun q => mt (⟨q, ·⟩) ht]
  have e u : ((gridEmbedding q v u : ℕ) : ℝ) • y u =
      ((q u : ℕ) + 1 : ℝ) • y u - if u = v then y u else 0 := by
    by_cases hu : u = v <;> simp [gridEmbedding, hu, add_smul]
  simp [grid_node_embedding, gridLabel, e, sum_sub_distrib]

private theorem grid_value_sum_lower_bound (G : Flat) {T : (∀ v, Wi2 v × Wo v) → ℚ} (y : V → EuclideanPlane) {c : ℝ}
    (hLowerBound18 : HasSpreadGain G T y c) (hn : Function.Surjective node) (pos : A → EuclideanPlane) :
    (m + 1) ^ Fintype.card V * G.val (mkLabeled T y) + (∑ q, halfSupportIntegral2 (nodePositions node pos q)) * c ≤ ∑ t,
      G.val (mkLabeled (replicate3 T (FiberSelection node))
        (Sum.elim (fun s => gridLabel y s.1) pos ∘ gridNode node t)) := by
  haveI := nonempty_fiber_selection hn
  set N : ℝ := (m + 1) ^ Fintype.card V with hNDef6
  have hN : 0 < N := by positivity
  set P : EuclideanPlane := ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u with hP
  have h1 := hLowerBound18 (FiberSelection node) fun a => N⁻¹ • (∑ q, pos (a q) - P)
  have hk : Flat.halfSupportIntegral (fun a : FiberSelection node => N⁻¹ • (∑ q, pos (a q) - P)) =
      N⁻¹ * ∑ q, halfSupportIntegral2 (nodePositions node pos q) := by
    simp_rw [smul_sub, sub_eq_add_neg]
    rw [halfSupport_translate, halfSupport_smul _ (inv_nonneg.2 hN.le), half_support_fiber_selection_sum hn]
  have hc : (Fintype.card (V → Fin (m + 1)) : ℝ) = N := by simp [hNDef6]
  have h2 := flat_val_le_average_translates G (replicate3 T (FiberSelection node))
    (fun t => Sum.elim (fun s : GridBoundary V m => gridLabel y s.1) pos ∘ gridNode node t)
    (fun t => ∑ u, ((t u : ℕ) : ℝ) • y u) (fun p => y p.1 + N⁻¹ • (∑ q, pos (p.2 q) - P))
    fun p => by
      have e := sum_grid_label_difference y pos p
      simp only [Function.comp, gridLabel, sub_add_eq_sub_sub, sum_sub_distrib, sum_const,
        card_univ, ← Nat.cast_smul_eq_nsmul ℝ, hc] at e ⊢
      rw [smul_add, smul_smul, mul_inv_cancel₀ hN.ne', one_smul, hP, ← e]
      abel
  rw [hk] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hN.le
  rw [mul_add, mul_left_comm, mul_inv_cancel_left₀ hN.ne'] at h3
  rw [hc] at h2
  linarith

end LocalResults

theorem exists_binary_grid_eval_lower_bound (G : Flat) [Nonempty V] {T : (∀ v, Wi2 v × Wo v) → ℚ} (h0 : T ≠ 0) (y : V → EuclideanPlane)
    {c : ℝ} (hLowerBound18 : HasSpreadGain G T y c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ ((gridFamily T m R).scale2 ν).weightedContraction u θ ≠ 0 ∧
      ν * ((m + 1) ^ Fintype.card V * G.val (mkLabeled T y) - ε) ≤
        G.val (mkLabeled (((gridFamily T m R).scale2 ν).weightedContraction u θ) fun s => gridLabel y s.1) := by
  haveI : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have hProductNeZero : gridFamily T m R ≠ 0 := fun h => hx₀ <| by
    obtain ⟨t, -, ht⟩ := prod_eq_zero_iff.1 (congrFun (congrFun (congrFun h
      fun _ => (fun v => (x₀ v).1, ⟨0, hR⟩)) fun _ v => (x₀ v).2) fun s => x₀ s.1.2)
    convert ht using 2
    funext v
    split_ifs <;> rfl
  refine exists_pow_eval_lower_bound G hProductNeZero _ _ (fun A _ _ node pos hn => ?_) hε
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun v _ =>
    Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨(x₀ v).2⟩).ne']
  have hNodeSumNonneg : 0 ≤ ∑ b, halfSupportIntegral2 (nodePositions node pos b) :=
    sum_nonneg fun b _ => halfPerimeter_nonneg ((Set.toFinite {a | node a = b}).image pos).isBounded
  linarith [grid_value_sum_lower_bound G y hLowerBound18 hn pos, grid_family_value_lower_bound G h0 R hn (fun s => gridLabel y s.1) pos,
    mul_le_mul_of_nonneg_left hc hNodeSumNonneg]

end AuxiliaryTheory.PlanarValuation
