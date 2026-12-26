import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite product probability and the lopsided local lemma

Elementary tools for the Property B results: expectations over finite product
spaces and an asymmetric local lemma with directed dependencies.
-/

namespace PropertyB

open Finset

section LocalLemma

variable {Ω ι : Type*} [DecidableEq ι]

/-- The event that none of the events indexed by `S` occurs. -/
def avoid (B : ι → Set Ω) (S : Finset ι) : Set Ω := {ω | ∀ i ∈ S, ω ∉ B i}

lemma avoid_insert (B : ι → Set Ω) (S : Finset ι) (j : ι) :
    avoid B (insert j S) = avoid B S \ B j := by
  ext ω
  simp only [avoid, Set.mem_ofPred_eq, forall_mem_insert, Set.mem_sdiff]
  exact and_comm

/-- The directed (lopsided) asymmetric local lemma for an abstract finitely additive
probability. -/
theorem lll (P : Set Ω → ℝ) (h0 : ∀ A, 0 ≤ P A) (hu : P Set.univ = 1)
    (hadd : ∀ A B, P A = P (A ∩ B) + P (A \ B))
    (E : Finset ι) (B : ι → Set Ω) (Γ : ι → Finset ι) (x : ι → ℝ)
    (x0 : ∀ i ∈ E, 0 ≤ x i) (x1 : ∀ i ∈ E, x i < 1)
    (h : ∀ i ∈ E, ∀ S ⊆ E, i ∉ S → Disjoint S (Γ i) →
      P (B i ∩ avoid B S) ≤ x i * (∏ j ∈ E ∩ Γ i, (1 - x j)) * P (avoid B S)) :
    0 < P (avoid B E) := by
  have mono : ∀ A A' : Set Ω, A ⊆ A' → P A ≤ P A' := by
    intro A A' hA
    have := hadd A' A
    rw [Set.inter_eq_self_of_subset_right hA] at this
    linarith [h0 (A' \ A)]
  have key : ∀ S : Finset ι, S ⊆ E →
      0 < P (avoid B S) ∧ ∀ i ∈ E, i ∉ S → P (B i ∩ avoid B S) ≤ x i * P (avoid B S) := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
    intro hS
    have step : ∀ T : Finset ι, T ⊂ S → ∀ j ∈ E, j ∉ T →
        (1 - x j) * P (avoid B T) ≤ P (avoid B (insert j T)) := by
      intro T hT j hj hjT
      have h1 := (ih T hT (hT.subset.trans hS)).2 j hj hjT
      have h2 := hadd (avoid B T) (B j)
      rw [avoid_insert]
      rw [Set.inter_comm] at h1
      linarith
    have pos : 0 < P (avoid B S) := by
      rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
      · have : avoid B (∅ : Finset ι) = Set.univ := by ext; simp [avoid]
        rw [this, hu]; exact one_pos
      · have hT := erase_ssubset hj
        have h1 := step _ hT j (hS hj) (notMem_erase _ _)
        rw [insert_erase hj] at h1
        have h2 := (ih _ hT (hT.subset.trans hS)).1
        exact lt_of_lt_of_le (mul_pos (by linarith [x1 j (hS hj)]) h2) h1
    refine ⟨pos, fun i hi hiS => ?_⟩
    set S1 := S ∩ Γ i with hS1
    set S2 := S \ Γ i with hS2
    have hS2S : S2 ⊆ S := sdiff_subset
    have chain : ∀ T ⊆ S1, (∏ j ∈ T, (1 - x j)) * P (avoid B S2) ≤ P (avoid B (S2 ∪ T)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert j T hj ihT =>
        intro hsub
        have hjS1 : j ∈ S1 := hsub (mem_insert_self _ _)
        have hTS1 : T ⊆ S1 := (subset_insert _ _).trans hsub
        have hj' := mem_inter.1 hjS1
        have hjn : j ∉ S2 ∪ T := by
          rw [mem_union, not_or]
          exact ⟨fun hh => (mem_sdiff.1 hh).2 hj'.2, hj⟩
        have hlt : S2 ∪ T ⊂ S := by
          refine ⟨union_subset hS2S (hTS1.trans inter_subset_left), fun hh => ?_⟩
          exact hjn (hh hj'.1)
        have h1 := step _ hlt j (hS hj'.1) hjn
        rw [union_insert, prod_insert hj, mul_assoc]
        exact (mul_le_mul_of_nonneg_left (ihT hTS1)
          (by linarith [x1 j (hS hj'.1)])).trans h1
    have h2 := chain S1 Subset.rfl
    rw [show S2 ∪ S1 = S from sdiff_union_inter S (Γ i)] at h2
    have h3 := h i hi S2 (hS2S.trans hS) (fun hh => hiS (hS2S hh)) sdiff_disjoint
    have h4 : (∏ j ∈ E ∩ Γ i, (1 - x j)) ≤ ∏ j ∈ S1, (1 - x j) := by
      have hsub : S1 ⊆ E ∩ Γ i := inter_subset_inter hS Subset.rfl
      rw [← prod_sdiff hsub]
      refine mul_le_of_le_one_left ?_ ?_
      · exact prod_nonneg fun j hj => by linarith [x1 j (inter_subset_left (hsub hj))]
      · refine Finset.prod_le_one₀ (fun j hj => ?_) (fun j hj => ?_)
        · linarith [x1 j (inter_subset_left (mem_sdiff.1 hj).1)]
        · linarith [x0 j (inter_subset_left (mem_sdiff.1 hj).1)]
    calc P (B i ∩ avoid B S) ≤ P (B i ∩ avoid B S2) :=
          mono _ _ fun ω hω => ⟨hω.1, fun j hj => hω.2 j (hS2S hj)⟩
      _ ≤ x i * (∏ j ∈ E ∩ Γ i, (1 - x j)) * P (avoid B S2) := h3
      _ ≤ x i * (∏ j ∈ S1, (1 - x j)) * P (avoid B S2) := by
          gcongr
          · exact h0 _
          · exact x0 i hi
      _ = x i * ((∏ j ∈ S1, (1 - x j)) * P (avoid B S2)) := by ring
      _ ≤ x i * P (avoid B S) := mul_le_mul_of_nonneg_left h2 (x0 i hi)
  exact (key E Subset.rfl).1

end LocalLemma

/-- `1 - ∑ y ≤ ∏ (1 - y)` for `y` in `[0,1]`. -/
lemma one_sub_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ y i) (h1 : ∀ i ∈ s, y i ≤ 1) :
    1 - ∑ i ∈ s, y i ≤ ∏ i ∈ s, (1 - y i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have h2 := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have a := h0 j (mem_insert_self _ _)
    have b := h1 j (mem_insert_self _ _)
    have c : 0 ≤ ∑ i ∈ t, y i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    have d := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - y j)
    nlinarith

section Product

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

/-- Weight of a point of a finite product space. -/
def wt (w : V → α → ℝ) (ω : V → α) : ℝ := ∏ v, w v (ω v)

/-- Expectation for the product weights `w`. -/
def Ex (w : V → α → ℝ) (f : (V → α) → ℝ) : ℝ := ∑ ω, wt w ω * f ω

open Classical in
/-- Probability for the product weights `w`. -/
noncomputable def Pr (w : V → α → ℝ) (A : Set (V → α)) : ℝ :=
  Ex w fun ω => if ω ∈ A then 1 else 0

/-- Nonnegative weights with total mass one at every coordinate. -/
structure IsProb (w : V → α → ℝ) : Prop where
  nonneg : ∀ v a, 0 ≤ w v a
  total : ∀ v, ∑ a, w v a = 1

variable {w : V → α → ℝ}

omit [DecidableEq V] [DecidableEq α] in
lemma wt_nonneg (hw : IsProb w) (ω : V → α) : 0 ≤ wt w ω :=
  prod_nonneg fun _ _ => hw.nonneg _ _

omit [DecidableEq α] in
lemma Ex_prod (g : V → α → ℝ) :
    Ex w (fun ω => ∏ v, g v (ω v)) = ∏ v, ∑ a, w v a * g v a := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun ω _ => by rw [wt, ← prod_mul_distrib]

omit [DecidableEq α] in
lemma Ex_const (hw : IsProb w) (c : ℝ) : Ex w (fun _ => c) = c := by
  have h : Ex w (fun _ => 1) = 1 := by
    have := Ex_prod (w := w) (fun _ _ => 1)
    simpa [hw.total] using this
  unfold Ex at h ⊢
  rw [← sum_mul]
  simp only [mul_one] at h
  rw [h, one_mul]

omit [DecidableEq α] in
lemma Ex_add (f g : (V → α) → ℝ) : Ex w (fun ω => f ω + g ω) = Ex w f + Ex w g := by
  simp only [Ex, mul_add, sum_add_distrib]

omit [DecidableEq α] in
lemma Ex_sub (f g : (V → α) → ℝ) : Ex w (fun ω => f ω - g ω) = Ex w f - Ex w g := by
  simp only [Ex, mul_sub, sum_sub_distrib]

omit [DecidableEq α] in
lemma Ex_sum {κ : Type*} (s : Finset κ) (f : κ → (V → α) → ℝ) :
    Ex w (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, Ex w (f i) := by
  simp only [Ex, mul_sum]
  exact sum_comm

omit [DecidableEq α] in
lemma Ex_const_mul (c : ℝ) (f : (V → α) → ℝ) : Ex w (fun ω => c * f ω) = c * Ex w f := by
  simp only [Ex, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq α] in
lemma Ex_mono (hw : IsProb w) {f g : (V → α) → ℝ} (h : ∀ ω, f ω ≤ g ω) : Ex w f ≤ Ex w g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (wt_nonneg hw ω)

omit [DecidableEq α] in
lemma Ex_nonneg (hw : IsProb w) {f : (V → α) → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ Ex w f :=
  sum_nonneg fun ω _ => mul_nonneg (wt_nonneg hw ω) (h ω)

omit [DecidableEq α] in
lemma Pr_nonneg (hw : IsProb w) (A : Set (V → α)) : 0 ≤ Pr w A :=
  Ex_nonneg hw fun _ => by split_ifs <;> norm_num

omit [DecidableEq α] in
lemma Pr_univ (hw : IsProb w) : Pr w Set.univ = 1 := by
  simp only [Pr, Set.mem_univ, ite_true]
  exact Ex_const hw 1

omit [DecidableEq α] in
lemma Pr_add (A B : Set (V → α)) : Pr w A = Pr w (A ∩ B) + Pr w (A \ B) := by
  unfold Pr
  rw [← Ex_add]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB]

omit [DecidableEq α] in
lemma Pr_mono (hw : IsProb w) {A B : Set (V → α)} (h : A ⊆ B) : Pr w A ≤ Pr w B := by
  refine Ex_mono hw fun ω => ?_
  by_cases hA : ω ∈ A
  · simp [hA, h hA]
  · simp only [hA, ite_false]; split_ifs <;> norm_num

omit [DecidableEq α] in
/-- A union bound. -/
lemma Pr_le_sum (hw : IsProb w) {κ : Type*} (s : Finset κ) (A : Set (V → α))
    (B : κ → Set (V → α)) (h : ∀ ω ∈ A, ∃ i ∈ s, ω ∈ B i) :
    Pr w A ≤ ∑ i ∈ s, Pr w (B i) := by
  unfold Pr
  rw [← Ex_sum]
  refine Ex_mono hw fun ω => ?_
  classical
  split_ifs with hA
  · obtain ⟨i, hi, hω⟩ := h ω hA
    refine le_trans ?_ (single_le_sum (fun j _ => by split_ifs <;> norm_num) hi)
    simp [hω]
  · exact sum_nonneg fun j _ => by split_ifs <;> norm_num

/-- Probability of a box. -/
lemma Pr_box (hw : IsProb w) (U : Finset V) (A : V → Finset α) :
    Pr w {ω | ∀ v ∈ U, ω v ∈ A v} = ∏ v ∈ U, ∑ a ∈ A v, w v a := by
  have h := Ex_prod (w := w) (fun v a => if v ∈ U → a ∈ A v then 1 else 0)
  have e1 : Pr w {ω | ∀ v ∈ U, ω v ∈ A v} =
      Ex w (fun ω => ∏ v, if v ∈ U → ω v ∈ A v then 1 else 0) := by
    unfold Pr
    congr 1
    funext ω
    rw [Finset.prod_boole]
    simp
  rw [e1, h, ← prod_subset (subset_univ U)]
  · refine prod_congr rfl fun v hv => ?_
    simp only [hv, true_implies, mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    simp
  · intro v _ hv
    simp [hv, hw.total]

/-- `f` only looks at the coordinates in `S`. -/
def DependsOnSet {β : Type*} (f : (V → α) → β) (S : Finset V) : Prop :=
  ∀ ω ω' : V → α, (∀ v ∈ S, ω v = ω' v) → f ω = f ω'

omit [DecidableEq α] in
/-- Independence of functions of disjoint sets of coordinates. -/
lemma Ex_mul_of_disjoint (hw : IsProb w) {f g : (V → α) → ℝ} {S T : Finset V}
    (hf : DependsOnSet f S) (hg : DependsOnSet g T) (hST : Disjoint S T) :
    Ex w (fun ω => f ω * g ω) = Ex w f * Ex w g := by
  -- exchange the coordinates outside `S` between two independent copies
  let sw : (V → α) × (V → α) → (V → α) × (V → α) := fun p =>
    (fun v => if v ∈ S then p.1 v else p.2 v, fun v => if v ∈ S then p.2 v else p.1 v)
  have inv : Function.Involutive sw := by
    intro p
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_) <;>
      by_cases hv : v ∈ S <;> simp [sw, hv]
  have hwt : ∀ p, wt w (sw p).1 * wt w (sw p).2 = wt w p.1 * wt w p.2 := by
    intro p
    unfold wt
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S <;> simp [sw, hv, mul_comm]
  have key : ∑ p : (V → α) × (V → α), wt w p.1 * wt w p.2 * (f p.1 * g p.1) =
      ∑ p : (V → α) × (V → α), wt w p.1 * wt w p.2 * (f p.1 * g p.2) := by
    refine Fintype.sum_bijective sw inv.bijective _ _ fun p => ?_
    rw [hwt]
    have h1 : f (sw p).1 = f p.1 := hf _ _ fun v hv => by simp [sw, hv]
    have h2 : g (sw p).2 = g p.1 := hg _ _ fun v hv => by
      simp [sw, disjoint_right.1 hST hv]
    rw [h1, h2]
  have split : ∀ a b : (V → α) → ℝ,
      ∑ p : (V → α) × (V → α), wt w p.1 * wt w p.2 * (a p.1 * b p.2) = Ex w a * Ex w b := by
    intro a b
    rw [Ex, Ex, sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have l := split (fun ω => f ω * g ω) (fun _ => 1)
  rw [Ex_const hw, mul_one] at l
  simp only [mul_one] at l
  rw [← l, key, split]

omit [DecidableEq α] in
lemma Pr_inter_of_disjoint (hw : IsProb w) {A B : Set (V → α)} {S T : Finset V}
    (hA : DependsOnSet (· ∈ A) S) (hB : DependsOnSet (· ∈ B) T) (hST : Disjoint S T) :
    Pr w (A ∩ B) = Pr w A * Pr w B := by
  classical
  unfold Pr
  rw [← Ex_mul_of_disjoint hw (S := S) (T := T) (f := fun ω => if ω ∈ A then 1 else 0)
    (g := fun ω => if ω ∈ B then 1 else 0) ?_ ?_ hST]
  · congr 1
    funext ω
    by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [h1, h2]
  · intro ω ω' h
    exact if_congr (iff_of_eq (hA ω ω' h)) rfl rfl
  · intro ω ω' h
    exact if_congr (iff_of_eq (hB ω ω' h)) rfl rfl

omit [DecidableEq α] in
/-- A point of small `f` exists when the expectation is small. -/
lemma exists_of_Ex_lt (hw : IsProb w) {f : (V → α) → ℝ} {c : ℝ} (h : Ex w f < c) :
    ∃ ω, f ω < c ∧ 0 < wt w ω := by
  by_contra hc
  push Not at hc
  refine absurd h (not_lt.2 ?_)
  calc c = Ex w (fun _ => c) := (Ex_const hw c).symm
    _ ≤ Ex w f := sum_le_sum fun ω _ => by
        rcases (wt_nonneg hw ω).eq_or_lt with h0 | h0
        · simp [← h0]
        · refine mul_le_mul_of_nonneg_left ?_ h0.le
          by_contra hlt
          exact absurd (hc ω (not_le.1 hlt)) (not_le.2 h0)

end Product

end PropertyB
