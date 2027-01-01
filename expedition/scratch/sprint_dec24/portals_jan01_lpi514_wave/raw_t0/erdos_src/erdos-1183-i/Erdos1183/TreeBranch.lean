import Erdos1183.TreeNode
import Erdos1183.TreeBudget

/-! Deterministic score decomposition at a branch. Omitted low ideals pay
only for nonexpanded times. High ideals may be bounded on the larger set of
times outside continuing children. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {C G : Finset Tile} {H : Finset α → Prop} {W : ℕ}

def omitted (α : Type*) [Fintype α] (G : Finset Tile) :=
  range (Fintype.card α+1) \ timesOf G

noncomputable def outside (α : Type*) [PartialOrder α] [Fintype α] (G : Finset Tile) :=
  (ideals α).filter fun X => X.card ∈ omitted α G

noncomputable def highOutside (H : Finset α → Prop) (G : Finset Tile) :=
  (outside α G).filter H

noncomputable def lowTime (H : Finset α → Prop) (t : ℕ) :=
  (ideals α).filter fun X => X.card = t ∧ ¬ H X

omit [DecidableEq α] in
theorem covered_ideals (α : Type*) [PartialOrder α] [Fintype α] (G : Finset Tile) :
    (ideals α).card ≤ (outside α G).card +
      ∑ T ∈ G, (box (required α T.b) (possible α T.c)).card := by
  let B (T : Tile) := box (required α T.b) (possible α T.c)
  have hs : ideals α ⊆ outside α G ∪ G.biUnion B := by
    intro X hx
    by_cases ht : X.card ∈ timesOf G
    · obtain ⟨T,hT,hc⟩ := mem_timesOf.mp ht
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨T,hT,Tile.in_window hc (ideal_in_box (mem_ideals.mp hx) rfl)⟩)
    · have hb := (card_le_univ X)
      exact mem_union_left _ (mem_filter.mpr
        ⟨hx,mem_sdiff.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hb),ht⟩⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

omit [DecidableEq α] in
theorem outside_bound (hc : C ⊆ G) (hW : ∀ t ∈ omitted α G, (lowTime H t).card ≤ W) :
    (outside α G).card ≤ (highOutside H C).card + (omitted α G).card * W := by
  have hs : outside α G ⊆ highOutside H C ∪ (omitted α G).biUnion (lowTime H) := by
    intro X hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    by_cases hh : H X
    · have h1 : timesOf C ⊆ timesOf G := by
        intro t ht
        obtain ⟨T,hT,he⟩ := mem_timesOf.mp ht
        exact mem_timesOf.mpr ⟨T,hc hT,he⟩
      have hi : X.card ∈ omitted α C := mem_sdiff.mpr
        ⟨(mem_sdiff.mp ht).1,fun h => (mem_sdiff.mp ht).2 (h1 h)⟩
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hi⟩,hh⟩)
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨X.card,ht,mem_filter.mpr ⟨hx,rfl,hh⟩⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (union_cost _ _ hW) _))

namespace Node

variable {P : Node α} {wt : α → ℕ}

theorem Separated.split (h : P.Separated) (wt : α → ℕ) (hc : ∀ T ∈ G, T.Clean ↥P.active) :
    P.score ≤ P.copies * (outside ↥P.active G).card + ∑ T ∈ G, (P.child wt T).score := by
  have h1 := Nat.mul_le_mul_left P.copies (covered_ideals ↥P.active G)
  rw [Nat.mul_add,mul_sum] at h1
  rw [score,card_traces_ideals P.active]
  exact h1.trans (Nat.add_le_add_left (sum_le_sum fun T ht =>
    (h.child_score (hc T ht) wt).ge) _)

theorem Separated.branch (h : P.Separated) (wt : α → ℕ) (hc : ∀ T ∈ G, T.Clean ↥P.active)
    {H : Finset ↥P.active → Prop}
    (hs : C ⊆ G) (hW : ∀ t ∈ omitted ↥P.active G, (lowTime H t).card ≤ W) :
    P.score ≤ P.copies * (highOutside H C).card +
      P.copies * (omitted ↥P.active G).card * W + ∑ T ∈ G, (P.child wt T).score := by
  refine (h.split wt hc).trans (Nat.add_le_add_right ?_ _)
  have h1 := Nat.mul_le_mul_left P.copies (outside_bound hs hW)
  rwa [Nat.mul_add,← Nat.mul_assoc] at h1

theorem Separated.choice (h : P.Separated) (wt : α → ℕ) (g : Grid ↥P.active)
    {o : ℕ} (ho : o ∈ g.origins) (k : ℕ) :
    (P.score : ℝ) ≤ (P.copies : ℝ) * (outside ↥P.active (g.chosen o k)).card +
      ∑ T ∈ g.chosen o k, ((P.child wt T).score : ℝ) := by
  exact_mod_cast h.split wt (G := g.chosen o k)
    (fun T ht => (g.schedule o ho).clean T (mem_filter.mp ht).1)

theorem Separated.mean_score (h : P.Separated) (wt : α → ℕ) (g : Grid ↥P.active) :
    (P.score : ℝ) ≤
      (𝔼 o ∈ g.origins, 𝔼 k ∈ range g.R,
        (P.copies : ℝ) * (outside ↥P.active (g.chosen o k)).card) +
      g.mean (fun T => ((P.child wt T).score : ℝ)) := by
  have h1 := expect_le_expect (s := g.origins) fun o ho =>
    expect_le_expect (s := range g.R) fun k _ => h.choice wt g ho k
  have hr := nonempty_range_iff.mpr g.positive.ne'
  simpa only [Grid.mean,expect_const hr,expect_const g.nonempty,expect_add_distrib] using h1


variable {g : Grid ↥P.active} {A B : ℕ} {ε : ℝ} {f : ℕ → ℝ}

theorem cost_nn (P : Node α) (wt : α → ℕ) (hf : ∀ z, 0 ≤ f z) : 0 ≤ P.cost wt f :=
  potential_nonneg _ _ hf _

theorem defect_site (P : Node α) (wt : α → ℕ) (hf : ∀ z, 0 ≤ f z)
    {z : ℕ} (hz : z ∈ P.footprint wt) :
    f z ≤ (P.copies : ℝ)^2 * P.cost wt f := by
  obtain ⟨V,hV,u,hu,rfl⟩ := mem_footprint.mp hz
  exact potential_site _ hf hV (Nat.lt_succ_iff.mp hu)

theorem cost_pays (P : Node α) (wt : α → ℕ) (hf : ∀ z, 0 ≤ f z)
    {z : ℕ} (hz : z ∈ P.footprint wt) (hs : (P.copies : ℝ)^2 * P.score ≤ f z) :
    (P.score : ℝ) ≤ P.cost wt f := by
  have hp : 0 < (P.copies : ℝ) := Nat.cast_pos.mpr P.copies_pos
  exact le_of_mul_le_mul_left (hs.trans (P.defect_site wt hf hz)) (pow_pos hp _)

theorem Separated.mean_cost (h : P.Separated) (hp : g.Periodic)
    (hwt : ∀ x, 0 < wt x) (hf : ∀ z, 0 ≤ f z) (ha : Cap ↥P.active A)
    (hd : ∀ i < g.n, 2*A+1 ≤ g.D i)
    (hδ : ∀ i < g.n, ((2*g.D (i+B)+2*A+1 : ℕ) : ℝ) / g.D i ≤ ε) :
    g.mean (fun T => (P.child wt T).cost wt f) ≤ (1 + g.rate B ε) * P.cost wt f := by
  have he := g.mean_congr (f := fun T => (P.child wt T).cost wt f)
    (fun o ho T ht => h.child_cost ((g.schedule o ho).clean T ht) wt f)
  have h1 := hp.product ha (P.subwt_pos hwt) hd hδ hf (traces P.carry) (P.start wt)
  rw [P.subwt_full] at h1
  exact he.le.trans h1

omit [Fintype α] in
theorem mean_length (hp : g.Periodic)
    (hwt : ∀ x, 0 < wt x) (ha : Cap ↥P.active A)
    (hd : ∀ i, i+1 < g.n → 2*g.D (i+1) ≤ g.D i)
    (hD : ∀ i < g.n, A + g.R + 1 ≤ g.D i) :
    g.mean (fun T => ((P.child wt T).length wt : ℝ)) ≤
      Grid.overhead g.R * (P.length wt : ℝ) := by
  have h1 := hp.length_bound ha (P.subwt_pos hwt) hd hD
  rw [P.subwt_full] at h1
  simp_rw [P.child_length]
  exact h1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ _))
    (by unfold Grid.overhead; positivity))

omit [Fintype α] in
theorem mean_uncovered (hp : g.Periodic)
    (hwt : ∀ x, 0 < wt x) (ha : Cap ↥P.active A)
    (hd : ∀ i, i+1 < g.n → 2*g.D (i+1) ≤ g.D i)
    (hD : ∀ i < g.n, A + g.R + 1 ≤ g.D i)
    {e : ↥P.active → ℕ} (he : ∀ x, Entry x (e x))
    (H : ℕ → ℕ → Finset Tile) (hs : ∀ o ∈ g.origins, ∀ k ∈ range g.R, H o k ⊆ g.chosen o k) :
    (𝔼 o ∈ g.origins, 𝔼 k ∈ range g.R, (uncovered (P.subwt wt) e (H o k) : ℝ)) +
    (𝔼 o ∈ g.origins, 𝔼 k ∈ range g.R, ∑ T ∈ H o k, ((P.child wt T).length wt : ℝ)) ≤
      Grid.overhead g.R * (P.length wt : ℝ) := by
  have h1 := hp.expenditure_bound he ha (P.subwt_pos hwt) hd hD H hs
  simp only [Grid.expenditure,expect_add_distrib,P.subwt_full] at h1
  simp_rw [P.child_length]
  exact h1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ _))
    (by unfold Grid.overhead; positivity))

end Node
end Erdos1183.Tree

