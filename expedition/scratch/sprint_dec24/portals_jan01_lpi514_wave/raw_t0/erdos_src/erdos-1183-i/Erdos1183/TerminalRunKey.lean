import Erdos1183.TerminalRunZone

/-! A single monotone index cuts the cardinality clock at changes of
heavy status and reference-weight bins. The leftmost reference entry
of any run is already in the endpoint allowance. No heavy singleton
needs a separate charging rule. -/

namespace Erdos1183.Terminal.Run

open Finset _root_.Erdos1183.Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {x : α} {u v t A H M : ℕ} {J : Extension α} {wt : α → ℕ}

noncomputable def started (wt : α → ℕ) (H t : ℕ) := heavy wt H ∩ possible α t
noncomputable def ended (wt : α → ℕ) (H t : ℕ) := heavy wt H ∩ required α (t-1)

noncomputable def index (J : Extension α) (wt : α → ℕ) (H M t : ℕ) :=
  (started wt H t).card + (ended wt H t).card + weight wt (J.J t) / M

theorem started_mono (wt : α → ℕ) (H : ℕ) : Monotone (started wt H) :=
  fun _ _ h => inter_subset_inter Subset.rfl (possible_mono α h)

theorem ended_mono (wt : α → ℕ) (H : ℕ) : Monotone (ended wt H) :=
  fun _ _ h => inter_subset_inter Subset.rfl (required_mono α (Nat.sub_le_sub_right h _))

theorem index_mono (J : Extension α) (wt : α → ℕ) (H M : ℕ) : Monotone (index J wt H M) := by
  intro u v huv
  exact Nat.add_le_add (Nat.add_le_add (card_le_card (started_mono wt H huv))
    (card_le_card (ended_mono wt H huv))) (Nat.div_le_div_right (weight_mono _ (J.inc huv)))

theorem index_bound (J : Extension α) (wt : α → ℕ) (hH : H < M) (t : ℕ) :
    index J wt H M t ≤ 3*(weight wt univ / (H+1)) := by
  have h1 := card_le_card (show started wt H t ⊆ heavy wt H from inter_subset_left)
  have h2 := card_le_card (show ended wt H t ⊆ heavy wt H from inter_subset_left)
  have hh : (heavy wt H).card ≤ weight wt univ / (H+1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos H)).mpr (heavy_count wt H)
  have h3 : weight wt (J.J t) / M ≤ weight wt univ / (H+1) :=
    (Nat.div_le_div_right (weight_mono wt (subset_univ _))).trans
      (Nat.div_le_div_left hH (Nat.succ_pos _))
  unfold index
  omega

structure Stable (J : Extension α) (wt : α → ℕ) (H M u v : ℕ) : Prop where
  ordered : u ≤ v
  bound : v ≤ Fintype.card α
  same : index J wt H M u = index J wt H M v

theorem Stable.fixed (h : Stable J wt H M u v) :
    started wt H u = started wt H v ∧ ended wt H u = ended wt H v ∧
    weight wt (J.J u) / M = weight wt (J.J v) / M := by
  have h1 := started_mono wt H h.ordered
  have h2 := ended_mono wt H h.ordered
  have hc := card_le_card h1
  have hd := card_le_card h2
  have he : weight wt (J.J u) / M ≤ weight wt (J.J v) / M :=
    Nat.div_le_div_right (weight_mono wt (J.inc h.ordered))
  have hh := h.same
  unfold index at hh
  exact ⟨eq_of_subset_of_card_le h1 (by omega),eq_of_subset_of_card_le h2 (by omega),by omega⟩

theorem Stable.heavy (h : Stable J wt H M u v) (hx : x ∈ zone α u v)
    (hh : H < wt x) : x ∈ body α u v := by
  have hx' : x ∈ Tree.heavy wt H := mem_filter.mpr ⟨mem_univ _,hh⟩
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hx
  have hs : x ∈ started wt H v := mem_inter.mpr ⟨hx',hp⟩
  rw [← h.fixed.1] at hs
  refine mem_sdiff.mpr ⟨(mem_inter.mp hs).2,?_⟩
  intro he
  have hm : x ∈ ended wt H v := mem_inter.mpr ⟨hx',he⟩
  rw [← h.fixed.2.1] at hm
  exact hn (mem_inter.mp hm).2

theorem Stable.rim_light (h : Stable J wt H M u v) (hx : x ∈ rim J u v) : wt x ≤ H := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  exact le_of_not_gt fun hh => hn (mem_union_left _ (h.heavy hx hh))

theorem Stable.light_weight (h : Stable J wt H M u v) (hm : 0 < M) :
    weight wt (light J u v) < M := by
  have hs : light J u v ⊆ J.J v \ J.J u := filter_subset _ _
  have hu := weight_mono wt hs
  have hd : weight wt (J.J v \ J.J u) + weight wt (J.J u) = weight wt (J.J v) :=
    sum_sdiff (J.inc h.ordered)
  have h1 := Nat.lt_mul_div_succ (weight wt (J.J v)) hm
  have h2 := Nat.mul_div_le (weight wt (J.J u)) M
  rw [← h.fixed.2.2,Nat.mul_succ] at h1
  omega

end Erdos1183.Terminal.Run
