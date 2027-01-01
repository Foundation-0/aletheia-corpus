import Erdos1183.TreeWindows

/-! Segmentation at changes of heavy status. A class index is just the
sum of two monotone counts. The required ideal supplies a rank coordinate
whose total variation is bounded by the active weight. -/

namespace Erdos1183.Tree.Segment
open Finset
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt : α → ℕ} {x : α} {T s t : ℕ} {U : Tile}

def big {α : Type*} [Fintype α] (wt : α → ℕ) (T : ℕ) := heavy wt (T-1)

noncomputable def can (wt : α → ℕ) (T t : ℕ) := big wt T ∩ possible α t
noncomputable def must (wt : α → ℕ) (T t : ℕ) := big wt T ∩ required α t
noncomputable def free (wt : α → ℕ) (T t : ℕ) := can wt T t \ must wt T t

noncomputable def groupAt (wt : α → ℕ) (T t : ℕ) :=
  (can wt T t).card + (must wt T t).card

omit [PartialOrder α] [DecidableEq α] in
theorem mem_big (hT : 0 < T) : x ∈ big wt T ↔ T ≤ wt x := by
  simp [big,heavy]
  omega

theorem mem_free : x ∈ free wt T t ↔ x ∈ big wt T ∧ x ∈ optional α t := by
  simp only [free,can,must,optional,mem_sdiff,mem_inter]
  tauto

theorem can_mono (wt : α → ℕ) (T : ℕ) : Monotone (can wt T) :=
  fun _ _ h => inter_subset_inter Subset.rfl (possible_mono α h)

theorem must_mono (wt : α → ℕ) (T : ℕ) : Monotone (must wt T) :=
  fun _ _ h => inter_subset_inter Subset.rfl (required_mono α h)

theorem monotone (wt : α → ℕ) (T : ℕ) : Monotone (groupAt wt T) :=
  fun _ _ h => Nat.add_le_add (card_le_card (can_mono wt T h))
    (card_le_card (must_mono wt T h))

theorem ordered_status (hst : s ≤ t) (he : groupAt wt T s = groupAt wt T t) :
    can wt T s = can wt T t ∧ must wt T s = must wt T t := by
  have hc := can_mono wt T hst
  have hm := must_mono wt T hst
  have h1 := card_le_card hc
  have h2 := card_le_card hm
  unfold groupAt at he
  exact ⟨eq_of_subset_of_card_le hc (by omega),eq_of_subset_of_card_le hm (by omega)⟩

theorem free_eq (he : groupAt wt T s = groupAt wt T t) :
    free wt T s = free wt T t := by
  rcases le_total s t with h|h
  · obtain ⟨h1,h2⟩ := ordered_status h he
    rw [free,free,h1,h2]
  · obtain ⟨h1,h2⟩ := ordered_status h he.symm
    rw [free,free,h1,h2]

noncomputable def axis (wt : α → ℕ) (T : ℕ) : Axis where
  h := Fintype.card α
  size := weight wt univ
  count := 2*(big wt T).card + 1
  groupAt := groupAt wt T
  shift := fun t => weight wt (required α t)
  mono := monotone wt T
  ordered := fun _ _ h => Terminal.weight_mono wt (required_mono _ h)
  valid := by
    intro t
    have h1 : can wt T t ⊆ big wt T := inter_subset_left
    have h2 : must wt T t ⊆ big wt T := inter_subset_left
    rw [two_mul]
    exact Nat.lt_succ_iff.mpr (Nat.add_le_add (card_le_card h1) (card_le_card h2))
  bounded := fun _ => Terminal.weight_mono _ (subset_univ _)

theorem count_mul (hT : 0 < T) (hn : T ≤ weight wt univ+1) :
    (axis wt T).count * T ≤ 3*(weight wt univ+1) := by
  have h1 : (big wt T).card*T ≤ weight wt univ := by
    have h := heavy_count wt (T-1)
    rw [Nat.sub_add_cancel hT] at h
    exact h
  change (2*(big wt T).card+1)*T ≤ _
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

theorem free_fixed (hT : 0 < T) (hu : childLength wt U < T) (ht : U.Contains t) :
    free wt T t ⊆ U.fixedPart α := by
  intro x hx
  obtain ⟨hb,hx⟩ := mem_free.mp hx
  have hw : x ∈ U.window α := by
    obtain ⟨hf,hl⟩ := mem_optional.mp hx
    exact Tile.mem_window.mpr ⟨hf.trans ht.2,ht.1.trans hl⟩
  by_contra hh
  have hm : x ∈ U.moving α := mem_sdiff.mpr ⟨hw,hh⟩
  have h1 : wt x ≤ weight wt (U.moving α) :=
    single_le_sum (f := wt) (fun _ _ => Nat.zero_le _) hm
  have h2 := (mem_big hT).mp hb
  unfold childLength at hu
  omega

theorem fixed_free (hc : U.Clean α) (ht : U.Contains t) :
    U.fixedPart α ∩ big wt T ⊆ free wt T t :=
  fun _ hx => mem_free.mpr ⟨(mem_inter.mp hx).2,hc.fixed_optional ht (mem_inter.mp hx).1⟩

theorem short_group (hT : 0 < T) (hu : childLength wt U < T) (hc : U.Clean α)
    (hs : U.Contains s) (ht : U.Contains t) :
    free wt T s = free wt T t := by
  have he : ∀ t, U.Contains t → free wt T t = U.fixedPart α ∩ big wt T := by
    intro t ht
    exact Subset.antisymm (fun x hx => mem_inter.mpr
      ⟨free_fixed hT hu ht hx,(mem_free.mp hx).1⟩) (fixed_free hc ht)
  exact (he s hs).trans (he t ht).symm

end Erdos1183.Tree.Segment
