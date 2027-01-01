import Erdos1183.TreeHeavy
import Erdos1183.TerminalBox

/-! Select the longest primary row on actual qualified source intervals.
All coefficients and maximality assertions concern those exact sources.
A pair of rows from distinct sources is never counted as one witness. -/

namespace Erdos1183.Tree.Incoming
open Finset Terminal
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt : α → ℕ} {b Q h g p s d n k D A T e : ℕ}
    {I : Finset α} {z : ℕ × Finset α} {ok : ℕ → Prop}

noncomputable def points (wt : α → ℕ) (Q h : ℕ) (z : ℕ × Finset α) :=
  (source wt z.1 Q h z.2).image (weight wt)

theorem points_sub (wt : α → ℕ) (Q h : ℕ) (z : ℕ × Finset α) :
    points wt Q h z ⊆ (ideals α).image (weight wt) := by
  intro x hx
  obtain ⟨I,hi,rfl⟩ := mem_image.mp hx
  exact mem_image_of_mem _ (mem_ideals.mpr (mem_source.mp hi).1)

theorem has_row (hc : Q*Q ≤ h) (hi : I ∈ members wt Q h b z) :
    ∃ a n, 2*b ≤ n ∧ row a z.1 n ⊆ points wt Q h z := by
  obtain ⟨hi,G,hp,hh⟩ := mem_members.mp hi
  obtain ⟨C,U,_,_,he⟩ := source_box ⟨I,hi⟩
  have hm := hp.source_movable hc he hi
  have ht := (mem_box.mp (he.symm ▸ hi : I ∈ box C U)).2
  refine ⟨weight wt (I \ G),G.card,hh,?_⟩
  intro x hx
  obtain ⟨J,hj,hh',hI,hJ⟩ := hp.cube.site hx
  refine mem_image.mpr ⟨J,?_,hJ⟩
  rw [← he]
  refine mem_box.mpr ⟨hI,?_,hh'.trans ?_⟩
  · intro y hy
    exact hj (mem_sdiff.mpr ⟨ht.1 hy,fun hg => (mem_sdiff.mp (hm hg)).2 hy⟩)
  · exact union_subset (sdiff_subset.trans ht.2) (hp.sub.trans ht.2)

structure Primary (wt : α → ℕ) (Q h b s A : ℕ) (ok : ℕ → Prop) : Prop where
  first : ∃ z ∈ keep wt Q h b s ok, ∃ e a,
    Terminal.Step z.1 Q e ∧ row a e A ⊆ points wt Q h z
  full : ∀ z ∈ keep wt Q h b s ok, Caps (points wt Q h z) z.1 Q A
  lower : 2*b ≤ A

theorem Limits.primary (u : Limits wt Q h b g p) (hf : (group wt Q h b s ok).Nonempty) :
    ∃ A, Primary wt Q h b s A ok := by
  let K := keep wt Q h b s ok
  let R := fun n => ∃ z ∈ K, ∃ e a, Terminal.Step z.1 Q e ∧ row a e n ⊆ points wt Q h z
  let F := (range (ideals α).card).filter R
  have hg (n : ℕ) (hn : R n) : n ∈ F := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,hn⟩
    obtain ⟨z,_,e,a,he,hs⟩ := hn
    have hi := (card_le_card (hs.trans (points_sub wt Q h z))).trans card_image_le
    rw [row_card he.pos] at hi
    exact hi
  obtain ⟨I,hi⟩ := hf
  obtain ⟨z,hz,hi⟩ := mem_group.mp hi
  obtain ⟨a,n,hl,hs⟩ := has_row u.compat hi
  have hn : n ∈ F := hg n ⟨z,hz,z.1,a,Terminal.Step.initial
    (u.positive (mem_keep.mp hz).1) Q,hs⟩
  have hp : F.Nonempty := ⟨n,hn⟩
  refine ⟨F.max' hp,(mem_filter.mp (max'_mem F hp)).2,?_,hl.trans (le_max' _ _ hn)⟩
  intro y hy e he c m hu
  exact le_max' F m (hg m ⟨y,hy,e,c,he,hu⟩)

structure Cost (wt : α → ℕ) (Q h b g T : ℕ) : Prop where
  range : 4*h ≤ 2*b
  depth : Q ≤ T
  need : initialNeed Q T h ≤ 2*b
  levels : ((ideals α).image (weight wt)).card ≤ 2^g
  slope : 2*((g+1)*(32*g)*(20*Q*g)) ≤ T

namespace Primary
variable (H : Primary wt Q h b s A ok)
include H

theorem size : A+1 ≤ ((ideals α).image (weight wt)).card := by
  obtain ⟨z,_,e,a,he,hs⟩ := H.first
  have hh := card_le_card (hs.trans (points_sub wt Q h z))
  rwa [row_card he.pos] at hh

theorem estimate (u : Limits wt Q h b g p) (C : Cost wt Q h b g T)
    (hz : z ∈ keep wt Q h b s ok) :
    Estimate wt z.1 Q A (localCost Q g T) (members wt Q h b z) := by
  have hp : 0 < h := (Nat.mul_pos u.qpos u.qpos).trans_le u.compat
  have hr : Rules wt (points wt Q h z) z.1 Q h g A T :=
    ⟨u.pos,u.positive (mem_keep.mp hz).1,u.qpos,u.gpos,hp,C.range.trans H.lower,
      C.depth,u.small,H.size.trans C.levels,C.slope,H.full _ hz⟩
  exact source_estimate (Z := z.2) hr u.compat C.need
    (fun _ hi => mem_image_of_mem _ hi)
    (fun _ hi => (mem_members.mp hi).2)
    (fun _ hi => (mem_source.mp (mem_members.mp hi).1).2)

theorem lower_bound (u : Batch wt Q h b g p s k) (C : Cost wt Q h b g T)
    (hm : (ideals α).card ≤ 4*(group wt Q h b s ok).card) :
    k ≤ A + (localCost Q g T + bits g p + 2) := by
  obtain ⟨z,hz,hz'⟩ := u.largest hm
  have hh := (H.estimate u.toLimits C hz).count
  have he := (u.lower.trans hz').trans (Nat.mul_le_mul_left _ hh)
  rw [← pow_add] at he
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp he
  omega

end Primary
end Erdos1183.Tree.Incoming

