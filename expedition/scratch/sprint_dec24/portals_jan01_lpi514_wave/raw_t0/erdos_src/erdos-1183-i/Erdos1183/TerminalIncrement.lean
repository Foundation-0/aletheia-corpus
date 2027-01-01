import Erdos1183.TerminalModular
import Erdos1183.TerminalChains

/-! Integer-rank valuations on ideals are sums of fixed item
increments. Recording those sums separately on each chain also
preserves the record on the intersection of equal-record ideals. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α β : Type*} [PartialOrder α] [DecidableEq α] [Fintype α] [AddCommGroup β]
variable {wt : α → ℕ} {a w : ℕ} {c : α → Fin w} {f : α → β}
variable {tag : ℕ → β} {S : Finset ℕ} {I J : Finset α}

noncomputable def increment (wt : α → ℕ) (a : ℕ) (tag : ℕ → β) (x : α) : β :=
  tag (a+weight wt (predSet {x})+wt x) - tag (a+weight wt (predSet {x}))

theorem Preserves.increment_sum (ht : Preserves S tag)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S) (hi : IsIdeal I) :
    tag (a+weight wt I) = tag a + ∑ x ∈ I, increment wt a tag x := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases hn : I.Nonempty
    · obtain ⟨x,hx⟩ := I.exists_maximal hn
      have he : IsIdeal (I.erase x) := by
        intro y z hyz hz
        have ⟨hne,hm⟩ := mem_erase.mp hz
        refine mem_erase.mpr ⟨?_,hi hyz hm⟩
        rintro rfl
        exact hne (le_antisymm (hx.2 hm hyz) hyz)
      have hp : I.erase x ⊂ I := erase_ssubset hx.1
      have hh := ih _ hp he
      have hf : Flat wt (wt x) {x} := by
        refine ⟨by simp,?_⟩
        intro y z hy hz _
        exact (mem_singleton.mp hy).trans (mem_singleton.mp hz).symm
      have hb := hs _ hf.pred_cube.bottom
      have hu := hs _ hf.pred_cube.top
      rw [hf.pred_cube.top_weight,card_singleton,one_mul,← Nat.add_assoc] at hu
      have hw : wt x + weight wt (I.erase x) = weight wt I := add_sum_erase _ _ hx.1
      have htag := ht.sum hb hu (hs _ he) (hs _ hi) (by omega)
      have hdiff : tag (a+weight wt I) - tag (a+weight wt (I.erase x)) =
          increment wt a tag x := by
        rw [increment,sub_eq_sub_iff_add_eq_add,add_comm _ (tag (a+weight wt (predSet {x})))]
        exact htag
      rw [← add_sum_erase _ _ hx.1,← hdiff,hh]
      abel
    · simp [not_nonempty_iff_eq_empty.mp hn,weight]

noncomputable def chainCode (c : α → Fin w) (f : α → β) (I : Finset α) (i : Fin w) : β :=
  ∑ x ∈ I with c x = i, f x

omit [PartialOrder α] [DecidableEq α] [Fintype α] in
theorem chain_total (c : α → Fin w) (f : α → β) (I : Finset α) :
    ∑ i, chainCode c f I i = ∑ x ∈ I, f x := by
  simp only [chainCode,sum_filter]
  rw [sum_comm]
  simp

omit [DecidableEq α] [Fintype α] in
theorem ChainCover.comparable (hc : ChainCover c) (hi : IsIdeal I) (hj : IsIdeal J)
    (i : Fin w) :
    I.filter (fun x => c x = i) ⊆ J ∨ J.filter (fun x => c x = i) ⊆ I := by
  by_cases h : I.filter (fun x => c x = i) ⊆ J
  · exact Or.inl h
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h
  obtain ⟨hm,he⟩ := mem_filter.mp hx
  right
  intro y hy
  obtain ⟨hy',he'⟩ := mem_filter.mp hy
  rcases hc x y (he.trans he'.symm) with hle | hle
  · exact (hx' (hj hle hy')).elim
  · exact hi hle hm

omit [Fintype α] in
theorem ChainCover.meet_code (hc : ChainCover c) (hi : IsIdeal I) (hj : IsIdeal J)
    (he : chainCode c f I = chainCode c f J) : chainCode c f (I ∩ J) = chainCode c f I := by
  funext i
  have aux : ∀ U V : Finset α, U.filter (fun x => c x = i) ⊆ V →
      chainCode c f (U ∩ V) i = chainCode c f U i := by
    intro U V hs
    unfold chainCode
    apply sum_congr _ (fun _ _ => rfl)
    ext x
    simp only [mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hs (mem_filter.mpr h)⟩,h.2⟩⟩
  rcases hc.comparable hi hj i with h | h
  · exact aux I J h
  · rw [inter_comm,aux J I h]
    exact congrFun he.symm i

theorem Preserves.chain_eq (ht : Preserves S tag)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S) (hi : IsIdeal I) (hj : IsIdeal J)
    (he : chainCode c (increment wt a tag) I = chainCode c (increment wt a tag) J) :
    tag (a+weight wt I) = tag (a+weight wt J) := by
  rw [ht.increment_sum hs hi,ht.increment_sum hs hj,← chain_total c,← chain_total c _ J,he]

end Erdos1183.Terminal
