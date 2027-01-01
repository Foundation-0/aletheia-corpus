import Erdos1183.TerminalIncrement

/-! Width and same-rank multiplicity from a modular valuation.
The cardinal bound on β is needed only through its number of bits D. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α β : Type*} [PartialOrder α] [DecidableEq α] [Fintype α] [AddCommGroup β]
variable {wt : α → ℕ} {a w R D K t : ℕ} {c : α → Fin w}
variable {tag : ℕ → β} {vec : ℕ → Fin R → ℚ} {S : Finset ℕ} {I J : Finset α}

theorem Modular.same_rank (ht : Modular S tag vec)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hw : ∀ x, 0 < wt x) (hc : ChainCover c)
    (hi : IsIdeal I) (hj : IsIdeal J) (hr : weight wt I = weight wt J)
    (he : chainCode c (increment wt a tag) I = chainCode c (increment wt a tag) J) :
    I = J := by
  have hm := hi.inter hj
  have hu := hi.union hj
  have htag := ht.values.chain_eq hs hm hi (hc.meet_code hi hj he)
  have hwgt : weight wt (I ∪ J) + weight wt (I ∩ J) =
      weight wt I + weight wt J := sum_union_inter
  have hx := hs _ hm
  have hy := hs _ hi
  have hz := hs _ hu
  have hsum : a+weight wt (I ∩ J) + (a+weight wt (I ∪ J)) =
      a+weight wt I + (a+weight wt I) := by omega
  have hboth := ht.values.sum hx hy hy hz hsum
  have hxt : tag (a+weight wt (I ∩ J)) = tag (a+weight wt (I ∪ J)) := by
    rw [htag] at hboth ⊢
    exact (add_left_cancel hboth).symm
  have hrank := ht.repeat_eq hx hy hz hsum htag hxt
  apply Subset.antisymm
  · intro x hx
    by_contra hn
    have := weight_strict wt hw (inter_subset_left (s₂ := J))
      ⟨x,hx,fun h => hn (mem_inter.mp h).2⟩
    omega
  · intro x hx
    by_contra hn
    have := weight_strict wt hw (inter_subset_right (s₁ := I))
      ⟨x,hx,fun h => hn (mem_inter.mp h).1⟩
    omega

noncomputable def rankFamily (wt : α → ℕ) (t : ℕ) :=
  (ideals α).filter fun I => weight wt I = t

theorem Modular.rank_card [Fintype β] (ht : Modular S tag vec)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hw : ∀ x, 0 < wt x) (hwidth : WidthLE α w) (hD : Fintype.card β ≤ 2^D) (t : ℕ) :
    (rankFamily wt t).card ≤ 2^(D*w) := by
  obtain ⟨c,hc⟩ := hwidth.chain_cover
  let f := chainCode c (increment wt a tag)
  have hle : (rankFamily wt t).card ≤ (univ : Finset (Fin w → β)).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    intro I hi J hj he
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact ht.same_rank hs hw hc (mem_ideals.mp hi) (mem_ideals.mp hj)
      (hi'.trans hj'.symm) he
  rw [card_univ,Fintype.card_fun,Fintype.card_fin] at hle
  rw [Nat.pow_mul]
  exact hle.trans (Nat.pow_le_pow_left hD _)

theorem Modular.width [Fintype β] (ht : Modular S tag vec)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hw : ∀ x, 0 < wt x) (hD : Fintype.card β ≤ 2^D)
    (hcap : ∀ e, 0 < e → RowBound S e K) :
    WidthLE α (bundleSize R D (K+1)) := by
  intro X ha
  by_contra! hsize
  let b := a+weight wt (predSet X)
  have hx := ha.expose hs
  have hsub : ∀ U ⊆ X, b+weight wt U ∈ S :=
    fun U hu => hx _ (binary_sums.mpr ⟨U,hu,rfl⟩)
  obtain ⟨x,-,_,hr⟩ := (ht.tests hsub hD).ap (Subset.refl X) (Nat.succ_pos _) hsize.le
  have := hcap _ (hw x) (row_shift hx hr)
  omega

theorem Modular.multiplicity [Fintype β] (ht : Modular S tag vec)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hw : ∀ x, 0 < wt x) (hD : Fintype.card β ≤ 2^D)
    (hcap : ∀ e, 0 < e → RowBound S e K) (t : ℕ) :
    (rankFamily wt t).card ≤ 2^(D*bundleSize R D (K+1)) :=
  ht.rank_card hs hw (ht.width hs hw hD hcap) hD t

end Erdos1183.Terminal
