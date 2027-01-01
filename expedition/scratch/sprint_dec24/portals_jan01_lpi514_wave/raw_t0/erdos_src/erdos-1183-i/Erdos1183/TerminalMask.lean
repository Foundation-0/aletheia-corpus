import Erdos1183.TerminalSelection

/-! Choose a common threshold shift by averaging. At least half the
family survives a sparse ambiguity-mask cutoff. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {d b v : ℕ} {W : Finset ι} {F : Finset α}

def binomSum (d v : ℕ) : ℕ := ∑ i ∈ range (v+1), d.choose i

omit [DecidableEq α] in
theorem record_ball {E : Finset (Finset ι)} (hd : W.card ≤ d)
    (hs : ∀ U ∈ E, U ⊆ W) (hv : ∀ U ∈ E, U.card ≤ v) :
    E.card ≤ binomSum d v := by
  let B := fun i => powersetCard i W
  have he : E ⊆ (range (v+1)).biUnion B := by
    intro U hu
    exact mem_biUnion.mpr ⟨U.card,mem_range.mpr (Nat.lt_succ_of_le (hv _ hu)),
      mem_powersetCard.mpr ⟨hs _ hu,rfl⟩⟩
  exact (card_le_card he).trans (card_biUnion_le.trans (sum_le_sum fun i _ =>
    (card_powersetCard _ _).le.trans (Nat.choose_le_choose i hd)))

omit [DecidableEq α] in
theorem shatter_ball {E : Finset (Finset ι)} (hd : W.card ≤ d)
    (hs : ∀ U ∈ E, U ⊆ W) (hv : ∀ U, E.Shatters U → U.card ≤ v) :
    E.card ≤ binomSum d v := by
  refine (card_le_card_shatterer E).trans (record_ball hd ?_ (fun _ h => hv _ (mem_shatterer.mp h)))
  intro U hu
  obtain ⟨T,ht,hsub⟩ := (mem_shatterer.mp hu).exists_superset
  exact hsub.trans (hs _ ht)

theorem named_branch (f : α → ι) (hn : F.Nonempty) (hv : (F.image f).card ≤ v) :
    ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ v*G.card ∧ ∀ x ∈ G, ∀ y ∈ G, f x = f y := by
  let B := fun i => F.filter (fun x => f x = i)
  obtain ⟨i,_,hm,hcard⟩ := large_branch F (F.image f) B hn
    (fun x hx => ⟨f x,mem_image_of_mem f hx,mem_filter.mpr ⟨hx,rfl⟩⟩)
  exact ⟨B i,filter_subset _ _,hm,hcard.trans (Nat.mul_le_mul_right _ hv),
    fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩

theorem half_small {f : α → ℕ} (hn : F.Nonempty) (hb : 0 < b)
    (h : b*(∑ x ∈ F, f x) ≤ F.card*d) :
    ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ 2*G.card ∧ ∀ x ∈ G, f x ≤ 2*d/b := by
  let G := F.filter fun x => f x ≤ 2*d/b
  have hg : G ⊆ F := filter_subset _ _
  have hsize : F.card ≤ 2*G.card := by
    by_contra! hsmall
    have ht := card_sdiff_add_card_eq_card hg
    have hsum : (F \ G).card*(2*d/b+1) ≤ ∑ x ∈ F, f x := by
      calc
        _ = ∑ _x ∈ F \ G, (2*d/b+1) := by rw [sum_const,Nat.nsmul_eq_mul]
        _ ≤ ∑ x ∈ F \ G, f x := by
          apply sum_le_sum
          intro x hx
          have ⟨hm,hnm⟩ := mem_sdiff.mp hx
          exact Nat.lt_of_not_ge fun hle => hnm (mem_filter.mpr ⟨hm,hle⟩)
        _ ≤ ∑ x ∈ F, f x := sum_le_sum_of_subset sdiff_subset
    have ht' : 2*d < b*(2*d/b+1) := by
      rw [Nat.mul_comm b]
      exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
    have hbad : F.card*d < F.card*d := by
      calc
        F.card*d ≤ ((F \ G).card*2)*d := Nat.mul_le_mul_right _ (by omega)
        _ = (F \ G).card*(2*d) := Nat.mul_assoc _ _ _
        _ < (F \ G).card*(b*(2*d/b+1)) := Nat.mul_lt_mul_of_pos_left ht' (by omega)
        _ = b*((F \ G).card*(2*d/b+1)) := Nat.mul_left_comm _ _ _
        _ ≤ F.card*d := (Nat.mul_le_mul_left _ hsum).trans h
    exact (lt_irrefl _ hbad).elim
  have hp := card_pos.mpr hn
  exact ⟨G,hg,card_pos.mp (by omega),hsize,fun _ hx => (mem_filter.mp hx).2⟩

theorem mask_select (M : ℕ → α → Finset ι) (hn : F.Nonempty) (hd : W.card ≤ d) (hb : 0 < b)
    (hs : ∀ j < b, ∀ x ∈ F, M j x ⊆ W)
    (hp : ∀ x ∈ F, ∀ i < b, ∀ j < b, i ≠ j → Disjoint (M i x) (M j x)) :
    ∃ j < b, ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ 2*binomSum d (2*d/b)*G.card ∧
      ∀ x ∈ G, ∀ y ∈ G, M j x = M j y := by
  let f := fun j => ∑ x ∈ F, (M j x).card
  have hsum : weight f (range b) ≤ F.card*d := by
    unfold weight f
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ F, d := by
        apply sum_le_sum
        intro x hx
        have hdis : (↑(range b) : Set ℕ).PairwiseDisjoint (fun j => M j x) :=
          fun _ hi _ hj => hp _ hx _ (mem_range.mp hi) _ (mem_range.mp hj)
        have hsub : (range b).biUnion (fun j => M j x) ⊆ W := by
          intro z hz
          obtain ⟨j,hj,hm⟩ := mem_biUnion.mp hz
          exact hs _ (mem_range.mp hj) _ hx hm
        exact (card_biUnion hdis).ge.trans ((card_le_card hsub).trans hd)
      _ = F.card*d := by rw [sum_const,Nat.nsmul_eq_mul]
  obtain ⟨Z,hz,hcard,hz'⟩ := cheap_block f hb (k := 1)
    (show b*1 ≤ (range b).card by simp)
  obtain ⟨j,hj⟩ := card_eq_one.mp hcard
  subst Z
  have hlt := mem_range.mp (hz (mem_singleton_self j))
  have hav : b*(∑ x ∈ F, (M j x).card) ≤ F.card*d := by
    simpa [weight,f] using hz'.trans hsum
  obtain ⟨G,hg,hgn,hgl,hg'⟩ := half_small hn hb hav
  have hcnt : (G.image (M j)).card ≤ binomSum d (2*d/b) := by
    apply record_ball hd
    · intro U hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact hs _ hlt _ (hg hx)
    · intro U hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact hg' _ hx
  obtain ⟨H,hh,hhn,hhl,he⟩ := named_branch _ hgn hcnt
  exact ⟨j,hlt,H,hh.trans hg,hhn,by rw [Nat.mul_assoc]; exact hgl.trans (Nat.mul_le_mul_left _ hhl),he⟩

end Erdos1183.Terminal
