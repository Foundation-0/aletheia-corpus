import Erdos1183.TerminalGrid

/-! Clearance along a common progression bounds how far the fixed
bottom and top of a large interval can vary. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {e lo N r s z : ℕ} {I J G H : Finset α}

omit [Fintype α] in
theorem erase_candidate (hi : IsIdeal I) (hj : IsIdeal J) (h : (I \ J).Nonempty) :
    ∃ x ∈ I \ J, IsIdeal (I.erase x) := by
  obtain ⟨x,hx⟩ := exists_maximal h
  refine ⟨x,hx.1,?_⟩
  intro a b hab hb
  obtain ⟨hne,hb⟩ := mem_erase.mp hb
  refine mem_erase.mpr ⟨?_, hi hab hb⟩
  intro he
  subst a
  have hb' : b ∉ J := fun h => (mem_sdiff.mp hx.1).2 (hj hab h)
  exact hne (le_antisymm (hx.2 (mem_sdiff.mpr ⟨hb,hb'⟩) hab) hab)

omit [Fintype α] in
theorem insert_candidate (hi : IsIdeal I) (hj : IsIdeal J) (h : (I \ J).Nonempty) :
    ∃ x ∈ I \ J, IsIdeal (insert x J) := by
  obtain ⟨x,hx⟩ := exists_minimal h
  refine ⟨x,hx.1,?_⟩
  intro a b hab hb
  rcases mem_insert.mp hb with rfl | hb
  · by_cases h : a ∈ J
    · exact mem_insert_of_mem h
    · have h' := mem_sdiff.mpr ⟨hi hab (mem_sdiff.mp hx.1).1,h⟩
      exact mem_insert.mpr (Or.inl (le_antisymm hab (hx.2 h' hab)))
  · exact mem_insert_of_mem (hj hab hb)

private theorem walk_bound {β : Type*} (P : β → Prop) (d : β → ℕ) (index : β → ℕ → Prop)
    (bound z : ℕ)
    (step : ∀ X j, P X → index X j → d X < bound → d X ≤ z →
      ∃ Y b, P Y ∧ index Y b ∧ d Y = d X + 1 ∧ b < j) :
    ∀ j X, P X → index X j → d X + j ≤ z → bound ≤ d X + j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro X px ix hx
    by_cases hd : d X < bound
    · obtain ⟨Y,b,py,iy,hy,hb⟩ := step X j px ix hd (by omega)
      have := ih b hb Y py iy (by omega)
      omega
    · omega

omit [Fintype α] in
theorem levels_keep {P : Finset α} (hs : s ≤ G.card)
    (hlevels : r + (z + 1) * z ≤ s)
    (hp : P.card ≤ z + 1) (h : ∀ x ∈ P, (neighbors G x).card ≤ z) :
    r ≤ (keep G P).card := by
  have hc := keep_card h
  have hp' := Nat.mul_le_mul_right z hp
  omega

theorem Grid.lower_cost (g : Grid wt e r lo N)
    (hw : ∀ x, 0 < wt x) (he : 0 < e) (hgap : N ≤ s + z)
    (hlevels : r + (z + 1) * z ≤ s) (hc : Cube wt e I G)
    (hs : s ≤ G.card) {j : ℕ} (hI : weight wt I = lo + j * e)
    (hj : j + G.card ≤ N) :
    (I \ core (Covered wt e s)).card ≤ j := by
  let F := Covered wt e s
  let C := core F
  have hC : IsIdeal C := core_ideal fun _ h => Covered.ideal h
  have hi : C ⊆ I := core_subset (hc.bottom_covered hs)
  have hu : I ⊆ hull F := subset_hull (hc.bottom_covered hs)
  let P := fun X => IsIdeal X ∧ C ⊆ X ∧ X ⊆ I
  let d := fun X => (I \ X).card
  let index := fun X j => weight wt X = lo + j * e
  have hj' : j ≤ z := by omega
  have hr : r + z ≤ s := by rw [Nat.succ_mul] at hlevels; omega
  suffices step : ∀ X a, P X → index X a → d X < (I \ C).card → d X ≤ z →
      ∃ Y b, P Y ∧ index Y b ∧ d Y = d X + 1 ∧ b < a by
    have h := walk_bound P d index _ z step j I
      ⟨hc.bottom,hi,Subset.refl _⟩ hI (by simpa [d] using hj')
    simpa [d] using h
  intro X a hX hAX hd hx
  have hn : (X \ C).Nonempty := by
    by_contra hn
    refine Nat.not_lt_of_ge ?_ hd
    apply card_le_card
    intro x h
    obtain ⟨hxi,hxc⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨hxi,fun hxx => hn ⟨x,mem_sdiff.mpr ⟨hxx,hxc⟩⟩⟩
  obtain ⟨x,hx',hY⟩ := erase_candidate hX.1 hC hn
  obtain ⟨hxX,hxC⟩ := mem_sdiff.mp hx'
  let Y := X.erase x
  have hYX : Y ⊆ X := erase_subset _ _
  have hYI : Y ⊆ I := hYX.trans hX.2.2
  have hCY : C ⊆ Y := subset_erase.mpr ⟨hX.2.1,hxC⟩
  have hDY : d Y = d X + 1 := by
    have hl := card_sdiff_add_card_eq_card hYI
    have hm := card_sdiff_add_card_eq_card hX.2.2
    have hc' : Y.card = X.card - 1 := card_erase_of_mem hxX
    have hp := card_pos.mpr (show X.Nonempty from ⟨x,hxX⟩)
    dsimp [d]
    omega
  have hK : r ≤ (keep G (I \ Y)).card := by
    refine levels_keep hs hlevels (show d Y ≤ z + 1 by omega) ?_
    intro y hy
    obtain ⟨hyi,hyn⟩ := mem_sdiff.mp hy
    apply g.neighbor_bound he hgap hr hc hs
    · exact mem_sdiff.mpr ⟨hu hyi, fun h => hyn (hCY h)⟩
    · exact disjoint_left.mp hc.disj hyi
  obtain ⟨b,hb,-⟩ := g (hc.lower hY hYI) hK
  refine ⟨Y,b,⟨hY,hCY,hYI⟩,hb,hDY,?_⟩
  have hlt := weight_strict wt hw hYX ⟨x,hxX,notMem_erase _ _⟩
  change weight wt X = lo + a * e at hAX
  rw [hb,hAX] at hlt
  exact Nat.lt_of_mul_lt_mul_right (by omega : b * e < a * e)

theorem Grid.upper_cost (g : Grid wt e r lo N)
    (hw : ∀ x, 0 < wt x) (he : 0 < e) (hgap : N ≤ s + z)
    (hlevels : r + (z + 1) * z ≤ s) (hc : Cube wt e I G)
    (hs : s ≤ G.card) {j : ℕ} (hI : weight wt I = lo + j * e)
    (hj : j + G.card ≤ N) :
    (hull (Covered wt e s) \ (I ∪ G)).card ≤ N - (j + G.card) := by
  let F := Covered wt e s
  let U := hull F
  let J := I ∪ G
  have hU : IsIdeal U := hull_ideal fun _ h => Covered.ideal h
  have hi : J ⊆ U := subset_hull (hc.top_covered hs)
  have hl : core F ⊆ J := core_subset (hc.top_covered hs)
  let P := fun X => IsIdeal X ∧ J ⊆ X ∧ X ⊆ U
  let d := fun X => (X \ J).card
  let index := fun X a => ∃ b, weight wt X = lo + b * e ∧ b + a = N
  let j' := N - (j + G.card)
  have hj' : j' ≤ z := by dsimp [j']; omega
  have hr : r + z ≤ s := by rw [Nat.succ_mul] at hlevels; omega
  have hx0 : index J j' := by
    refine ⟨j + G.card,?_,by dsimp [j']; omega⟩
    rw [show J = I ∪ G from rfl, hc.top_weight, hI, Nat.add_mul, Nat.add_assoc]
  suffices step : ∀ X a, P X → index X a → d X < (U \ J).card → d X ≤ z →
      ∃ Y b, P Y ∧ index Y b ∧ d Y = d X + 1 ∧ b < a by
    have h := walk_bound P d index _ z step j' J
      ⟨hc.top,Subset.refl _,hi⟩ hx0 (by simpa [d] using hj')
    simpa [d] using h
  intro X a hX hAX hd hx
  have hn : (U \ X).Nonempty := by
    by_contra hn
    refine Nat.not_lt_of_ge ?_ hd
    apply card_le_card
    intro x h
    obtain ⟨hxu,hxj⟩ := mem_sdiff.mp h
    refine mem_sdiff.mpr ⟨?_,hxj⟩
    by_contra hxx
    exact hn ⟨x,mem_sdiff.mpr ⟨hxu,hxx⟩⟩
  obtain ⟨x,hx',hY⟩ := insert_candidate hU hX.1 hn
  obtain ⟨hxU,hxX⟩ := mem_sdiff.mp hx'
  let Y := insert x X
  have hXY : X ⊆ Y := subset_insert _ _
  have hJY : J ⊆ Y := hX.2.1.trans hXY
  have hYU : Y ⊆ U := insert_subset hxU hX.2.2
  have hDY : d Y = d X + 1 := by
    have h1 := card_sdiff_add_card_eq_card hJY
    have h2 := card_sdiff_add_card_eq_card hX.2.1
    have hc' : Y.card = X.card + 1 := card_insert_of_notMem hxX
    dsimp [d]
    omega
  let K := keep G (Y \ J)
  have hK : r ≤ K.card := by
    refine levels_keep hs hlevels (show d Y ≤ z + 1 by omega) ?_
    intro y hy
    obtain ⟨hyi,hyn⟩ := mem_sdiff.mp hy
    apply g.neighbor_bound he hgap hr hc hs
    · exact mem_sdiff.mpr ⟨hYU hyi, fun h => hyn (hl h)⟩
    · exact fun h => hyn (mem_union.mpr (Or.inr h))
  obtain ⟨hc', he'⟩ := hc.raise hY hJY
  obtain ⟨b,hb,hb'⟩ := g hc' hK
  have hYw : weight wt Y = lo + (b + K.card) * e := by
    calc
      weight wt Y = weight wt ((Y \ K) ∪ K) := congrArg (weight wt) he'.symm
      _ = lo + (b + K.card) * e := by
        rw [hc'.top_weight,hb,Nat.add_mul,Nat.add_assoc]
  change b + K.card ≤ N at hb'
  refine ⟨Y,N - (b + K.card),⟨hY,hJY,hYU⟩,⟨_,hYw,by omega⟩, hDY,?_⟩
  obtain ⟨a',hax,ha'⟩ := hAX
  have hlt := weight_strict wt hw hXY ⟨x,mem_insert_self _ _,hxX⟩
  rw [hax,hYw] at hlt
  have := Nat.lt_of_mul_lt_mul_right
    (by omega : a' * e < (b + K.card) * e)
  omega

theorem Grid.mover_count (g : Grid wt e r lo N)
    (hw : ∀ x, 0 < wt x) (he : 0 < e) (hgap : N ≤ s + z)
    (hlevels : r + (z + 1) * z ≤ s) (h : Covered wt e s J) :
    (hull (Covered wt e s) \ core (Covered wt e s)).card ≤ N := by
  obtain ⟨I,G,hc,hs,-,-⟩ := h
  obtain ⟨j,hj,hj'⟩ := g hc (by omega)
  have h₁ := g.lower_cost hw he hgap hlevels hc hs hj hj'
  have h₂ := g.upper_cost hw he hgap hlevels hc hs hj hj'
  have hl := core_subset (hc.bottom_covered hs)
  have hu := subset_hull (hc.top_covered hs)
  have hfull : core (Covered wt e s) ⊆ hull (Covered wt e s) :=
    hl.trans (subset_union_left.trans hu)
  have ha := card_sdiff_add_card_eq_card hl
  have hb := card_sdiff_add_card_eq_card hu
  have hc' := card_sdiff_add_card_eq_card hfull
  have hsize := card_union_of_disjoint hc.disj
  omega

/-- If every constant-weight Boolean interval with at least r movers
lies on a single N-gap grid, the union of those with at least s movers
has at most 2^N ideals. The condition r + (z+1)z ≤ s allows the auxiliary
intervals created during the proof, with N ≤ s + z. -/
theorem Grid.family_count (g : Grid wt e r lo N)
    (hw : ∀ x, 0 < wt x) (he : 0 < e) (hgap : N ≤ s + z)
    (hlevels : r + (z + 1) * z ≤ s)
    (A : Finset (Finset α)) (ha : ∀ I ∈ A, Covered wt e s I) :
    A.card ≤ 2 ^ N := by
  by_cases hn : A.Nonempty
  · obtain ⟨J,hJ⟩ := hn
    let C := core (Covered wt e s)
    let U := hull (Covered wt e s)
    have hbound : (U \ C).card ≤ N := g.mover_count hw he hgap hlevels (ha J hJ)
    calc
      A.card ≤ (U \ C).powerset.card := by
        refine card_le_card_of_injOn (fun I => I \ C) ?_ ?_
        · intro I hi
          apply mem_powerset.mpr
          intro x h
          obtain ⟨h',h''⟩ := mem_sdiff.mp h
          exact mem_sdiff.mpr ⟨subset_hull (ha I hi) h', h''⟩
        · intro I hi K hk h
          calc
            I = I \ C ∪ C := (sdiff_union_of_subset (core_subset (ha I hi))).symm
            _ = K \ C ∪ C := congrArg (fun Z => Z ∪ C) h
            _ = K := sdiff_union_of_subset (core_subset (ha K hk))
      _ = 2 ^ (U \ C).card := card_powerset _
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hbound
  · simp [not_nonempty_iff_eq_empty.mp hn]

end Erdos1183.Terminal
