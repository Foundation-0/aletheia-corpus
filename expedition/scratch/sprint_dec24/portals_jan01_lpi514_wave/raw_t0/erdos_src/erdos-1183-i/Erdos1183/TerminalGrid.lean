import Erdos1183.TerminalHull
import Mathlib.Order.Preorder.Finite

/-! Constant-weight Boolean intervals of the ideal lattice.
An interval on G freely toggles the items of G over a fixed bottom I.
The row of ranks starts at weight I and advances by one e per item. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α]
variable {wt : α → ℕ} {e lo N r s z : ℕ} {I J G H : Finset α}

structure Flat (wt : α → ℕ) (e : ℕ) (G : Finset α) : Prop where
  equal : ∀ x ∈ G, wt x = e
  anti : ∀ ⦃x y : α⦄, x ∈ G → y ∈ G → x ≤ y → x = y

structure Cube (wt : α → ℕ) (e : ℕ) (I G : Finset α) : Prop where
  bottom : IsIdeal I
  disj : Disjoint I G
  base : ∀ ⦃x y : α⦄, x < y → y ∈ G → x ∈ I
  equal : ∀ x ∈ G, wt x = e

omit [DecidableEq α] in
theorem Cube.flat (h : Cube wt e I G) : Flat wt e G := by
  refine ⟨h.equal, ?_⟩
  intro x y hx hy hle
  by_contra hn
  exact disjoint_left.mp h.disj (h.base (lt_of_le_of_ne hle hn) hy) hx

omit [DecidableEq α] in
theorem Flat.sub {F : Finset α} (h : Flat wt e G) (hF : F ⊆ G) : Flat wt e F :=
  ⟨fun x hx => h.equal x (hF hx), fun _ _ hx hy => h.anti (hF hx) (hF hy)⟩

theorem Cube.ideal (h : Cube wt e I G) (hI : I ⊆ J) (hJ : J ⊆ I ∪ G) :
    IsIdeal J := by
  intro x y hxy hy
  rcases mem_union.mp (hJ hy) with hyI | hyG
  · exact hI (h.bottom hxy hyI)
  · rcases hxy.eq_or_lt with h | hlt
    · exact h.symm ▸ hy
    · exact hI (h.base hlt hyG)

theorem Cube.top (h : Cube wt e I G) : IsIdeal (I ∪ G) :=
  h.ideal subset_union_left (Subset.refl _)

theorem Cube.maximal (h : Cube wt e I G) {x y : α} (hx : x ∈ G)
    (hy : y ∈ I ∪ G) (hxy : x ≤ y) : x = y := by
  rcases mem_union.mp hy with h' | h'
  · exact (disjoint_left.mp h.disj (h.bottom hxy h') hx).elim
  · exact h.flat.anti hx h' hxy

omit [PartialOrder α] in
theorem add_weight (wt : α → ℕ) (hd : Disjoint I G) (h : ∀ x ∈ G, wt x = e) :
    weight wt (I ∪ G) = weight wt I + G.card * e := by
  rw [weight, sum_union hd]
  have he : ∑ x ∈ G, wt x = ∑ _x ∈ G, e := sum_congr rfl h
  rw [he, sum_const, Nat.nsmul_eq_mul]
  rfl

theorem Cube.top_weight (h : Cube wt e I G) :
    weight wt (I ∪ G) = weight wt I + G.card * e :=
  add_weight wt h.disj h.equal

/-- All sufficiently large cubes of this free weight have their starts
and ends on one grid of N + 1 points. -/
def Grid (wt : α → ℕ) (e r lo N : ℕ) : Prop :=
  ∀ ⦃I G⦄, Cube wt e I G → r ≤ G.card →
    ∃ j : ℕ, weight wt I = lo + j * e ∧ j + G.card ≤ N

variable [Fintype α]

noncomputable def predSet (G : Finset α) : Finset α :=
  univ.filter fun x => ∃ y ∈ G, x < y

omit [DecidableEq α] in
@[simp] theorem mem_predSet {x : α} : x ∈ predSet G ↔ ∃ y ∈ G, x < y := by
  simp [predSet]

omit [DecidableEq α] in
theorem Flat.pred_cube (h : Flat wt e G) : Cube wt e (predSet G) G := by
  refine ⟨?_, ?_, ?_, h.equal⟩
  · intro x y hxy hy
    obtain ⟨z,hz,hyz⟩ := mem_predSet.mp hy
    exact mem_predSet.mpr ⟨z,hz,hxy.trans_lt hyz⟩
  · apply disjoint_left.mpr
    intro x hx hxG
    obtain ⟨z,hz,hxz⟩ := mem_predSet.mp hx
    exact hxz.ne (h.anti hxG hz hxz.le)
  · intro x y hxy hy
    exact mem_predSet.mpr ⟨y,hy,hxy⟩

omit [DecidableEq α] in
theorem Grid.flat_bound (g : Grid wt e r lo N) (hr : r ≤ N) (h : Flat wt e G) :
    G.card ≤ N := by
  by_cases hlong : r ≤ G.card
  · obtain ⟨_,_,hi⟩ := g h.pred_cube hlong
    omega
  · omega

noncomputable def low (S : Finset α) := S.filter fun a => Minimal (· ∈ S) a
noncomputable def high (S : Finset α) := S.filter fun a => Maximal (· ∈ S) a

omit [Fintype α] [DecidableEq α] in
@[simp] theorem mem_low {x : α} : x ∈ low G ↔ Minimal (· ∈ G) x := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · exact fun h => mem_filter.mpr ⟨h.1,h⟩

omit [Fintype α] [DecidableEq α] in
@[simp] theorem mem_high {x : α} : x ∈ high G ↔ Maximal (· ∈ G) x := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · exact fun h => mem_filter.mpr ⟨h.1,h⟩

omit [Fintype α] [DecidableEq α] in
theorem low_flat (he : ∀ x ∈ G, wt x = e) : Flat wt e (low G) := by
  refine ⟨fun x hx => he x (mem_low.mp hx).1, ?_⟩
  intro x y hx hy hxy
  exact le_antisymm hxy ((mem_low.mp hy).2 (mem_low.mp hx).1 hxy)

omit [Fintype α] [DecidableEq α] in
theorem high_flat (he : ∀ x ∈ G, wt x = e) : Flat wt e (high G) := by
  refine ⟨fun x hx => he x (mem_high.mp hx).1, ?_⟩
  intro x y hx hy hxy
  exact le_antisymm hxy ((mem_high.mp hx).2 (mem_high.mp hy).1 hxy)

omit [Fintype α] in
theorem Flat.endpoints (hg : Flat wt e G) (hh : Flat wt e H) :
    low (G ∪ H) ∪ high (G ∪ H) = G ∪ H ∧
    G ∩ H ⊆ low (G ∪ H) ∩ high (G ∪ H) := by
  constructor
  · apply Subset.antisymm
    · intro x hx
      rcases mem_union.mp hx with h | h
      · exact (mem_low.mp h).1
      · exact (mem_high.mp h).1
    intro x hx
    by_cases h : x ∈ high (G ∪ H)
    · exact mem_union.mpr (Or.inr h)
    apply mem_union.mpr
    left
    refine mem_low.mpr ⟨hx,?_⟩
    intro a ha hax
    by_contra hn
    apply h
    refine mem_high.mpr ⟨hx,?_⟩
    intro b hb hxb
    have hab := hax.trans hxb
    rcases mem_union.mp hx with hxG | hxH
    · rcases mem_union.mp ha with haG | haH
      · exact (hn (hg.anti haG hxG hax).ge).elim
      rcases mem_union.mp hb with hbG | hbH
      · exact (hg.anti hxG hbG hxb).ge
      · exact (hh.anti haH hbH hab).ge.trans hax
    · rcases mem_union.mp ha with haG | haH
      · rcases mem_union.mp hb with hbG | hbH
        · exact (hg.anti haG hbG hab).ge.trans hax
        · exact (hh.anti hxH hbH hxb).ge
      · exact (hn (hh.anti haH hxH hax).ge).elim
  · intro x hx
    obtain ⟨hxG,hxH⟩ := mem_inter.mp hx
    have hx' : x ∈ G ∪ H := mem_union.mpr (Or.inl hxG)
    apply mem_inter.mpr
    constructor
    · refine mem_low.mpr ⟨hx',?_⟩
      intro a ha hax
      rcases mem_union.mp ha with haG | haH
      · exact (hg.anti haG hxG hax).ge
      · exact (hh.anti haH hxH hax).ge
    · refine mem_high.mpr ⟨hx',?_⟩
      intro b hb hxb
      rcases mem_union.mp hb with hbG | hbH
      · exact (hg.anti hxG hbG hxb).ge
      · exact (hh.anti hxH hbH hxb).ge

theorem low_pred_cover (S : Finset α) :
    predSet (low S) ∪ (low S \ high S) ⊆ predSet (high S) := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · obtain ⟨y,hy,hxy⟩ := mem_predSet.mp h
    obtain ⟨z, hyz, hz⟩ := S.exists_le_maximal (mem_low.mp hy).1
    exact mem_predSet.mpr ⟨z, mem_high.mpr hz, hxy.trans_le hyz⟩
  · obtain ⟨hxL,hxH⟩ := mem_sdiff.mp h
    obtain ⟨z, hxz, hz⟩ := S.exists_le_maximal (mem_low.mp hxL).1
    have hz' := mem_high.mpr hz
    exact mem_predSet.mpr ⟨z, hz', lt_of_le_of_ne hxz fun e => hxH (e.symm ▸ hz')⟩

/-- For two large free sets, their total number of different items is bounded
by the number of gaps of the one common grid. -/
theorem Grid.pair_bound (g : Grid wt e r lo N) (he : 0 < e)
    (hg : Flat wt e G) (hh : Flat wt e H)
    (hs : r ≤ G.card) (hlarge : r + N ≤ G.card + H.card) :
    (G ∪ H).card ≤ N := by
  let S := G ∪ H
  have hS : ∀ x ∈ S, wt x = e := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact hg.equal _ h
    · exact hh.equal _ h
  have hL := low_flat hS
  have hH := high_flat hS
  have hr : r ≤ N := by
    obtain ⟨_,_,k⟩ := g hg.pred_cube hs
    omega
  have lN := g.flat_bound hr hL
  have hN := g.flat_bound hr hH
  obtain ⟨hlh,hgh⟩ := hg.endpoints hh
  change low S ∪ high S = S at hlh
  have hgh' : (G ∩ H).card ≤ (low S ∩ high S).card := card_le_card hgh
  have h' := card_union_add_card_inter (low S) (high S)
  rw [hlh] at h'
  have h'' := card_union_add_card_inter G H
  change S.card + _ = _ at h''
  have lr : r ≤ (low S).card := by omega
  have hr' : r ≤ (high S).card := by omega
  obtain ⟨a,ha,-⟩ := g hL.pred_cube lr
  obtain ⟨b,hb,hb'⟩ := g hH.pred_cube hr'
  have hD : Disjoint (predSet (low S)) (low S \ high S) :=
    hL.pred_cube.disj.mono_right sdiff_subset
  have hwt := weight_mono wt (low_pred_cover S)
  rw [add_weight _ hD (e := e) (fun _ h => hS _ (mem_low.mp (mem_sdiff.mp h).1).1),
      ha, hb] at hwt
  have hd : (low S \ high S).card ≤ b := by
    exact Nat.le_of_mul_le_mul_right (by omega) he
  have hcount := card_sdiff_add_card_inter (low S) (high S)
  change S.card ≤ N
  omega

/-- A set lying anywhere in an interval with at least s free items. -/
def Covered (wt : α → ℕ) (e s : ℕ) (J : Finset α) : Prop :=
  ∃ I G, Cube wt e I G ∧ s ≤ G.card ∧ I ⊆ J ∧ J ⊆ I ∪ G

omit [Fintype α] in
theorem Covered.ideal (h : Covered wt e s J) : IsIdeal J := by
  obtain ⟨_,_,hc,_,hi,hj⟩ := h
  exact hc.ideal hi hj

omit [Fintype α] in
theorem Cube.bottom_covered (h : Cube wt e I G) (hs : s ≤ G.card) : Covered wt e s I :=
  ⟨I,G,h,hs,Subset.refl _,subset_union_left⟩

omit [Fintype α] in
theorem Cube.top_covered (h : Cube wt e I G) (hs : s ≤ G.card) :
    Covered wt e s (I ∪ G) :=
  ⟨I,G,h,hs,subset_union_left,Subset.refl _⟩

noncomputable def neighbors (G : Finset α) (x : α) : Finset α :=
  G.filter fun y => y ≤ x ∨ x ≤ y

omit [Fintype α] [DecidableEq α] in
@[simp] theorem mem_neighbors {x y : α} :
    y ∈ neighbors G x ↔ y ∈ G ∧ (y ≤ x ∨ x ≤ y) := mem_filter

theorem Grid.neighbor_bound (g : Grid wt e r lo N) (he : 0 < e)
    (hgap : N ≤ s + z) (hr : r + z ≤ s) (hc : Cube wt e I G)
    (hs : s ≤ G.card) {x : α}
    (hx : x ∈ hull (Covered wt e s) \ core (Covered wt e s))
    (hng : x ∉ G) : (neighbors G x).card ≤ z := by
  have hsmall : ∀ {H}, Flat wt e H → s ≤ H.card → G.card + H.card ≤ N + (G ∩ H).card := by
    intro H hH hsH
    have hh := g.pair_bound he hc.flat hH (by omega) (by omega)
    have := card_union_add_card_inter G H
    omega
  have hbound : ∀ {H}, Flat wt e H → s ≤ H.card → neighbors G x ⊆ G \ H →
      (neighbors G x).card ≤ z := by
    intro H hH hsH hsub
    have h := hsmall hH hsH
    have h' := card_sdiff_add_card_inter G H
    have := card_le_card hsub
    omega
  by_cases hxi : x ∈ I
  · have hx' : ¬∀ J, Covered wt e s J → x ∈ J := fun h => (mem_sdiff.mp hx).2 (mem_core.mpr h)
    push Not at hx'
    obtain ⟨V, ⟨K,H,h',hs',lo',_⟩, hV⟩ := hx'
    apply hbound h'.flat hs'
    intro y hy
    obtain ⟨hyG,hcmp⟩ := mem_neighbors.mp hy
    refine mem_sdiff.mpr ⟨hyG, ?_⟩
    intro hyH
    rcases hcmp with h | h
    · exact disjoint_left.mp hc.disj (hc.bottom h hxi) hyG
    · exact hV (lo' (h'.base (lt_of_le_of_ne h (fun e => hng (e.symm ▸ hyG))) hyH))
  · obtain ⟨V,⟨K,H,h',hs',_,hi'⟩, hV⟩ := mem_hull.mp (mem_sdiff.mp hx).1
    apply hbound h'.flat hs'
    intro y hy
    obtain ⟨hyG,hcmp⟩ := mem_neighbors.mp hy
    refine mem_sdiff.mpr ⟨hyG, ?_⟩
    intro hyH
    rcases hcmp with h | h
    · exact hng (h'.maximal hyH (hi' hV) h ▸ hyG)
    · exact hxi (hc.base (lt_of_le_of_ne h (fun e => hng (e.symm ▸ hyG))) hyG)

/-- Free items incomparable with every item whose status was changed. -/
noncomputable def keep (G P : Finset α) : Finset α :=
  G \ P.biUnion (neighbors G)

omit [Fintype α] in
theorem keep_subset {P : Finset α} : keep G P ⊆ G := sdiff_subset

omit [Fintype α] in
theorem keep_avoid {P : Finset α} {x y : α} (hx : x ∈ P) (hy : y ∈ keep G P) :
    ¬ (y ≤ x ∨ x ≤ y) := by
  obtain ⟨hyG, hn⟩ := mem_sdiff.mp hy
  exact fun h => hn (mem_biUnion.mpr ⟨x,hx,mem_neighbors.mpr ⟨hyG,h⟩⟩)

omit [Fintype α] in
theorem keep_card {P : Finset α} (hz : ∀ x ∈ P, (neighbors G x).card ≤ z) :
    G.card ≤ (keep G P).card + P.card * z := by
  let U := P.biUnion (neighbors G)
  have h : (G ∩ U).card ≤ P.card * z := by
    calc
      (G ∩ U).card ≤ U.card := card_le_card inter_subset_right
      _ ≤ ∑ x ∈ P, (neighbors G x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ P, z := sum_le_sum hz
      _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]
  change G.card ≤ (G \ U).card + P.card * z
  have := card_sdiff_add_card_inter G U
  omega

omit [Fintype α] in
theorem Cube.lower (h : Cube wt e I G) (hj : IsIdeal J) (hji : J ⊆ I) :
    Cube wt e J (keep G (I \ J)) := by
  refine ⟨hj, (h.disj.mono_left hji).mono_right keep_subset, ?_,
    fun x hx => h.equal x (keep_subset hx)⟩
  intro x y hxy hy
  have hxi := h.base hxy (keep_subset hy)
  by_contra hx
  exact keep_avoid (mem_sdiff.mpr ⟨hxi,hx⟩) hy (Or.inr hxy.le)

omit [Fintype α] in
theorem Cube.raise (h : Cube wt e I G) (hj : IsIdeal J) (hij : I ∪ G ⊆ J) :
    let K := keep G (J \ (I ∪ G))
    Cube wt e (J \ K) K ∧ (J \ K) ∪ K = J := by
  let K := keep G (J \ (I ∪ G))
  have hk : K ⊆ G := keep_subset
  have hkj : K ⊆ J := hk.trans (subset_union_right.trans hij)
  refine ⟨⟨?_, disjoint_sdiff.symm, ?_, fun x hx => h.equal x (hk hx)⟩,
    sdiff_union_of_subset hkj⟩
  · intro x y hxy hy
    obtain ⟨hyj,hyn⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨hj hxy hyj,?_⟩
    intro hx
    by_cases hyu : y ∈ I ∪ G
    · exact hyn (h.maximal (hk hx) hyu hxy ▸ hx)
    · exact keep_avoid (mem_sdiff.mpr ⟨hyj,hyu⟩) hx (Or.inl hxy)
  · intro x y hxy hy
    exact mem_sdiff.mpr ⟨hj hxy.le (hkj hy),
      fun hx => disjoint_left.mp h.disj (h.base hxy (hk hy)) (hk hx)⟩

end Erdos1183.Terminal
