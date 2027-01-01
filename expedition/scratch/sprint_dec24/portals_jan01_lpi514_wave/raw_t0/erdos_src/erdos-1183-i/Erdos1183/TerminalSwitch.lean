import Erdos1183.TerminalFrame

/-! A changing status outside the light block gives two rows whose
relative displacement is fixed over all light projections witnessing
the change. No choice of a near-Boolean interval is made per trace. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {G I J Y Z : Finset α} {x y : α} {wt : α → ℕ} {e a r : ℕ} {S : Finset ℕ}

def CanSwitch (Y Z : Finset α) (x : α) : Prop :=
  ∃ I J, IsIdeal I ∧ IsIdeal J ∧ Y ∩ I = Z ∧ Y ∩ J = Z ∧ x ∈ I ∧ x ∉ J

noncomputable def before (x : α) (I : Finset α) : Finset α :=
  (I.filter fun y => ¬ x ≤ y) ∪ predSet {x}

@[simp] theorem mem_before : y ∈ before x I ↔ (y ∈ I ∧ ¬x ≤ y) ∨ y < x := by
  simp [before]

theorem before_ideal (hi : IsIdeal I) (x : α) : IsIdeal (before x I) := by
  intro y z h hz
  apply mem_before.mpr
  rcases mem_before.mp hz with h1 | h1
  · exact Or.inl ⟨hi h h1.1,fun hx => h1.2 (hx.trans h)⟩
  · exact Or.inr (h.trans_lt h1)

theorem before_absent (I : Finset α) (x : α) : x ∉ before x I := by simp

theorem before_add (hi : IsIdeal I) (x : α) : IsIdeal (insert x (before x I)) := by
  intro y z h hz
  rcases mem_insert.mp hz with rfl | hm
  · rcases h.eq_or_lt with heq | hlt
    · exact mem_insert.mpr (Or.inl heq)
    · exact mem_insert_of_mem (mem_before.mpr (Or.inr hlt))
  · exact mem_insert_of_mem (before_ideal hi _ h hm)

theorem CanSwitch.uniform (h : CanSwitch Y Z x) (I : Finset α) (hd : Disjoint I Y) :
    before x (I ∪ Z) = (before x I \ Y) ∪ Z := by
  obtain ⟨U,V,hu,hv,he,hf,hx,hx'⟩ := h
  ext y
  simp only [mem_before,mem_union,mem_sdiff]
  by_cases hy : y ∈ Y
  · have hl : y < x → y ∈ Z :=
      fun hlt => he ▸ mem_inter.mpr ⟨hy,hu hlt.le hx⟩
    have hn : y ∈ Z → ¬ x ≤ y :=
      fun hm hxy => hx' (hv hxy (mem_inter.mp (hf.symm ▸ hm : y ∈ Y ∩ V)).2)
    have hno : y ∉ I := fun hi => disjoint_left.mp hd hi hy
    tauto
  · have hn : y ∉ Z := fun hm => hy (mem_inter.mp (he.symm ▸ hm : y ∈ Y ∩ U)).1
    tauto

theorem Cube.switch (hc : Cube wt e I G) (x : α) :
    Cube wt e (before x I) (G \ neighbors G x) ∧
      Cube wt e (insert x (before x I)) (G \ neighbors G x) := by
  have hn : ∀ y ∈ G \ neighbors G x, ¬ (y ≤ x ∨ x ≤ y) := by
    intro y hy h
    exact (mem_sdiff.mp hy).2 (mem_neighbors.mpr ⟨(mem_sdiff.mp hy).1,h⟩)
  have hd : Disjoint (before x I) (G \ neighbors G x) := by
    apply disjoint_left.mpr
    intro y hy hm
    rcases mem_before.mp hy with h | h
    · exact disjoint_left.mp hc.disj h.1 (mem_sdiff.mp hm).1
    · exact hn _ hm (Or.inl h.le)
  have hdx : Disjoint (insert x (before x I)) (G \ neighbors G x) :=
    disjoint_insert_left.mpr ⟨fun h => hn _ h (Or.inl le_rfl),hd⟩
  have hbase : ∀ ⦃y z⦄, y < z → z ∈ G \ neighbors G x → y ∈ before x I := by
    intro y z h hz
    exact mem_before.mpr (Or.inl ⟨hc.base h (mem_sdiff.mp hz).1,
      fun hxy => hn _ hz (Or.inr (hxy.trans h.le))⟩)
  have he : ∀ y ∈ G \ neighbors G x, wt y = e :=
    fun _ hy => hc.equal _ (mem_sdiff.mp hy).1
  exact ⟨⟨before_ideal hc.bottom _,hd,hbase,he⟩,
    ⟨before_add hc.bottom _,hdx,fun _ _ h hz => mem_insert_of_mem (hbase h hz),he⟩⟩

omit [Fintype α] in
theorem Cube.row_shift (h : Cube wt e I G) (hs : ∀ U, IsIdeal U → a+weight wt U ∈ S)
    (hr : r ≤ G.card) : row (a+weight wt I) e r ⊆ S := by
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_row.mp hz
  obtain ⟨U,-,-,hu,he⟩ := h.site (mem_row.mpr ⟨j,hj.trans hr,rfl⟩)
  rw [Nat.add_assoc,← he]
  exact hs _ hu

theorem Flat.switch_rows (hg : Flat wt e G) (hy : ConvexPart Y) (ha : Apart G Y)
    (hs : ∀ U, IsIdeal U → a+weight wt U ∈ S) (x : α)
    (hr : r+(neighbors G x).card ≤ G.card) :
    ∃ b, ∀ Z ∈ Tree.traces Y, CanSwitch Y Z x →
      row (b+weight wt Z) e r ⊆ S ∧ row (b+weight wt Z+wt x) e r ⊆ S := by
  let I := fixedBottom (G ∪ Y)
  let H := before x I \ Y
  refine ⟨a+weight wt H,?_⟩
  intro Z hz hswitch
  have hh : r ≤ (G \ neighbors G x).card := by
    have := card_sdiff_add_card_eq_card (show neighbors G x ⊆ G from filter_subset _ _)
    omega
  obtain ⟨h1,h2⟩ := (hg.variable_cube hy ha hz).switch x
  have hrow1 := h1.row_shift hs hh
  have hrow2 := h2.row_shift hs hh
  have hdis : Disjoint H Z := sdiff_disjoint.mono_right (Tree.mem_traces.mp hz).1
  have heq : weight wt (before x (I ∪ Z)) = weight wt H + weight wt Z := by
    have hI : Disjoint I Y := sdiff_disjoint.mono_right subset_union_right
    rw [hswitch.uniform I hI,weight,sum_union hdis]
    rfl
  have heq' : weight wt (insert x (before x (I ∪ Z))) = wt x + weight wt (before x (I ∪ Z)) :=
    sum_insert (before_absent _ _)
  change row (a+weight wt (before x (I ∪ Z))) e r ⊆ S at hrow1
  change row (a+weight wt (insert x (before x (I ∪ Z)))) e r ⊆ S at hrow2
  rw [heq,← Nat.add_assoc] at hrow1
  rw [heq',heq,Nat.add_comm (wt x),← Nat.add_assoc,← Nat.add_assoc] at hrow2
  exact ⟨hrow1,hrow2⟩

end Erdos1183.Terminal
