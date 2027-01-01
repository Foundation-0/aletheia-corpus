import Ising.Shared.Foundations.Prelude

/-!
# FV-ADCS, combinatorial layer: the partition lemma (Burton–Keane combinatorics)

Notes L5a / N7, referee repair R1 (proved here). A family of pairwise *compatible*
partitions of a finite set `Y`, each with at least three classes, has at most `|Y| - 2` members.

The partitions are given by equivalence relations `r i` on the ambient type (only their
restrictions to `Y` matter), indexed by a finite set `X`:

* "at least three classes": three points of `Y`, pairwise not related;
* "compatible" (`i ≠ j`): there are a class `P = [p]` of `r i` and a class `Q = [q]` of `r j`
  such that every class of `r j` other than `Q` is contained in `P`, that is,
  `∀ y ∈ Y, ¬ r j y q → r i y p`.

The statement is free of graphs, currents and analysis.
-/

open Finset

namespace Ising3D

/-- The partition lemma, by strong induction on the size of `Y` (see
`adcs_card_le_of_compatible`). -/
theorem adcs_card_le_of_compatible_aux {α ι : Type*} (r : ι → α → α → Prop) :
    ∀ n : ℕ, ∀ (Y : Finset α) (X : Finset ι), Y.card = n → (∀ i ∈ X, Equivalence (r i)) →
      (∀ i ∈ X, ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ Y, ¬ r i a b ∧ ¬ r i a c ∧ ¬ r i b c) →
      (∀ i ∈ X, ∀ j ∈ X, i ≠ j → ∃ p ∈ Y, ∃ q ∈ Y, ∀ y ∈ Y, ¬ r j y q → r i y p) →
      X.card ≤ Y.card - 2 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Y X hn hr h3 hc
    rcases X.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simp
    have E₀ := hr i₀ hi₀
    obtain ⟨a₀, ha₀, b₀, hb₀, c₀, hc₀, hab, hac, hbc⟩ := h3 i₀ hi₀
    have : Nonempty α := ⟨a₀⟩
    -- every other relation lives in a class of `r i₀`
    have key : ∀ j, j ∈ X.erase i₀ → ∃ p ∈ Y, ∃ q ∈ Y, ∀ y ∈ Y, ¬ r j y q → r i₀ y p :=
      fun j hj ↦ hc i₀ hi₀ j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
    choose! p hpY q _hqY hpq using key
    -- the classes of `r i₀` in `Y`
    set c : α → Finset α := fun y ↦ Y.filter fun z ↦ r i₀ y z with hcdef
    have hC2 : ∀ y ∈ Y, ∀ z ∈ Y, (c y = c z ↔ r i₀ y z) := by
      intro y _ z hz
      constructor
      · intro h
        have hz' : z ∈ c z := Finset.mem_filter.2 ⟨hz, E₀.refl z⟩
        rw [← h] at hz'
        exact (Finset.mem_filter.1 hz').2
      · intro h
        ext w
        simp only [hcdef, Finset.mem_filter]
        exact and_congr_right fun _ ↦ ⟨fun h' ↦ E₀.trans (E₀.symm h) h', fun h' ↦ E₀.trans h h'⟩
    -- the relations living in one class
    have hclass : ∀ P ∈ Y.image c,
        #{j ∈ X.erase i₀ | c (p j) = P} + 1 ≤ #{y ∈ Y | c y = P} := by
      intro P hP
      obtain ⟨yP, hyP, rfl⟩ := Finset.mem_image.1 hP
      set XP := {j ∈ X.erase i₀ | c (p j) = c yP} with hXP
      set YP := {y ∈ Y | c y = c yP} with hYP
      have hYPsub : YP ⊆ Y := Finset.filter_subset _ _
      have hyPmem : yP ∈ YP := Finset.mem_filter.2 ⟨hyP, rfl⟩
      rcases XP.eq_empty_or_nonempty with hXe | -
      · rw [hXe, Finset.card_empty, zero_add]
        exact Finset.card_pos.2 ⟨yP, hyPmem⟩
      -- two points of `Y` outside the class
      have hpair : ∀ u ∈ Y, ∀ v ∈ Y, ¬ r i₀ u v → u ∈ YP → v ∈ YP → False :=
        fun u hu v hv huv hu' hv' ↦ huv ((hC2 u hu v hv).1
          ((Finset.mem_filter.1 hu').2.trans (Finset.mem_filter.1 hv').2.symm))
      have htwo : ∃ u ∈ Y, ∃ v ∈ Y, u ∉ YP ∧ v ∉ YP ∧ u ≠ v := by
        have hne : ∀ u v, ¬ r i₀ u v → u ≠ v := fun u v huv h ↦ huv (h ▸ E₀.refl u)
        by_cases ha : a₀ ∈ YP
        · exact ⟨b₀, hb₀, c₀, hc₀, fun hb ↦ hpair a₀ ha₀ b₀ hb₀ hab ha hb,
            fun hc' ↦ hpair a₀ ha₀ c₀ hc₀ hac ha hc', hne _ _ hbc⟩
        · by_cases hb : b₀ ∈ YP
          · exact ⟨a₀, ha₀, c₀, hc₀, ha, fun hc' ↦ hpair b₀ hb₀ c₀ hc₀ hbc hb hc', hne _ _ hac⟩
          · exact ⟨a₀, ha₀, b₀, hb₀, ha, hb, hne _ _ hab⟩
      obtain ⟨y₀, hy₀Y, y₁, hy₁Y, hy₀P, hy₁P, hy01⟩ := htwo
      have hcardY : #YP + 2 ≤ #Y := by
        have hsub : ({y₀, y₁} : Finset α) ⊆ Y \ YP := by
          intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hz
          · exact Finset.mem_sdiff.2 ⟨hy₀Y, hy₀P⟩
          · rw [Finset.mem_singleton.1 hz]
            exact Finset.mem_sdiff.2 ⟨hy₁Y, hy₁P⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_pair hy01] at h1
        have h2 := Finset.card_sdiff_add_card_eq_card hYPsub
        omega
      have hXPmem : ∀ j ∈ XP, j ∈ X ∧ j ∈ X.erase i₀ ∧ r i₀ yP (p j) := by
        intro j hj
        obtain ⟨hje, hjc⟩ := Finset.mem_filter.1 hj
        exact ⟨Finset.mem_of_mem_erase hje, hje,
          E₀.symm ((hC2 (p j) (hpY j hje) yP hyP).1 hjc)⟩
      -- points outside the class lie in the exceptional class of every relation living in it
      have hK2 : ∀ j ∈ XP, ∀ y ∈ Y, y ∉ YP → r j y (q j) := by
        intro j hj y hy hyP'
        obtain ⟨-, hje, hr0⟩ := hXPmem j hj
        by_contra hne
        have h1 := hpq j hje y hy hne
        exact hyP' (Finset.mem_filter.2 ⟨hy, (hC2 y hy yP hyP).2 (E₀.trans h1 (E₀.symm hr0))⟩)
      -- the retraction of `Y` onto `insert y₀ YP`
      set σ : α → α := fun y ↦ if y ∈ YP then y else y₀ with hσ
      have hσmem : ∀ y, σ y ∈ insert y₀ YP := by
        intro y
        by_cases hy : y ∈ YP
        · simp only [hσ, hy, ↓reduceIte]
          exact Finset.mem_insert_of_mem hy
        · simp only [hσ, hy, ↓reduceIte]
          exact Finset.mem_insert_self _ _
      have hσrel : ∀ j ∈ XP, ∀ y ∈ Y, r j (σ y) y := by
        intro j hj y hy
        have Ej := hr j (hXPmem j hj).1
        by_cases hyP' : y ∈ YP
        · simp only [hσ, hyP', ↓reduceIte]
          exact Ej.refl y
        · simp only [hσ, hyP', ↓reduceIte]
          exact Ej.trans (hK2 j hj y₀ hy₀Y hy₀P) (Ej.symm (hK2 j hj y hy hyP'))
      have hY'sub : insert y₀ YP ⊆ Y := Finset.insert_subset hy₀Y hYPsub
      have hcard' : #(insert y₀ YP) = #YP + 1 := Finset.card_insert_of_notMem hy₀P
      have hih := ih #(insert y₀ YP) (by omega) (insert y₀ YP) XP rfl
        (fun j hj ↦ hr j (hXPmem j hj).1)
        (by
          intro j hj
          have Ej := hr j (hXPmem j hj).1
          obtain ⟨a, ha, b, hb, d, hd, h1, h2, h3'⟩ := h3 j (hXPmem j hj).1
          refine ⟨σ a, hσmem a, σ b, hσmem b, σ d, hσmem d, ?_, ?_, ?_⟩
          · exact fun h ↦ h1 (Ej.trans (Ej.symm (hσrel j hj a ha))
              (Ej.trans h (hσrel j hj b hb)))
          · exact fun h ↦ h2 (Ej.trans (Ej.symm (hσrel j hj a ha))
              (Ej.trans h (hσrel j hj d hd)))
          · exact fun h ↦ h3' (Ej.trans (Ej.symm (hσrel j hj b hb))
              (Ej.trans h (hσrel j hj d hd))))
        (by
          intro j hj k hk hjk
          have Ej := hr j (hXPmem j hj).1
          have Ek := hr k (hXPmem k hk).1
          obtain ⟨p', hp', q', hq', hpq'⟩ := hc j (hXPmem j hj).1 k (hXPmem k hk).1 hjk
          refine ⟨σ p', hσmem p', σ q', hσmem q', fun y hy hyq ↦ ?_⟩
          have h1 : ¬ r k y q' := fun h ↦ hyq (Ek.trans h (Ek.symm (hσrel k hk q' hq')))
          exact Ej.trans (hpq' y (hY'sub hy) h1) (Ej.symm (hσrel j hj p' hp')))
      have hpos : 0 < #YP := Finset.card_pos.2 ⟨yP, hyPmem⟩
      omega
    -- count
    have hX : #X = #(X.erase i₀) + 1 := (Finset.card_erase_add_one hi₀).symm
    have hfib : #(X.erase i₀) = ∑ P ∈ Y.image c, #{j ∈ X.erase i₀ | c (p j) = P} :=
      Finset.card_eq_sum_card_fiberwise fun j hj ↦ Finset.mem_image_of_mem c (hpY j hj)
    have hYfib : #Y = ∑ P ∈ Y.image c, #{y ∈ Y | c y = P} := Finset.card_eq_sum_card_image c Y
    have hsum : ∑ P ∈ Y.image c, #{j ∈ X.erase i₀ | c (p j) = P} + #(Y.image c) ≤ #Y := by
      rw [hYfib, Finset.card_eq_sum_ones (Y.image c), ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hclass
    have hC3 : 2 < #(Y.image c) := by
      rw [Finset.two_lt_card_iff]
      refine ⟨c a₀, c b₀, c c₀, Finset.mem_image_of_mem c ha₀, Finset.mem_image_of_mem c hb₀,
        Finset.mem_image_of_mem c hc₀, ?_, ?_, ?_⟩
      · exact fun h ↦ hab ((hC2 a₀ ha₀ b₀ hb₀).1 h)
      · exact fun h ↦ hac ((hC2 a₀ ha₀ c₀ hc₀).1 h)
      · exact fun h ↦ hbc ((hC2 b₀ hb₀ c₀ hc₀).1 h)
    omega

/-- **Partition lemma** (L5a). Let `r i`, `i ∈ X`, be equivalence relations such that each has
three pairwise unrelated points in `Y`, and such that for `i ≠ j` in `X` there are `p, q ∈ Y`
with: every `y ∈ Y` outside the `r j`-class of `q` lies in the `r i`-class of `p`. Then
`|X| ≤ |Y| - 2` (natural subtraction: `X` is empty when `|Y| ≤ 2`).

Proof (referee §2, L5a): induction on `|Y|`. Fix `i₀ ∈ X`. Each `j ≠ i₀` "lives in" a class
`P` of `r i₀` (all classes of `r j` but one are inside `P`), and all of `Y \ P` lies in the
exceptional class of `r j`. Pick `y₀ ∈ Y \ P`: the restrictions to `P ∪ {y₀}` of the relations
living in `P` are again pairwise compatible with at least three classes (retract `Y` onto
`P ∪ {y₀}` by sending `Y \ P` to `y₀`: a point and its image are related for each of these
relations), and `|P| + 1 < |Y|` because `|Y \ P| ≥ 2`. By induction at most `|P| - 1` of them
live in `P`; summing over the classes `P` of `r i₀` gives
`|X| ≤ 1 + (|Y| - #classes) ≤ |Y| - 2`. -/
theorem adcs_card_le_of_compatible {α ι : Type*} (Y : Finset α) (X : Finset ι)
    (r : ι → α → α → Prop) (hr : ∀ i ∈ X, Equivalence (r i))
    (h3 : ∀ i ∈ X, ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ Y, ¬ r i a b ∧ ¬ r i a c ∧ ¬ r i b c)
    (hc : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → ∃ p ∈ Y, ∃ q ∈ Y, ∀ y ∈ Y, ¬ r j y q → r i y p) :
    X.card ≤ Y.card - 2 :=
  adcs_card_le_of_compatible_aux r Y.card Y X rfl hr h3 hc

end Ising3D
