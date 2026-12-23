import Conjectures.PlagneExactOrder
import Conjectures.Erdos361OddTarget
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Int.Basic

/-!
# Freiman's `3k - 3` lemma, sparse case, from Kneser's theorem

Discharges `Erdos361OddTarget.FreimanSparseLemma` using
`PlagneExactOrder.kneserHypothesis_holds`, and hence removes the only hypothesis from the
odd-target theorem (Conjecture 9.4 of Matijasevick) in `Conjectures.Erdos361OddTarget`.

Reduce `A ⊆ [0, l]` modulo `l` to `B`, so `|B| = |A| - 1`. Put `S = B + B`, `H = stab S`,
`T = B + H`. Kneser gives `2|T| ≤ |S| + |H|`.
* If `T = S`, then `B ⊆ H`, so by the gcd condition `H` is everything and `|S| = l`.
* Otherwise take `c = b₁ + b₂` in `S \ T`. Classes in `B` have two representatives in
  `A ∪ (A + l)`, classes in the other cosets have at least one, and the coset `c + H`
  receives the integer sumset `A₁ + A₂` of the two fibres of `A`, of size at least
  `|A₁| + |A₂| - 1 ≥ 2(|H| - (|T| - |B|)) - 1`.
-/

open Finset Pointwise

namespace Erdos361OddTarget

section
variable {l : ℕ} [NeZero l]

/-- The elements of `X` whose class modulo `l` lies in `C`. -/
def lift (X : Finset ℕ) (C : Finset (ZMod l)) : Finset ℕ := X.filter (fun x => (x : ZMod l) ∈ C)

omit [NeZero l] in
lemma card_le_lift (X : Finset ℕ) (C : Finset (ZMod l))
    (h : ∀ c ∈ C, ∃ x ∈ X, (x : ZMod l) = c) : C.card ≤ (lift X C).card := by
  classical
  have : C ⊆ (lift X C).image (fun x : ℕ => (x : ZMod l)) := by
    intro c hc
    obtain ⟨x, hx, hxc⟩ := h c hc
    exact mem_image.2 ⟨x, mem_filter.2 ⟨hx, hxc ▸ hc⟩, hxc⟩
  exact (card_le_card this).trans card_image_le

omit [NeZero l] in
lemma card_lift_union (X : Finset ℕ) {C D : Finset (ZMod l)} (h : Disjoint C D) :
    (lift X (C ∪ D)).card = (lift X C).card + (lift X D).card := by
  classical
  unfold lift
  rw [← card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_filter, mem_union]; tauto
  · rw [disjoint_left] at h ⊢
    intro x hx hy
    exact h (mem_filter.1 hx).2 (mem_filter.1 hy).2

/-- A subgroup of `ZMod l` containing the classes of a set of naturals with gcd one is
everything. -/
lemma subgroup_eq_univ (A : Finset ℕ) (hg : ∀ d : ℕ, (∀ a ∈ A, d ∣ a) → d = 1)
    {H : Finset (ZMod l)} (hH : PlagneExactOrder.IsFinSub H)
    (hA : ∀ a ∈ A, (a : ZMod l) ∈ H) : ∀ x : ZMod l, x ∈ H := by
  classical
  have hmul : ∀ (n : ℕ) (x : ZMod l), x ∈ H → n • x ∈ H := by
    intro n x hx
    induction n with
    | zero => simpa using hH.zero_mem
    | succ n ih => rw [succ_nsmul]; exact hH.add_mem _ ih _ hx
  have hneg : ∀ x ∈ H, -x ∈ H := by
    intro x hx
    have h1 : (l - 1) • x = -x := by
      have h2 : (l - 1) • x + x = 0 := by
        rw [← succ_nsmul, Nat.sub_add_cancel (NeZero.one_le (n := l)), nsmul_eq_mul]; simp
      exact eq_neg_of_add_eq_zero_left h2
    exact h1 ▸ hmul _ x hx
  -- the integers whose class lies in `H`
  let K : AddSubgroup ℤ :=
    { carrier := {z | (z : ZMod l) ∈ H}
      zero_mem' := by simpa using hH.zero_mem
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, Int.cast_add] at *
        exact hH.add_mem _ ha _ hb
      neg_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq, Int.cast_neg] at *
        exact hneg _ ha }
  obtain ⟨g, hgK⟩ : ∃ g : ℤ, K = AddSubgroup.closure {g} := by
    obtain ⟨g, hg'⟩ := (AddSubgroup.isAddCyclic K).exists_generator
    refine ⟨g, le_antisymm (fun x hx => ?_) ?_⟩
    · obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg' ⟨x, hx⟩)
      exact AddSubgroup.mem_closure_singleton.2 ⟨n, congrArg Subtype.val hn⟩
    · exact (AddSubgroup.closure_le K).2 (Set.singleton_subset_iff.2 g.2)
  have hd : ∀ a ∈ A, g.natAbs ∣ a := by
    intro a ha
    have h1 : (a : ℤ) ∈ K := by
      show (((a : ℕ) : ℤ) : ZMod l) ∈ H
      simpa using hA a ha
    rw [hgK, AddSubgroup.mem_closure_singleton] at h1
    obtain ⟨n, hn⟩ := h1
    have : g ∣ (a : ℤ) := ⟨n, by rw [← hn, smul_eq_mul, mul_comm]⟩
    exact Int.natCast_dvd_natCast.1 (by simpa using this)
  have h1 := hg _ hd
  have h1K : (1 : ℤ) ∈ K := by
    rw [hgK, AddSubgroup.mem_closure_singleton]
    rcases Int.natAbs_eq g with h | h
    · exact ⟨1, by rw [h, h1]; simp⟩
    · exact ⟨-1, by rw [h, h1]; simp⟩
  have h1H : (1 : ZMod l) ∈ H := by
    have : (((1 : ℤ)) : ZMod l) ∈ H := h1K
    simpa using this
  intro x
  have := hmul x.val 1 h1H
  simpa using this

end

/-- **Freiman's `3k - 3` lemma, sparse case.** -/
theorem freimanSparseLemma_holds : FreimanSparseLemma := by
  classical
  intro A l h0 hl hle hg hk
  have hlpos : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h
      have := hg 2 (fun a ha => by have := hle a ha; simp [Nat.le_zero.1 this])
      omega
    · exact h
  have : NeZero l := ⟨by omega⟩
  have hl0 : (0 : ℕ) ≠ l := by omega
  set B : Finset (ZMod l) := A.image (fun x : ℕ => (x : ZMod l)) with hB
  have hmemB : ∀ a ∈ A, (a : ZMod l) ∈ B := fun a ha => mem_image_of_mem _ ha
  have h0B : (0 : ZMod l) ∈ B := by simpa using hmemB 0 h0
  -- `|B| = |A| - 1`
  have hcB : B.card + 1 = A.card := by
    have h1 : B = (A.erase l).image (fun x : ℕ => (x : ZMod l)) := by
      ext c
      simp only [hB, mem_image, mem_erase]
      constructor
      · rintro ⟨a, ha, rfl⟩
        by_cases hal : a = l
        · exact ⟨0, ⟨hl0, h0⟩, by simp [hal]⟩
        · exact ⟨a, ⟨hal, ha⟩, rfl⟩
      · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    have h2 : Set.InjOn (fun x : ℕ => (x : ZMod l)) (A.erase l : Finset ℕ) := by
      intro a ha b hb hab
      have ha' := mem_erase.1 (mem_coe.1 ha)
      have hb' := mem_erase.1 (mem_coe.1 hb)
      have hal := lt_of_le_of_ne (hle a ha'.2) ha'.1
      have hbl := lt_of_le_of_ne (hle b hb'.2) hb'.1
      have := (ZMod.natCast_eq_natCast_iff' a b l).1 hab
      rwa [Nat.mod_eq_of_lt hal, Nat.mod_eq_of_lt hbl] at this
    rw [h1, card_image_of_injOn h2, card_erase_add_one hl]
  set S := B + B with hS
  set H := PlagneExactOrder.stab S with hHdef
  have hH : PlagneExactOrder.IsFinSub H := PlagneExactOrder.stab_isFinSub S
  have hBne : B.Nonempty := ⟨0, h0B⟩
  have hK := PlagneExactOrder.kneserHypothesis_holds l B B hBne hBne
  rw [← hS, ← hHdef] at hK
  set T := B + H with hT
  have hBT : B ⊆ T := fun b hb => by simpa using add_mem_add hb hH.zero_mem
  have hBS : B ⊆ S := fun b hb => by simpa using add_mem_add hb h0B
  have hSH : ∀ s ∈ S, ∀ h ∈ H, s + h ∈ S := by
    intro s hs h hh
    have h1 : S.image (fun x => h + x) = S := by
      simpa [hHdef, PlagneExactOrder.stab] using hh
    rw [← h1, add_comm]; exact mem_image_of_mem _ hs
  have hsurj : ∀ s ∈ S, ∃ x ∈ A + A, (x : ZMod l) = s := by
    intro s hs
    obtain ⟨b, hb, b', hb', rfl⟩ := mem_add.1 hs
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
    obtain ⟨a', ha', rfl⟩ := mem_image.1 hb'
    exact ⟨a + a', add_mem_add ha ha', by push_cast; rfl⟩
  -- classes in `B` are represented by `A` and by `A + l`
  have hE : 2 * A.card ≤ (lift (A + A) B).card + 1 := by
    have h1 : A ∪ A.image (· + l) ⊆ lift (A + A) B := by
      intro x hx
      rcases mem_union.1 hx with hx | hx
      · exact mem_filter.2 ⟨by simpa using add_mem_add hx h0, hmemB x hx⟩
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
        exact mem_filter.2 ⟨add_mem_add ha hl, by simpa using hmemB a ha⟩
    have h2 : A ∩ A.image (· + l) ⊆ {l} := by
      intro x hx
      obtain ⟨h3, h4⟩ := mem_inter.1 hx
      obtain ⟨a, _, rfl⟩ := mem_image.1 h4
      have := hle _ h3
      exact mem_singleton.2 (by omega)
    have h5 := card_union_add_card_inter A (A.image (· + l))
    have h6 : (A.image (· + l)).card = A.card :=
      card_image_of_injective _ (fun a b h => by simpa using h)
    have h7 := card_le_card h1
    have h8 := card_le_card h2
    rw [card_singleton] at h8
    omega
  have hall : (lift (A + A) S).card ≤ (A + A).card := card_filter_le _ _
  by_cases hTS : S ⊆ T
  · -- `B ⊆ H`, so `H` is everything
    have hHT : T.card ≤ H.card := by have := card_le_card hTS; omega
    have hHsub : H ⊆ T := fun h hh => by simpa using add_mem_add h0B hh
    have hTH : H = T := eq_of_subset_of_card_le hHsub hHT
    have huniv := subgroup_eq_univ A hg hH (fun a ha => hTH ▸ hBT (hmemB a ha))
    have hSu : S = univ := by
      ext x
      simpa using (by simpa using hSH 0 (hBS h0B) x (huniv x) : x ∈ S)
    have hSc : S.card = l := by rw [hSu, card_univ, ZMod.card]
    have h1 : (lift (A + A) S).card = (lift (A + A) B).card + (lift (A + A) (S \ B)).card := by
      rw [← card_lift_union _ disjoint_sdiff, union_sdiff_of_subset hBS]
    have h2 := card_le_lift (A + A) (S \ B) (fun c hc => hsurj c (mem_sdiff.1 hc).1)
    have h3 := card_sdiff_add_card_eq_card hBS
    omega
  · obtain ⟨c, hcS, hcT⟩ := not_subset.1 hTS
    obtain ⟨b₁, hb₁, b₂, hb₂, hbc⟩ := mem_add.1 hcS
    -- the coset `b + H` for a class `b`
    let co : ZMod l → Finset (ZMod l) := fun b => H.image (fun h => b + h)
    have hco : ∀ b, (co b).card = H.card := fun b =>
      card_image_of_injective _ (add_right_injective b)
    have hcoS : co c ⊆ S := by
      intro x hx
      obtain ⟨h, hh, rfl⟩ := mem_image.1 hx
      exact hSH c hcS h hh
    have hnegH : ∀ h ∈ H, -h ∈ H := by
      intro h hh
      have h1 : S.image (fun x => h + x) = S := by
        simpa [hHdef, PlagneExactOrder.stab] using hh
      have : S.image (fun x => -h + x) = S := by
        conv_lhs => rw [← h1]
        rw [image_image]; simp [Function.comp_def]
      simpa [hHdef, PlagneExactOrder.stab] using this
    have hdisj : Disjoint B (co c) := by
      rw [disjoint_left]
      intro b hb hbc'
      obtain ⟨h, hh, rfl⟩ := mem_image.1 hbc'
      apply hcT
      have := add_mem_add hb (hnegH h hh)
      simpa [hT] using this
    -- fibres of `A` over the two cosets are large
    have hfib : ∀ b ∈ B, H.card + B.card ≤ (lift A (co b)).card + T.card := by
      intro b hb
      have h1 : co b ⊆ T := by
        intro x hx
        obtain ⟨h, hh, rfl⟩ := mem_image.1 hx
        exact add_mem_add hb hh
      have h2 : (B ∩ co b).card ≤ (lift A (co b)).card := by
        have h3 := card_le_lift A (B ∩ co b) (fun c hc => by
          obtain ⟨a, ha, hac⟩ := mem_image.1 (mem_inter.1 hc).1
          exact ⟨a, ha, hac⟩)
        refine h3.trans (card_le_card ?_)
        intro x hx
        exact mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_inter.1 (mem_filter.1 hx).2).2⟩
      have h4 := card_union_add_card_inter B (co b)
      have h5 := card_le_card (union_subset hBT h1)
      have h6 := hco b
      omega
    have hne : ∀ b ∈ B, (lift A (co b)).Nonempty := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      exact ⟨a, mem_filter.2 ⟨ha, mem_image.2 ⟨0, hH.zero_mem, by simp⟩⟩⟩
    have hsum : lift A (co b₁) + lift A (co b₂) ⊆ lift (A + A) (co c) := by
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hx
      obtain ⟨hyA, hyc⟩ := mem_filter.1 hy
      obtain ⟨hzA, hzc⟩ := mem_filter.1 hz
      obtain ⟨h, hh, hhe⟩ := mem_image.1 hyc
      obtain ⟨h', hh', hhe'⟩ := mem_image.1 hzc
      refine mem_filter.2 ⟨add_mem_add hyA hzA, mem_image.2 ⟨h + h', hH.add_mem _ hh _ hh', ?_⟩⟩
      push_cast
      rw [← hhe, ← hhe', ← hbc]; abel
    have hCD := cauchy_davenport_add_of_linearOrder_isCancelAdd (hne b₁ hb₁) (hne b₂ hb₂)
    have h1 := card_le_card hsum
    have h2 := hfib b₁ hb₁
    have h3 := hfib b₂ hb₂
    -- assemble the three disjoint families of classes
    have hBsub : B ⊆ S \ co c := fun b hb =>
      mem_sdiff.2 ⟨hBS hb, fun h => disjoint_left.1 hdisj hb h⟩
    have h4 : (lift (A + A) S).card
        = (lift (A + A) (S \ co c)).card + (lift (A + A) (co c)).card := by
      rw [← card_lift_union _ sdiff_disjoint, sdiff_union_of_subset hcoS]
    have h5 : (lift (A + A) (S \ co c)).card
        = (lift (A + A) B).card + (lift (A + A) ((S \ co c) \ B)).card := by
      rw [← card_lift_union _ disjoint_sdiff, union_sdiff_of_subset hBsub]
    have h6 := card_le_lift (A + A) ((S \ co c) \ B)
      (fun c hc => hsurj c (mem_sdiff.1 (mem_sdiff.1 hc).1).1)
    have h7 := card_sdiff_add_card_eq_card hBsub
    have h8 := card_sdiff_add_card_eq_card hcoS
    have h9 := hco c
    have h10 := (hne b₁ hb₁).card_pos
    omega

/-- **Conjecture 9.4 of Matijasevick, without hypotheses.** For fixed `0 < c < 1` and all large
odd `t` the even numbers up to `⌊c t⌋` are the unique largest set with no subset sum `t`. -/
theorem matijasevick_conjecture_9_4 (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → Odd t →
      F ⌊c * t⌋₊ t = ⌊c * t⌋₊ / 2 ∧
      (evens ⌊c * t⌋₊ ⊆ Icc 1 ⌊c * t⌋₊ ∧ AvoidsSum t (evens ⌊c * t⌋₊) ∧
        (evens ⌊c * t⌋₊).card = F ⌊c * t⌋₊ t) ∧
      ∀ A : Finset ℕ, A ⊆ Icc 1 ⌊c * t⌋₊ → AvoidsSum t A → A.card = F ⌊c * t⌋₊ t →
        A = evens ⌊c * t⌋₊ :=
  matijasevick_conjecture_9_4_of_freimanSparse freimanSparseLemma_holds c hc0 hc1

/-- The size formula for every fixed `0 < c ≤ 1`, without hypotheses. -/
theorem size_formula (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → Odd t → F ⌊c * t⌋₊ t = ⌊c * t⌋₊ / 2 :=
  size_formula_of_freimanSparse freimanSparseLemma_holds c hc0 hc1

end Erdos361OddTarget

#print axioms Erdos361OddTarget.freimanSparseLemma_holds
#print axioms Erdos361OddTarget.matijasevick_conjecture_9_4
#print axioms Erdos361OddTarget.size_formula
