import Conjectures.GrekosTypicalOrder.FinalUnique
import Conjectures.GrekosTypicalOrder.ThinRichInfK
import Conjectures.GrekosTypicalOrder.CMAux

/-!
# The finite lists of the final thinning (`pairs.md`, thinning lemma)
-/

open Pointwise

namespace GrekosTypicalOrder

open Finset Classical

section Lists

variable (T : Set ℕ) (F C : Finset ℕ) (b n L : ℕ)

/-- Prohibited sums of two retained tail entries. -/
noncomputable def finalZs : Finset ℕ :=
  (C ×ˢ F).image (fun p => p.1 + p.2) ∪
    (F.erase b ×ˢ F.erase b).image (fun p => n - p.1 - p.2)

/-- Prohibited differences. -/
noncomputable def finalDs : Finset ℕ :=
  ((C ×ˢ F).image (fun p => p.2 - p.1) ∪ (C ×ˢ F).image (fun p => p.1 - p.2)).filter (0 < ·)

/-- The protected block. -/
noncomputable def finalTl : Finset ℕ := (range (L + 1)).filter (· ∈ T)

/-- Values deleted from the tail. -/
noncomputable def finalDel : Finset ℕ :=
  ((C ×ˢ F ×ˢ F).image (fun p => p.1 + p.2.1 - p.2.2) ∪
   ((C ×ˢ F ×ˢ F).image (fun p => p.2.1 + p.2.2 - p.1) ∪
   ((finalTl T L ×ˢ C ×ˢ F).image (fun p => if p.2.2 = p.2.1 then 0 else p.1 + p.2.2 - p.2.1) ∪
   ((finalTl T L ×ˢ C ×ˢ F).image (fun p => if p.2.2 = p.2.1 then 0 else p.1 + p.2.1 - p.2.2) ∪
   ((finalTl T L ×ˢ C ×ˢ F).image (fun p => p.2.1 + p.2.2 - p.1) ∪
   ((F ×ˢ F ×ˢ F).image (fun p => if p.1 = b ∨ p.2.1 = b ∨ p.2.2 = b then 0
        else n - p.1 - p.2.1 - p.2.2) ∪
   ((finalTl T L ×ˢ F ×ˢ F).image (fun p => if p.2.1 = b ∨ p.2.2 = b then 0
        else n - p.1 - p.2.1 - p.2.2) ∪
   (((finalZs F C b n).filter (fun z => 2 * (z / 2) = z)).image (fun z => z / 2)))))))) ).filter (· ∈ T)

end Lists

theorem mem_finalTl {T : Set ℕ} {L t : ℕ} : t ∈ finalTl T L ↔ t ∈ T ∧ t ≤ L := by
  simp only [finalTl, mem_filter, mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩

theorem finalData {T : Set ℕ} {F C : Finset ℕ} {q c b n L J : ℕ}
    (hTc : ∀ t ∈ T, t ≡ c [MOD q]) (hCF : C ⊆ F) (hCc : ∀ x ∈ C, ¬ x ≡ c [MOD q])
    (hbc : ¬ b ≡ c [MOD q]) (hbalone : ∀ f ∈ F, f ≡ b [MOD q] → f = b)
    (hncl : n ≡ b + 3 * c [MOD q]) (hFT : ∀ f ∈ F, f ∈ T → J < f) :
    FinalData T F C (finalZs F C b n) (finalDs F C) (finalDel T F C b n L) q c b n L J := by
  refine ⟨hTc, hCF, hCc, hbc, hbalone, hncl, hFT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx f hf
    exact mem_union_left _ (mem_image.2 ⟨(x, f), mem_product.2 ⟨hx, hf⟩, rfl⟩)
  · intro f hf f' hf' hfb hfb' s hs
    exact mem_union_right _ (mem_image.2 ⟨(f, f'), mem_product.2 ⟨mem_erase.2 ⟨hfb, hf⟩, mem_erase.2 ⟨hfb', hf'⟩⟩, by simp only; omega⟩)
  · intro x hx f hf d hd h
    simp only [finalDs, mem_filter]
    refine ⟨?_, hd⟩
    rcases h with h | h
    · exact mem_union_left _ (mem_image.2 ⟨(x, f), mem_product.2 ⟨hx, hf⟩, by simp only; omega⟩)
    · exact mem_union_right _ (mem_image.2 ⟨(x, f), mem_product.2 ⟨hx, hf⟩, by simp only; omega⟩)
  · intro x hx f hf g hg w hw h
    refine mem_filter.2 ⟨?_, hw⟩
    exact mem_union_left _ (mem_image.2 ⟨(x, f, g), by simp [hx, hf, hg], by simp only; omega⟩)
  · intro x hx f hf g hg w hw h
    refine mem_filter.2 ⟨?_, hw⟩
    exact mem_union_right _ (mem_union_left _
      (mem_image.2 ⟨(x, f, g), by simp [hx, hf, hg], by simp only; omega⟩))
  · intro t ht htL x hx f hf hfx w hw h
    refine mem_filter.2 ⟨?_, hw⟩
    have htl : t ∈ finalTl T L := mem_finalTl.2 ⟨ht, htL⟩
    rcases h with h | h
    · exact mem_union_right _ (mem_union_right _ (mem_union_left _
        (mem_image.2 ⟨(t, x, f), by simp [htl, hx, hf], by simp only [hfx, ite_false]; omega⟩)))
    · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_left _
        (mem_image.2 ⟨(t, x, f), by simp [htl, hx, hf], by simp only [hfx, ite_false]; omega⟩))))
  · intro t ht htL x hx f hf w hw h
    refine mem_filter.2 ⟨?_, hw⟩
    have htl : t ∈ finalTl T L := mem_finalTl.2 ⟨ht, htL⟩
    exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _
      (mem_union_left _ (mem_image.2 ⟨(t, x, f), by simp [htl, hx, hf], by simp only; omega⟩)))))
  · intro f hf f' hf' f'' hf'' h1 h2 h3 w hw h
    refine mem_filter.2 ⟨?_, hw⟩
    exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _
      (mem_union_right _ (mem_union_left _
        (mem_image.2 ⟨(f, f', f''), by simp [hf, hf', hf''], by
          simp only [h1, h2, h3, or_self, ite_false]; omega⟩))))))
  · intro t ht htL f hf f' hf' h1 h2 w hw h
    refine mem_filter.2 ⟨?_, hw⟩
    have htl : t ∈ finalTl T L := mem_finalTl.2 ⟨ht, htL⟩
    exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _
      (mem_union_right _ (mem_union_right _ (mem_union_left _
        (mem_image.2 ⟨(t, f, f'), by simp [htl, hf, hf'], by
          simp only [h1, h2, or_self, ite_false]; omega⟩)))))))


theorem finalDel_gt {T : Set ℕ} {F C : Finset ℕ} {q c b n L J : ℕ}
    (hd : FinalData T F C (finalZs F C b n) (finalDs F C) (finalDel T F C b n L) q c b n L J)
    (hT0 : ∀ t ∈ T, 0 < t) (hLJ : L ≤ J)
    (hUn : ∀ x ∈ C, UniqueAt ((F : Set ℕ) ∪ {t | t ∈ T ∧ t ≤ J}) x)
    (hOm : n ∉ 4 • (((F : Set ℕ) ∪ {t | t ∈ T ∧ t ≤ J}) \ {b})) :
    ∀ w ∈ finalDel T F C b n L, J < w := by
  intro w hw
  by_contra hle
  push Not at hle
  obtain ⟨hmem, hwT⟩ := mem_filter.1 hw
  have hw0 := hT0 w hwT
  have hwJ : w ∈ ({t | t ∈ T ∧ t ≤ J} : Set ℕ) := ⟨hwT, hle⟩
  have hxT : ∀ x ∈ C, x ≠ w := fun x hx h => hd.hCc x hx (hd.hTc x (by rw [h]; exact hwT))
  have hwb : w ≠ b := fun h => hd.hbc (by rw [← h]; exact hd.hTc w hwT)
  have hTJ : ∀ t, t ∈ T → t ≤ L → t ∈ ({t | t ∈ T ∧ t ≤ J} : Set ℕ) :=
    fun t h1 h2 => ⟨h1, h2.trans hLJ⟩
  rcases mem_union.1 hmem with h | hmem
  · obtain ⟨⟨x, f, g⟩, hp, he⟩ := mem_image.1 h
    simp only [mem_product] at hp
    simp only at he
    have := hUn x hp.1 f (Or.inl hp.2.1) w (Or.inr hwJ) g (Or.inl hp.2.2) (by omega)
    rcases this with h1 | h1
    · exact hxT x hp.1 h1
    · have hfw : f = w := by omega
      exact absurd (hd.hFT f hp.2.1 (by rw [hfw]; exact hwT)) (by omega)
  rcases mem_union.1 hmem with h | hmem
  · obtain ⟨⟨x, f, g⟩, hp, he⟩ := mem_image.1 h
    simp only [mem_product] at hp
    simp only at he
    have := hUn x hp.1 w (Or.inr hwJ) f (Or.inl hp.2.1) g (Or.inl hp.2.2) (by omega)
    rcases this with h1 | h1
    · have : w = g := by omega
      exact absurd (hd.hFT g hp.2.2 (by rw [← this]; exact hwT)) (by omega)
    · have : w = f := by omega
      exact absurd (hd.hFT f hp.2.1 (by rw [← this]; exact hwT)) (by omega)
  rcases mem_union.1 hmem with h | hmem
  · obtain ⟨⟨t, x, f⟩, hp, he⟩ := mem_image.1 h
    simp only [mem_product, mem_finalTl] at hp
    simp only at he
    by_cases hfx : f = x
    · simp only [hfx, ite_true] at he; omega
    · simp only [hfx, ite_false] at he
      have := hUn x hp.2.1 w (Or.inr hwJ) t (Or.inr (hTJ t hp.1.1 hp.1.2)) f (Or.inl hp.2.2)
        (by omega)
      rcases this with h1 | h1
      · exact hd.hCc x hp.2.1 (hd.hTc x (by rw [h1]; exact hp.1.1))
      · exact hfx h1.symm
  rcases mem_union.1 hmem with h | hmem
  · obtain ⟨⟨t, x, f⟩, hp, he⟩ := mem_image.1 h
    simp only [mem_product, mem_finalTl] at hp
    simp only at he
    by_cases hfx : f = x
    · simp only [hfx, ite_true] at he; omega
    · simp only [hfx, ite_false] at he
      have := hUn x hp.2.1 t (Or.inr (hTJ t hp.1.1 hp.1.2)) w (Or.inr hwJ) f (Or.inl hp.2.2)
        (by omega)
      rcases this with h1 | h1
      · exact hxT x hp.2.1 h1
      · exact hfx h1.symm
  rcases mem_union.1 hmem with h | hmem
  · obtain ⟨⟨t, x, f⟩, hp, he⟩ := mem_image.1 h
    simp only [mem_product, mem_finalTl] at hp
    simp only at he
    have := hUn x hp.2.1 f (Or.inl hp.2.2) t (Or.inr (hTJ t hp.1.1 hp.1.2)) w (Or.inr hwJ)
      (by omega)
    rcases this with h1 | h1
    · exact hd.hCc x hp.2.1 (hd.hTc x (by rw [h1]; exact hp.1.1))
    · exact hxT x hp.2.1 h1
  rcases mem_union.1 hmem with h | hmem
  · obtain ⟨⟨f, f', f''⟩, hp, he⟩ := mem_image.1 h
    simp only [mem_product] at hp
    simp only at he
    by_cases hb : f = b ∨ f' = b ∨ f'' = b
    · simp only [hb, ite_true] at he; omega
    · simp only [hb, ite_false] at he
      push Not at hb
      exact hOm (mem_four.2 ⟨w, ⟨Or.inr hwJ, hwb⟩, f, ⟨Or.inl hp.1, hb.1⟩, f',
        ⟨Or.inl hp.2.1, hb.2.1⟩, f'', ⟨Or.inl hp.2.2, hb.2.2⟩, by omega⟩)
  rcases mem_union.1 hmem with h | hmem
  · obtain ⟨⟨t, f, f'⟩, hp, he⟩ := mem_image.1 h
    simp only [mem_product, mem_finalTl] at hp
    simp only at he
    by_cases hb : f = b ∨ f' = b
    · simp only [hb, ite_true] at he; omega
    · simp only [hb, ite_false] at he
      push Not at hb
      have htb : t ≠ b := fun h => hd.hbc (by rw [← h]; exact hd.hTc t hp.1.1)
      exact hOm (mem_four.2 ⟨w, ⟨Or.inr hwJ, hwb⟩, t, ⟨Or.inr (hTJ t hp.1.1 hp.1.2), htb⟩, f,
        ⟨Or.inl hp.2.1, hb.1⟩, f', ⟨Or.inl hp.2.2, hb.2⟩, by omega⟩)
  · obtain ⟨z, hz, he⟩ := mem_image.1 hmem
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    simp only [finalZs, mem_union, mem_image, mem_product, Prod.exists] at hz1
    rcases hz1 with ⟨x, f, ⟨hx, hf⟩, hxf⟩ | ⟨f, f', ⟨hf, hf'⟩, hxf⟩
    · have := hUn x hx f (Or.inl hf) w (Or.inr hwJ) w (Or.inr hwJ) (by omega)
      rcases this with h1 | h1
      · exact hxT x hx h1
      · exact hxT x hx h1
    · rw [mem_erase] at hf hf'
      exact hOm (mem_four.2 ⟨w, ⟨Or.inr hwJ, hwb⟩, w, ⟨Or.inr hwJ, hwb⟩, f,
        ⟨Or.inl hf.2, hf.1⟩, f', ⟨Or.inl hf'.2, hf'.1⟩, by omega⟩)


theorem card_finalZs_le (F C : Finset ℕ) (b n : ℕ) (hCF : C ⊆ F) :
    (finalZs F C b n).card ≤ 2 * F.card ^ 2 := by
  unfold finalZs
  refine (card_union_le _ _).trans ?_
  have h1 : ((C ×ˢ F).image (fun p => p.1 + p.2)).card ≤ F.card ^ 2 := by
    refine card_image_le.trans ?_
    rw [card_product, pow_two]
    exact Nat.mul_le_mul (card_le_card hCF) le_rfl
  have h2 : ((F.erase b ×ˢ F.erase b).image (fun p => n - p.1 - p.2)).card ≤ F.card ^ 2 := by
    refine card_image_le.trans ?_
    rw [card_product, pow_two]
    exact Nat.mul_le_mul (card_erase_le) card_erase_le
  omega

theorem card_finalDs_le (F C : Finset ℕ) (hCF : C ⊆ F) :
    (finalDs F C).card ≤ 2 * F.card ^ 2 := by
  unfold finalDs
  refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
  have h1 : ((C ×ˢ F).image (fun p => p.2 - p.1)).card ≤ F.card ^ 2 := by
    refine card_image_le.trans ?_
    rw [card_product, pow_two]
    exact Nat.mul_le_mul (card_le_card hCF) le_rfl
  have h2 : ((C ×ˢ F).image (fun p => p.1 - p.2)).card ≤ F.card ^ 2 := by
    refine card_image_le.trans ?_
    rw [card_product, pow_two]
    exact Nat.mul_le_mul (card_le_card hCF) le_rfl
  omega

theorem card_finalTl_le (T : Set ℕ) (L : ℕ) : (finalTl T L).card ≤ L + 1 := by
  unfold finalTl
  exact (card_filter_le _ _).trans (by simp)

theorem card_finalDel_le (T : Set ℕ) (F C : Finset ℕ) (b n L : ℕ) (hCF : C ⊆ F) :
    (finalDel T F C b n L).card ≤ 9 * (F.card + L + 1) ^ 3 := by
  set K := F.card + L + 1 with hK
  have hF : F.card ≤ K := by omega
  have hC : C.card ≤ K := (card_le_card hCF).trans hF
  have hTl : (finalTl T L).card ≤ K := (card_finalTl_le T L).trans (by omega)
  have hK1 : 1 ≤ K := by omega
  have hZ : (finalZs F C b n).card ≤ 2 * K ^ 3 := by
    have := card_finalZs_le F C b n hCF
    have h2 : F.card ^ 2 ≤ K ^ 3 := by
      calc F.card ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hF 2
        _ ≤ K ^ 3 := Nat.pow_le_pow_right hK1 (by norm_num)
    omega
  have hprod : ∀ a b' c' : ℕ, a ≤ K → b' ≤ K → c' ≤ K → a * (b' * c') ≤ K ^ 3 := by
    intro a b' c' ha hb hc
    calc a * (b' * c') ≤ K * (K * K) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hc)
      _ = K ^ 3 := by ring
  have c1 : ((C ×ˢ F ×ˢ F).image (fun p => p.1 + p.2.1 - p.2.2)).card ≤ K ^ 3 := by
    refine card_image_le.trans ?_
    rw [card_product, card_product]; exact hprod _ _ _ hC hF hF
  have c2 : ((C ×ˢ F ×ˢ F).image (fun p => p.2.1 + p.2.2 - p.1)).card ≤ K ^ 3 := by
    refine card_image_le.trans ?_
    rw [card_product, card_product]; exact hprod _ _ _ hC hF hF
  have c3 : ∀ g : ℕ × ℕ × ℕ → ℕ, ((finalTl T L ×ˢ C ×ˢ F).image g).card ≤ K ^ 3 := by
    intro g
    refine card_image_le.trans ?_
    rw [card_product, card_product]; exact hprod _ _ _ hTl hC hF
  have c4 : ∀ g : ℕ × ℕ × ℕ → ℕ, ((F ×ˢ F ×ˢ F).image g).card ≤ K ^ 3 := by
    intro g
    refine card_image_le.trans ?_
    rw [card_product, card_product]; exact hprod _ _ _ hF hF hF
  have c5 : ∀ g : ℕ × ℕ × ℕ → ℕ, ((finalTl T L ×ˢ F ×ˢ F).image g).card ≤ K ^ 3 := by
    intro g
    refine card_image_le.trans ?_
    rw [card_product, card_product]; exact hprod _ _ _ hTl hF hF
  have c6 : ((((finalZs F C b n).filter (fun z => 2 * (z / 2) = z)).image (fun z => z / 2))).card
      ≤ 2 * K ^ 3 :=
    card_image_le.trans ((card_filter_le _ _).trans hZ)
  have ku : ∀ (A B : Finset ℕ) (a b' : ℕ), A.card ≤ a → B.card ≤ b' → (A ∪ B).card ≤ a + b' :=
    fun A B a b' ha hb => (card_union_le A B).trans (Nat.add_le_add ha hb)
  unfold finalDel
  refine (card_filter_le _ _).trans ?_
  refine (ku _ _ _ _ c1 (ku _ _ _ _ c2 (ku _ _ _ _ (c3 _) (ku _ _ _ _ (c3 _)
    (ku _ _ _ _ (c3 _) (ku _ _ _ _ (c4 _) (ku _ _ _ _ (c5 _) c6))))))).trans ?_
  omega

end GrekosTypicalOrder
