import Conjectures.GrekosTypicalOrder.AddMarkUniq

/-!
# The thinning call for adding a mark
-/

namespace GrekosTypicalOrder

open Finset Classical

noncomputable def addZs (E : Finset ℕ) (a : ℕ) : Finset ℕ := (insert a E).image (fun x => x + a)

noncomputable def addDs (E : Finset ℕ) (a : ℕ) : Finset ℕ := E.image (fun y => a - y)

noncomputable def addDel (E Pr : Finset ℕ) (a : ℕ) : Finset ℕ :=
  (E ×ˢ E).image (fun q => a + q.1 - q.2) ∪ E.image (fun x => 2 * a - x) ∪
    (addZs E a).image (fun z => z / 2) ∪
    (addZs E a ×ˢ Pr).image (fun q => q.1 - q.2) ∪ (addDs E a ×ˢ Pr).image (fun q => q.1 + q.2)

theorem card_addZs (E : Finset ℕ) (a : ℕ) : (addZs E a).card ≤ E.card + 1 :=
  card_image_le.trans (card_insert_le _ _)

theorem card_addDs (E : Finset ℕ) (a : ℕ) : (addDs E a).card ≤ E.card := card_image_le

theorem card_addDel (E Pr : Finset ℕ) (a : ℕ) :
    (addDel E Pr a).card ≤ E.card * E.card + E.card + (E.card + 1) +
      (E.card + 1) * Pr.card + E.card * Pr.card := by
  unfold addDel
  have h1 : ((E ×ˢ E).image (fun q => a + q.1 - q.2)).card ≤ E.card * E.card :=
    card_image_le.trans (by rw [card_product])
  have h2 : (E.image (fun x => 2 * a - x)).card ≤ E.card := card_image_le
  have h3 : ((addZs E a).image (fun z => z / 2)).card ≤ E.card + 1 :=
    card_image_le.trans (card_addZs E a)
  have h4 : ((addZs E a ×ˢ Pr).image (fun q => q.1 - q.2)).card ≤ (E.card + 1) * Pr.card :=
    card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul_right _ (card_addZs E a))
  have h5 : ((addDs E a ×ˢ Pr).image (fun q => q.1 + q.2)).card ≤ E.card * Pr.card :=
    card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul_right _ (card_addDs E a))
  have := card_union_le ((E ×ˢ E).image (fun q => a + q.1 - q.2) ∪ E.image (fun x => 2 * a - x) ∪
    (addZs E a).image (fun z => z / 2) ∪ (addZs E a ×ˢ Pr).image (fun q => q.1 - q.2))
    ((addDs E a ×ˢ Pr).image (fun q => q.1 + q.2))
  have := card_union_le ((E ×ˢ E).image (fun q => a + q.1 - q.2) ∪ E.image (fun x => 2 * a - x) ∪
    (addZs E a).image (fun z => z / 2)) ((addZs E a ×ˢ Pr).image (fun q => q.1 - q.2))
  have := card_union_le ((E ×ˢ E).image (fun q => a + q.1 - q.2) ∪ E.image (fun x => 2 * a - x))
    ((addZs E a).image (fun z => z / 2))
  have := card_union_le ((E ×ˢ E).image (fun q => a + q.1 - q.2)) (E.image (fun x => 2 * a - x))
  omega

theorem addZs_low (E : Finset ℕ) (a : ℕ) : ∀ z ∈ addZs E a, a ≤ z := by
  intro z hz
  simp only [addZs, mem_image, mem_insert] at hz
  obtain ⟨x, _, rfl⟩ := hz
  omega

theorem addDs_low {E : Finset ℕ} {M a : ℕ} (hE : ∀ e ∈ E, e ≤ M) (ha : 2 * M < a) :
    ∀ z ∈ addDs E a, a ≤ 2 * z ∧ 0 < z := by
  intro z hz
  simp only [addDs, mem_image] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have := hE y hy
  omega

theorem addDel_low {E Pr : Finset ℕ} {M L a : ℕ} (hE : ∀ e ∈ E, e ≤ M) (hP : ∀ u ∈ Pr, u ≤ L)
    (ha : 2 * L + 2 * M < a) (h2 : 2 ≤ a) : ∀ w ∈ addDel E Pr a, a ≤ 4 * w := by
  intro w hw
  simp only [addDel, mem_union, mem_image, mem_product] at hw
  rcases hw with ((((⟨⟨e, e'⟩, ⟨he, he'⟩, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨z, hz, rfl⟩) |
    ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩) | ⟨⟨δ, u⟩, ⟨hδ, hu⟩, rfl⟩)
  · have := hE e he; have := hE e' he'; omega
  · have := hE x hx; omega
  · have := addZs_low E a z hz; omega
  · have := addZs_low E a z hz; have := hP u hu; omega
  · have := addDs_low hE (by omega) δ hδ; omega

theorem addDel_mem1 {E Pr : Finset ℕ} {a e e' : ℕ} (he : e ∈ E) (he' : e' ∈ E) :
    a + e - e' ∈ addDel E Pr a := by
  unfold addDel
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_image.2 ⟨(e, e'), mem_product.2 ⟨he, he'⟩, rfl⟩))))

theorem addDel_mem2 {E Pr : Finset ℕ} {a x : ℕ} (hx : x ∈ E) : 2 * a - x ∈ addDel E Pr a := by
  unfold addDel
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_image.2 ⟨x, hx, rfl⟩))))

theorem addDel_mem3 {E Pr : Finset ℕ} {a z : ℕ} (hz : z ∈ addZs E a) : z / 2 ∈ addDel E Pr a := by
  unfold addDel
  exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨z, hz, rfl⟩)))

theorem addDel_mem4 {E Pr : Finset ℕ} {a z u : ℕ} (hz : z ∈ addZs E a) (hu : u ∈ Pr) :
    z - u ∈ addDel E Pr a := by
  unfold addDel
  exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨(z, u), mem_product.2 ⟨hz, hu⟩, rfl⟩))

theorem addDel_mem5 {E Pr : Finset ℕ} {a δ u : ℕ} (hδ : δ ∈ addDs E a) (hu : u ∈ Pr) :
    δ + u ∈ addDel E Pr a := by
  unfold addDel
  exact mem_union_right _ (mem_image.2 ⟨(δ, u), mem_product.2 ⟨hδ, hu⟩, rfl⟩)

/-- The thinning call for adding the mark `a`. -/
theorem addmark_thin {E Pr Ks Ex : Finset ℕ} {Vt : Set ℕ} {M L a d m lo : ℕ}
    {ok : ℕ → ℕ → ℕ → ℕ → Prop} {f : ℕ → ℕ → ℕ}
    (hEM : ∀ e ∈ E, e ≤ M) (hVt : ∀ v ∈ Vt, M < v ∧ v ≡ d [MOD m])
    (hPr : ∀ u ∈ Pr, u ≤ L ∧ u ∈ Vt) (ha : 2 * L + 2 * M < a) (h2 : 2 ≤ a)
    (had : ¬ a ≡ d [MOD m]) (hV : RichI Vt ok lo Ex f)
    (hok : ∀ k i j s, ok k i j s → k ∈ Ks) (hlo : (∑ k ∈ Ks, k * k) + 2 ≤ lo) :
    ∃ I : Set ℕ, AddData E Vt (Pr : Set ℕ) I M L a d m ∧
      RichI I ok lo (Ex ∪ addZs E a)
        (fun k s => (f k s - 2 * ((addDel E Pr a).filter (fun w => w ≤ s)).card -
          ((addDs E a).filter (fun w => w ≤ s)).card) /
            Gf ((addZs E a).card + 2 * (addDs E a).card) s) := by
  have h0 : 0 ∉ addDs E a := fun h => by have := addDs_low hEM (by omega) 0 h; omega
  have hZ : ∀ z ∈ addZs E a, ∀ v ∈ Vt, v ∉ (addDel E Pr a) → 2 * v ≠ z := by
    intro z hz v _ hvD h
    apply hvD
    have : v = z / 2 := by omega
    rw [this]; exact addDel_mem3 hz
  obtain ⟨I, hIsub, hIind, hIR⟩ := thin_rich_infinite_ref hV hok (addZs E a) (addDs E a)
    (addDel E Pr a) h0 hZ hlo
  have hIV : ∀ v ∈ I, v ∈ Vt := fun v hv => (hIsub hv).1
  have hID : ∀ v ∈ I, v ∉ addDel E Pr a := fun v hv h => (hIsub hv).2 (Finset.mem_coe.2 h)
  refine ⟨I, ⟨hEM, hVt, hPr, hIV, ha, had, ?_, ?_, ?_, ?_, ?_, ?_⟩, hIR⟩
  · intro v hv e he e' he' h
    apply hID v hv
    have : v = a + e - e' := by omega
    rw [this]; exact addDel_mem1 he he'
  · intro v hv e he h
    apply hID v hv
    have : v = 2 * a - e := by omega
    rw [this]; exact addDel_mem2 he
  · intro u hu v hv x hx h
    refine (hIind u hu v hv).1 ?_
    rw [h]
    simp only [addZs, mem_image]
    exact ⟨x, hx, rfl⟩
  · intro u hu v hv y hy h
    have hya := hEM y hy
    refine (hIind u hu v hv).2 ?_
    have : v - u = a - y := by omega
    rw [this]
    exact mem_image.2 ⟨y, hy, rfl⟩
  · intro v hv u hu x hx h
    apply hID v hv
    have hz : x + a ∈ addZs E a := by simp only [addZs, mem_image]; exact ⟨x, hx, rfl⟩
    have : v = (x + a) - u := by omega
    rw [this]; exact addDel_mem4 hz (Finset.mem_coe.1 hu)
  · intro v hv u hu y hy h
    apply hID v hv
    have hya := hEM y hy
    have hδ : a - y ∈ addDs E a := mem_image.2 ⟨y, hy, rfl⟩
    have : v = (a - y) + u := by omega
    rw [this]; exact addDel_mem5 hδ (Finset.mem_coe.1 hu)

end GrekosTypicalOrder
