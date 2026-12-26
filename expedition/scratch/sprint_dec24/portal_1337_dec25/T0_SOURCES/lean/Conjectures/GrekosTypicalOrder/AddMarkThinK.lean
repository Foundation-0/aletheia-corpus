import Conjectures.GrekosTypicalOrder.AddMarkThin
import Conjectures.GrekosTypicalOrder.ThinRichInfK

/-!
# The thinning call for adding a mark (thresholds depending on the modulus)
-/

namespace GrekosTypicalOrder

open Finset Classical

theorem addmark_thinK {E Pr Ex : Finset ℕ} {Vt : Set ℕ} {M L a d m lo : ℕ}
    {ok : ℕ → ℕ → ℕ → ℕ → Prop} {f : ℕ → ℕ → ℕ}
    (hEM : ∀ e ∈ E, e ≤ M) (hVt : ∀ v ∈ Vt, M < v ∧ v ≡ d [MOD m])
    (hPr : ∀ u ∈ Pr, u ≤ L ∧ u ∈ Vt) (ha : 2 * L + 2 * M < a) (h2 : 2 ≤ a)
    (had : ¬ a ≡ d [MOD m]) (hV : RichI Vt ok lo Ex f)
    (hth : ∀ k i j s, ok k i j s → 4 * k ^ 4 + 2 ≤ s) :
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
  obtain ⟨I, hIsub, hIind, hIR⟩ := thin_rich_infinite_refK hV hth (addZs E a) (addDs E a)
    (addDel E Pr a) h0 hZ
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
