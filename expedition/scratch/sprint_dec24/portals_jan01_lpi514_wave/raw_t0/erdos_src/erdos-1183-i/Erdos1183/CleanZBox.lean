import Erdos1183.CleanZLevy

/-!
Every remote slab has only a bounded number of distinct opening
letters. Enlarge the raw agreement cut to J/16 before using the
ordinary lower-residue count. This also accommodates newly exacted
digits.
-/
namespace Erdos1183.Near.Opening
open Finset Schedule Erdos1183.Growth Erdos1183.Word Erdos1183.Row
open scoped Classical
noncomputable section

variable {J H b : ℕ} {p : Phase} {S T : Finset ℕ} {B : Finset (p.Alphabet S J 0)}

theorem slab_card (a : Ready J) (v : Growth.Design.Kit H) (hv : p.book = v.book)
    (he : p.start J ≤ J) (h : p.Region T b) (hb : b ≤ J/16)
    (cover : ∀ w ∈ B, w.val ∈ T.image (p.name J 0)) :
    B.card ≤ 2^(2^(J/16)+1) := by
  have hs : p.Region T (J/16) :=
    fun _ hx _ hy => (h _ hx _ hy).mono hb le_rfl le_rfl
  have hf : Few T (p.name J 0) (p.book.D (J/16)) := by
    refine (Layout.few_residue p.place (p.book.pos (J/16))).of_fibers ?_
    intro x hx y hy hy'
    exact p.zero.mpr (hs.same ((Time.exact_mono he).trans a.exact) hx hy hy')
  have hc : B.image Subtype.val ⊆ T.image (p.name J 0) := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact cover w hw
  rw [← card_image_of_injective _ Subtype.val_injective]
  refine (card_le_card hc).trans (hf.card.trans ?_)
  rw [hv]
  exact (v.place (by have := a.high; omega : 0 < J/16)).2.le

theorem slab_narrow (a : Ready J) (v : Growth.Design.Kit H) (hv : p.book = v.book)
    (he : p.start J ≤ J) (h : p.Region T b) (hb : b ≤ J/16)
    (cover : ∀ w ∈ B, w.val ∈ T.image (p.name J 0)) :
    threshold J*B.card ≤ Levy.charge J/8 :=
  a.narrow (slab_card a v hv he h hb cover)

end
end Erdos1183.Near.Opening
