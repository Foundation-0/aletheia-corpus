import Conjectures.Asides.Xkcd2529Shear
import Conjectures.Asides.Xkcd2529Accuracy

/-! # A uniform choice of the line cap for every walk -/

namespace MarbleWalk.Approx
open Finset MarbleWalk.Polynomial Drawing
open scoped Classical
noncomputable section

def cap (k h : ℕ) : ℝ := 4 * k / (h:ℝ) + 32 * (k:ℝ)^2 / (h:ℝ)^3 + 2

theorem cap_gt (k h : ℕ) : 1 < cap k h := by
  unfold cap
  exact lt_of_lt_of_le (by norm_num : (1:ℝ)<2) (le_add_of_nonneg_left (by positivity))

theorem rich_bound {N k h : ℕ} (hN : 0 < N) (hk : 0 < k) (hh : 0 < h)
    {w : Path} (hw : SAW (N*k) w) :
    (R N k h w:ℝ) ≤ 4 * k / (h:ℝ) + 32 * (k:ℝ)^2 / (h:ℝ)^3 := by
  let A := (axes (N*k)).filter (rich h (beads N k w))
  let S := (beads N k w).image (shear (N*k))
  have he : S.card = k := (card_image_of_injective _ (Drawing.injective _)).trans (beads_card hN hw)
  choose g hg using fun l : ↥A => graph_of_axis (mem_filter.mp l.property).1
  have inj : Function.Injective g := by
    intro l m e
    apply Subtype.ext
    ext p
    rw [hg,hg,e]
  let L := A.attach.image g
  have hr (d) (hd : d ∈ L) : h < (onLine S d).card := by
    obtain ⟨l,_,rfl⟩ := mem_image.mp hd
    have a : h < (l.val ∩ beads N k w).card := (mem_filter.mp l.property).2
    apply a.trans_le
    refine card_le_card_of_injOn (shear (N*k)) ?_ (Drawing.injective _).injOn
    intro p hp
    obtain ⟨hp,hw⟩ := mem_inter.mp hp
    exact mem_filter.mpr ⟨mem_image.mpr ⟨p,hw,rfl⟩,((hg l p).mp hp).2⟩
  have e : L.card = R N k h w := (card_image_of_injective _ inj).trans card_attach
  simpa only [he,e] using incidence S L (he.symm ▸ hk) hh hr

/-- Finite error with the explicit incidence bound, without any hypothesis
on the number of rich lines, the growth of walk counts or the diameter. -/
theorem certified {N k m : ℕ} (hN : 0 < N) (hm : 2 ≤ m) (hk : m ≤ k)
    {d : ℕ → ℕ} {z : ℝ}
    (hd : ∀ h, m ≤ h → h < k → degree (cap k h) z (h+1) ≤ d h)
    (he : early N k m ≤ Real.exp (-z)/2) :
    |approximation N k m (cap k) d - mean N k| ≤ Real.exp (-z) := by
  refine (accuracy hN hm hk (fun h _ _ => cap_gt k h) hd ?_).trans (by linarith)
  intro h hh _ w hw
  exact (rich_bound hN (by omega) (by omega) hw).trans (le_add_of_nonneg_right (by norm_num))

end
end MarbleWalk.Approx
