import Erdos1183.WorldExcept

/-! The slab source covers every active band up to the current
origin word. The same sign projection is used before and after Z. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}
variable {A B D U V : ℕ} {α Ξ : Type*} {R : α → Record}
namespace Pins
variable {p : Pins ι Y} {r : Record} {b₀ : Bank ι} {o : Y}
  {read : (ι → Bool) → Record} {v : ι} {f f' : ι → Bool}

structure Covers (P : World) (L : Finset ℕ) (A B D U V : ℕ) : Prop where
  high : ∀ i ∈ L, P.B < i
  lower : ∀ i ∈ L, A ≤ i
  upper : ∀ i ∈ L, i < D
  first : ∀ i ∈ L, B ≤ epoch P.B i
  signs : ∀ i ∈ L, assign (epoch P.B i) ≤ D
  edits : ∀ i ∈ L, epoch P.B i ≤ U
  masks : U ≤ V

variable [Fintype ι]
variable (hd : p.Decoded P S A B D U V r o b₀ read)
    (hv : p.Valid P S A B D U V) (hc : Covers P L A B D U V)

include hd hv hc in
theorem initial (hi : i ∈ L) (hx : x ∈ S) :
    Reads (κ := fun _ => Bool) (p.support P i x) (fun f => unsigned (read f) P i x) := by
  intro f f' he
  have hb : (read f).base x = (read f').base x :=
    by simpa only [Record.before] using congrArg (fun w : Record => w.base x) (hd.before (f := f) (f' := f'))
  refine congrArg₂ Bool.xor (congrArg₂ Bool.xor hb (blend_congr ?_)) (blend_congr ?_)
  · intro j hj
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hj
    exact sign_eq hd hv hx he ((mem_Ico.mp h₂).2.trans_le (hc.signs _ hi)) h₁
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
  have h₃ := h₂.trans_le (hc.edits _ hi)
  exact masks_eq hd hv hx he h₁ h₂ h₃ (h₃.trans_le hc.masks) le_rfl

def strip (hd : p.Decoded P S A B D U V r o b₀ read)
    (hv : p.Valid P S A B D U V) (hc : Covers P L A B D U V) : Strip P S L ι where
  gpin := p.sign
  base f := unsigned (read f) P
  support := p.support P
  footprint := p.footprint P
  read _ hi _ hx := initial hd hv hc hi hx
  kept _ _ _ _ := filter_subset _ _
  marked _ hi _ hx := marked (hv.signs.tag _ (hc.lower _ hi) (hc.upper _ hi) _ hx)
  free i hi _ hx _ _ := ignores (hv.signs.tag _ (hc.lower _ hi) (hc.upper _ hi) _ hx)
    (show ¬ earlier P i (.sign i) from fun h => h rfl)
  main i hi _ hx _ _ h := P.phase.main_eq.mpr (Layout.plus_V
    (tagged (hv.signs.tag _ (hc.lower _ hi) (hc.upper _ hi) _ hx) h))
  same _ hi := hv.signs.eq _ (hc.lower _ hi) (hc.upper _ hi)

theorem original : (strip hd hv hc).Realizes read b₀ := by
  refine ⟨fun _ hi _ hx => hd.fair _ (hc.lower _ hi) (hc.upper _ hi) _ hx,?_⟩
  intro f i hi x hx
  rw [restore _ _ (hc.high _ hi),hd.sign _ _ (hc.lower _ hi) (hc.upper _ hi) _ hx]
  rfl

end Pins
end World
end
end Erdos1183
