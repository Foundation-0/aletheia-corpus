import Continuum.LabelValid
import UniversalDet.RowOrder

/- Adapted from UniversalDet.RowDecide for the tagged heights in note 96.
   Keep the original tokens, name reservoir, and prefix context. -/
namespace CanonicalContinuum.Flat.Label
noncomputable section
open UniversalDet ZFSet UniversalDet.Iteration UniversalDet.Forcing UniversalDet.Row
local notation "Ord" => UniversalDet.Ord
variable {M P R K D U L F N w p x y g : Z} {α : Type} {γ δ : Ord}

def Selected (M P R K D L p x y : Z) :=
  ∃ N ∈ M, Depicts M L N ∧ Authorizes M P R K D N p ∧ Hit M P R N p x y

theorem selected_code (p r k d l a x y : α) :
    Expressible (fun W v => Selected W (v p) (v r) (v k) (v d) (v l) (v a) (v x) (v y)) := by
  unfold Selected
  apply Expressible.bound
  apply Expressible.conj
  · apply depicts_code
  apply Expressible.conj
  · apply authorizes_code
  · apply hit_code

variable (c : Context M P R γ δ) (hl : L ∈ M) (d : Typed P (slot γ δ) U L)
include c hl d

theorem decide (gen : Generic M P R g) (ok : Valid M γ δ L g) :
    ∃ p ∈ g, ∀ w, Generic M P R w → p ∈ w → Valid M γ δ L w := by
  have b := c.base
  obtain ⟨N,hn,s⟩ := d.name b.model hl
  obtain ⟨a,ha⟩ := gen.nonempty
  have k := b.point (gen.cond _ ha)
  let v := ![check a γ.toZFSet,check a δ.toZFSet,N]
  have hv : InModel M v := by
    intro i; fin_cases i; exact check_mem b.model k c.row; exact check_mem b.model k c.high; exact hn
  obtain ⟨q,hq,f⟩ := (b.truth gen legal v hv).mp ((reads c hl hn s d gen ha).mpr ok)
  obtain ⟨p,hp,r,l⟩ := gen.directed _ ha _ hq
  refine ⟨p,hp,fun w h u => ?_⟩
  have hw := h.upward _ u _ (gen.cond _ ha) r
  exact (reads c hl hn s d h hw).mp (b.sound h (h.upward _ u _ (gen.cond _ hq) l) legal v hv f)

theorem selected_iff (hp : p ∈ P) (hx : x ∈ M) (hy : y ∈ M) :
    Selected M P R γ.toZFSet δ.toZFSet L p x y ↔
      ∀ g, Generic M P R g → p ∈ g → Valid M γ δ L g ∧ Active L g x (val g y) := by
  constructor
  · rintro ⟨_,hn,s,f,k⟩ g w h
    exact ⟨(authorizes_iff c hl hn s d hp).mp f _ w h,
      (hit_iff c hl d hn s hp hx hy).mp k _ w h⟩
  · intro h
    obtain ⟨N,hn,s⟩ := d.name c.base.model hl
    exact ⟨N,hn,s,(authorizes_iff c hl hn s d hp).mpr (fun _ w k => (h _ w k).1),
      (hit_iff c hl d hn s hp hx hy).mpr (fun _ w k => (h _ w k).2)⟩

end
end CanonicalContinuum.Flat.Label
