import Erdos1183.TreeCatalogue

/-! Supply the projected branch hypothesis for every actual child
of a live parent from local multiplicities and the primitive catalogue. -/

namespace Erdos1183.Tree.Catalogue
open Finset Address Erdos1183.Tree.Dyadic
open scoped Classical BigOperators

variable {β κ Ω ι γ α : Type*} [DecidableEq γ]
    [PartialOrder α] [DecidableEq α] [Fintype α]
    {P : Node α} {wt : α → ℕ} {w : ℕ → Bool} {color : Bool}
    {B N K o k j : ℕ} {F : Profile B} {T : Tile} {key : ℕ → γ}
    {C : Catalogue β κ Ω ι} (h : F.Live P wt w color N)

omit [PartialOrder α] [DecidableEq α] [Fintype α] in
theorem interval_load (hl : Many.Loads key (interval (P.base+j) (P.length wt)) K) (x : γ) :
    ((range (P.length wt)).filter fun z => translated P key j z = x).card ≤ K := by
  let t := (range (P.length wt)).filter fun z => translated P key j z = x
  have he : (t.image (P.base+j+·)).card = t.card :=
    card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  refine he.ge.trans ((card_le_card ?_).trans (hl x))
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨hz,hx⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_image_of_mem _ hz,hx⟩

include h

theorem branch (hp : P.Separated) (hs : C.Projects (P.length wt) key) (old : Finset ℕ) (o k : ℕ) :
    (C.system F).Branch (address P wt old) (h.site.proposed.chosen o k) (spawn P wt)
      (project (P.shifts wt) (translated P key) (fun T => T.foot (P.subwt wt))) := by
  have hc : ∀ T ∈ h.site.proposed.chosen o k, T.Clean ↥P.active :=
    fun _ ht => (h.site.q.fine.initial_spec ht).2.1
  refine ⟨fun T _ => project_nonempty ⟨0,P.shift_zero wt⟩ _ (T.foot_nonempty _),
    ?_,arity_pos _ _,fun _ ht => child h hp ht old,
    fun _ ht => C.direct (child h hp ht old),?_,?_⟩
  · intro U hu V hv he
    rw [← region_project hp (hc U hu),← region_project hp (hc V hv),he]
  · intro U hu x hx
    refine C.within (smaller (child h hp hu old)).le ?_ hx
    rw [spawn,region_eq,region_eq]
    exact hp.inherited (hc U hu) wt
  · intro U hu V hv hd x y hx hy
    rw [← region_project hp (hc U hu),← region_project hp (hc V hv)] at hd
    exact C.separated hs (smaller (child h hp hu old)).le (smaller (child h hp hv old)).le hd hx hy

theorem projected (hp : P.Separated) (hs : C.Projects (P.length wt) key) (old : Finset ℕ)
    (hK : K ≤ 2^h.site.q.a) (ht : (C.types (P.length wt)).card ≤ 2^h.site.q.a)
    (hl : ∀ j ∈ P.shifts wt, Many.Loads key (interval (P.base+j) (P.length wt)) K) :
    h.site.Projected (C.system F) (address P wt old)
      (fun _ => spawn P wt) (translated P key) K :=
  ⟨fun j hj x => interval_load (hl j hj) x,hK,le_rfl,ht,
    fun o _ k _ => branch h hp hs old o k⟩

end Erdos1183.Tree.Catalogue

