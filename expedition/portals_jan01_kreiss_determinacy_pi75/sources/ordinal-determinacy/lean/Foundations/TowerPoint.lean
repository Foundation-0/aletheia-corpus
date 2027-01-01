import Foundations.Principal

/-! The point realizing a whole ultrafilter is obtained by applying
the countable-sample result to the tower seed. -/
namespace UniversalDet.Foundations.Point
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Measure
variable {M I C U X Y F z : Z} {δ : Ord} {s : OrdinaryTower M δ} {j : Image M}

def Value (f : Z → Z) (C U x : Z) := ∀ A ∈ C, A ∈ U ↔ x ∈ f A

theorem on_seed (m : ModelsZF M) (hi : I ∈ M) (hc : C ∈ M) (hu : U ∈ M)
    (u : Ultra M I C U) (s : OrdinaryTower M δ) (lt : C.rank < δ) (k : s.Index) :
    ∃ x ∈ (s.images k).map I, Value (s.images k).map C U x := by
  let j := s.images k
  have c : Expressible (fun _ (v : Fin 3 → Z) =>
      ∀ a ∈ v 0, ∃ x ∈ v 1, Realizes a (v 2) x) := by
    unfold Realizes
    firstOrder
  have h : ∀ a ∈ j.map (CountableIn M C), ∃ x ∈ j.map I, Realizes a (j.map U) x :=
    (c.transfer j.elem m.trans j.trans ![CountableIn M C,I,U]
      (by intro i; fin_cases i; exact countable_in m hc; exact hi; exact hu)).mp
        (fun _ a => principal m hi hc hu u a)
  obtain ⟨x,hx,r⟩ := h _ (s.domain _ hc lt k)
  refine ⟨_,hx,fun A ha => ?_⟩
  exact (j.elem.mem (m.trans _ hc ha) hu).trans (r _ (mem_range.mpr ⟨⟨A,ha⟩,rfl⟩))

theorem ordinal_image (m : ModelsZF M) (j : Image M) (hi : I ∈ M) (o : I.IsOrdinal) :
    (j.map I).IsOrdinal := by
  have c : Expressible (fun _ (v : Fin 1 → Z) => Listing.OrdinalTest (v 0)) := by
    unfold Listing.OrdinalTest
    firstOrder
  exact Listing.ordinal_iff.mp ((c.transfer j.elem m.trans j.trans (fun _ => I)
    (fun _ => hi)).mp (Listing.ordinal_iff.mpr o))

def Visible (a F y : Z) := ∃ x ∈ a, pair x y ∈ F

theorem visible (m : ModelsZF M) (j : Image M) (hy : Y ∈ M) (hx : X ∈ M)
    (hf : F ∈ M) (f : Onto Y X F) :
    Visible (imageSupport j.map Y) (j.map F) z ↔ ∃ t ∈ X, j.map t = z := by
  have c : Expressible (fun _ (v : Fin 3 → Z) => IsFunc (v 0) (v 1) (v 2)) := by firstOrder
  have g : IsFunc (j.map Y) (j.map X) (j.map F) :=
    (c.transfer j.elem m.trans j.trans ![Y,X,F]
      (by intro i; fin_cases i; exact hy; exact hx; exact hf)).mp f.1
  have e (x : Z) (h : x ∈ Y) (y : Z) (l : y ∈ X) (t : pair x y ∈ F) :
      pair (j.map x) (j.map y) ∈ j.map F :=
    ((Expressible.link (α := Fin 3) 0 1 2).transfer j.elem m.trans j.trans ![x,y,F]
      (by intro i; fin_cases i; exact m.trans _ hy h; exact m.trans _ hx l; exact hf)).mp t
  constructor
  · rintro ⟨x,h,k⟩
    obtain ⟨x,rfl⟩ := mem_range.mp h
    obtain ⟨y,l,t⟩ := (isFunc_iff.mp f.1).2.2 _ x.property
    exact ⟨_,l,Iteration.isFunc_unique g (e _ x.property _ l t) k⟩
  rintro ⟨t,l,rfl⟩
  obtain ⟨x,h,b⟩ := f.2 _ l
  exact ⟨_,mem_range.mpr ⟨⟨x,h⟩,rfl⟩,e x h t l b⟩

end
end UniversalDet.Foundations.Point
