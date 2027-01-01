import Foundations.TowerInternal
import UniversalDet.IterationWindow

/-! Uniform replacement names. The same ground name works in all
generics in which the displayed relation is single valued. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
variable {P R t : Z} {α : Type} {T : Forcing.Binary α} {v : α → Z}

theorem uniform_range [Fintype α] (b : Base M P R) (ht : t ∈ M)
    (c : Definable T) (hv : InModel M v) :
    ∃ n ∈ M, ∀ g, Generic M P R g →
      (∀ x ∈ val g t, ∀ y ∈ extension M g, ∀ z ∈ extension M g,
        T (extension M g) (val g ∘ v) x y → T (extension M g) (val g ∘ v) x z → y = z) →
      ∀ y, y ∈ val g n ↔ y ∈ extension M g ∧
        ∃ x ∈ val g t, T (extension M g) (val g ∘ v) x y := by
  obtain ⟨φ,hφ⟩ := c (some ∘ some) (some none) none
  have code : Expressible (fun W (r : Option (Option α) → Z) =>
    ∃ x ∈ r (some none), T W (r ∘ some ∘ some) x (r none)) := by
    apply Expressible.bounded
    exact c (some ∘ some ∘ some) none (some none)
  obtain ⟨ψ,hψ⟩ := code
  have hl := coords_mem b.model ht
  obtain ⟨B,hb,d⟩ := uniform_names b hl φ v hv
  refine ⟨_,b.name_mem hb ψ _ (hv.cons ht),?_⟩
  intro g gen uniq y
  let W := extension M g
  have m := b.transitive g
  have h (z) (hz : z ∈ M) : val g z ∈ W := (eval_extension _ _ _).mpr ⟨_,hz,rfl⟩
  have l : InModel W (val g ∘ v) := fun i => h _ (hv i)
  have tx := h _ ht
  have spec (x) (hx : x ∈ val g t) (z) (hz : z ∈ W) :
      Holds W φ (bindVar z (bindVar x (val g ∘ v))) ↔ T W (val g ∘ v) x z :=
    hφ _ m _ _ ((l.cons (m _ tx hx)).cons hz)
  have test (hy : y ∈ W) : Holds W ψ (bindVar y (val g ∘ bindVar t v)) ↔
      ∃ x ∈ val g t, T W (val g ∘ v) x y := by
    rw [val_bind]
    exact hψ _ m _ _ ((l.cons tx).cons hy)
  rw [b.name_eq gen hb ψ _ (hv.cons ht)]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,k⟩
    have r := h _ (b.model.trans _ hb ha)
    exact ⟨r,(test r).mp k⟩
  rintro ⟨hy,x,hx,j⟩
  refine ⟨?_,(test hy).mpr ⟨_,hx,j⟩⟩
  obtain ⟨u,hu,rfl⟩ := value_bound (show val g t = val g t from rfl) x hx
  obtain ⟨s,hs,rfl⟩ := (eval_extension _ _ _).mp hy
  have a := hv.cons (b.model.trans _ hl hu)
  have tr := b.truth gen φ _ (a.cons hs)
  rw [val_bind,val_bind] at tr
  obtain ⟨q,hq,k⟩ := tr.mp ((spec _ hx _ hy).mpr j)
  obtain ⟨z,hz,l⟩ := d _ hu _ (gen.cond _ hq) ⟨_,hs,k⟩
  have zm := b.model.trans _ hb hz
  have r := b.sound gen hq φ _ (a.cons zm) l
  rw [val_bind,val_bind] at r
  exact ⟨_,hz,uniq _ hx _ (h _ zm) _ hy ((spec _ hx _ (h _ zm)).mp r) j⟩

end
end UniversalDet.Foundations.Tower
