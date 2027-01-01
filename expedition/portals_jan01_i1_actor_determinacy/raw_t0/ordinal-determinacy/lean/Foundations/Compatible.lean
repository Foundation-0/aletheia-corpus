import Foundations.ColumnPatterns

/-! Evaluating a table and its image with the same predicate defines a
single-valued relation, even across different predicates. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}
variable {K P Q T S X' a b : Z}
variable {x y z U : Z} {p q : Z → Prop}

def Decodes (K X T : Z) (p : Z → Prop) (x : Z) :=
  x ⊆ X ∧ ∀ a ∈ X, a ∈ x ↔ ∃ t ∈ K, p t ∧ pair t a ∈ T

def Linked (D K X : Z) (i : Z → Z) (x y : Z) :=
  ∃ T ∈ D, ∃ p : Z → Prop, Decodes K X T p x ∧ Decodes K (i X) (i T) p y

theorem Decodes.same (h : Decodes K (i X) (i T) p y) (l : Decodes K X T p x)
    (ha : a ∈ i X) (hb : b ∈ X) (c : ∀ k ∈ K, pair k a ∈ i T ↔ pair k b ∈ T) :
    a ∈ y ↔ b ∈ x := by
  rw [h.2 _ ha,l.2 _ hb]
  exact exists_congr fun k => and_congr_right fun t => and_congr_right fun _ => c k t

theorem unique (d : ModelsZF D) (v : ModelsZF V) (e : Elementary (fun _ => False) D V i)
    (hk : K ∈ V) (small : SmallColumns D V K i) (hx : X ∈ D)
    (l : Linked D K X i x y) (r : Linked D K X i x z) : y = z := by
  obtain ⟨T,ht,p,u,w⟩ := l
  obtain ⟨S,hs,q,u',w'⟩ := r
  ext a
  by_cases h : a ∈ i X
  · obtain ⟨b,k,g,f⟩ := realize d v e hk small hx ht hs h
    exact (w.same u h k g).trans (w'.same u' h k f).symm
  exact iff_of_false (fun t => h (w.1 t)) (fun t => h (w'.1 t))

def Uses (K X T g x : Z) :=
  (∀ a ∈ x, a ∈ X) ∧ ∀ a ∈ X, a ∈ x ↔ ∃ t ∈ K, t ∈ g ∧ pair t a ∈ T

theorem uses_code {ι : Type} (k x t g a : ι) : Expressible (fun _ w =>
    Uses (w k) (w x) (w t) (w g) (w a)) := by
  unfold Uses
  firstOrder

theorem uses_in (v : ModelsZF V) (hk : K ∈ V) (hx : X ∈ V) (ht : T ∈ V) (hg : G ∈ V) :
    ∃ y ∈ V, Uses K X T G y := by
  have h : Expressible (fun _ (w : Option (Fin 3) → Z) =>
      ∃ t ∈ w (some 0), t ∈ w (some 1) ∧ pair t (w none) ∈ w (some 2)) := by firstOrder
  have l := h.sep v hx ![K,G,T] (by intro j; fin_cases j; exact hk; exact hg; exact ht)
  exact ⟨_,l,fun _ a => (mem_sep.mp a).1,fun _ a => mem_sep.trans (and_iff_right a)⟩

end
end UniversalDet.Foundations.Extender
