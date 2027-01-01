import Foundations.TowerTruth

/-! Extensionality of generic membership modulo pointwise equality
on a set in the filter. No well-foundedness has been used here. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
variable {f h l : Rep M κ}

def Same (g : Z) (f h : Rep M κ) := Event M κ g fun a => f.get a = h.get a
def Belongs (g : Z) (f h : Rep M κ) := Event M κ g fun a => f.get a ∈ h.get a

theorem Same.symm (e : Same g f h) : Same g h f :=
  Event.mono e (fun _ _ k => k.symm)

theorem Same.left (u : Run M κ g) (e : Same g f h) (k : Belongs g f l) : Belongs g h l :=
  Event.mono (Event.conj u e k) (fun _ _ r => r.1 ▸ r.2)

theorem Same.right (u : Run M κ g) (e : Same g f h) (k : Belongs g l f) : Belongs g l h :=
  Event.mono (Event.conj u e k) (fun _ _ r => r.1 ▸ r.2)

theorem Run.sub (u : Run M κ g) (k : ∀ l, Belongs g l f → Belongs g l h) :
    Event M κ g (fun a => f.get a ⊆ h.get a) := by
  let p : Form (Option (Fin 2)) := .mem none (some 0)
  let q : Form (Option (Fin 2)) := .mem none (some 1)
  let t := p.conj q.neg
  have n : ¬ Truth M κ g t.ex ![f,h] := by
    intro w
    obtain ⟨l,j⟩ := (u.exists_rep t _).mp w
    obtain ⟨a,b⟩ := (u.conj p q.neg _).mp j
    exact (u.neg q _).mp b (k l a)
  refine Event.mono ((u.neg t.ex _).mpr n) ?_
  intro a ha r x hx
  have xm := u.model.1.trans _ (f.get_mem u.model.1 ha) hx
  by_contra no
  exact r ⟨_,xm,hx,no⟩

theorem Run.ext (u : Run M κ g) : Same g f h ↔ ∀ l, Belongs g l f ↔ Belongs g l h := by
  refine ⟨fun e _ => ⟨e.right u,e.symm.right u⟩,?_⟩
  intro k
  have a := u.sub (fun l => (k l).mp)
  have b := u.sub (fun l => (k l).mpr)
  exact Event.mono (a.conj u b) (fun _ _ t => ZFSet.ext fun _ => ⟨fun j => t.1 j,fun j => t.2 j⟩)

theorem small_rep (m : ModelsZF M) (κ : Ord) : Small.{0} (Rep M κ) :=
  small_of_injective (f := fun f : Rep M κ => (⟨f.code,f.code_mem m⟩ : El M))
    (fun _ _ e => Rep.code_inj (congrArg Subtype.val e))

end
end UniversalDet.Foundations.Tower
