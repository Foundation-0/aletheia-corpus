import UniversalDet.Elementarity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Small set operations obtained by separation in a transitive model. -/
namespace UniversalDet
noncomputable section
open ZFSet
variable {W : Z} {α : Type}

namespace Form
/-- Ordered pair membership as a formula of the pure language. -/
def link (x y r : α) : Form α :=
  .ex (.conj (.mem none (some r)) (ordered (some x) (some y) none))

theorem sat_link (hW : W.IsTransitive) (S : Z → Prop) (v : α → Z)
    (x y r : α) (hr : v r ∈ W) :
    (link x y r).sat W S v ↔ pair (v x) (v y) ∈ v r := by
  simp only [link, Form.sat, bindVar]
  constructor
  · rintro ⟨z, hz, h, e⟩
    have he : z = pair (v x) (v y) :=
      (sat_ordered hW S (bindVar z v) (some x) (some y) none hz).mp e
    exact he ▸ h
  · intro h
    have hp := hW _ hr h
    exact ⟨_, hp, h, (sat_ordered hW S (bindVar _ v) (some x) (some y) none hp).mpr rfl⟩

/-- Existential quantification with an upper bound. -/
def under (a : α) (p : Form (Option α)) : Form α :=
  .ex (.conj (.mem none (some a)) p)

theorem sat_under (hW : W.IsTransitive) (S : Z → Prop) (v : α → Z)
    (a : α) (p : Form (Option α)) (ha : v a ∈ W) :
    (under a p).sat W S v ↔ ∃ z ∈ v a, p.sat W S (bindVar z v) := by
  simp only [under, Form.sat, bindVar]
  exact ⟨fun ⟨z,_,hz,hp⟩ => ⟨z,hz,hp⟩, fun ⟨z,hz,hp⟩ => ⟨z,hW _ ha hz,hz,hp⟩⟩

def productMember (a b t : α) : Form α :=
  under a (under (some b) (ordered (some none) none (some (some t))))

theorem sat_productMember (hW : W.IsTransitive) (S : Z → Prop) (v : α → Z)
    (a b t : α) (ha : v a ∈ W) (hb : v b ∈ W) (ht : v t ∈ W) :
    (productMember a b t).sat W S v ↔ v t ∈ prod (v a) (v b) := by
  rw [productMember, sat_under hW S v _ _ ha, mem_prod]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  rw [sat_under hW S (bindVar x v) (some b) _ hb]
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  exact sat_ordered hW S (bindVar y (bindVar x v)) (some none) none (some (some t)) ht
end Form

namespace ModelsZF
variable (m : ModelsZF W)

include m
theorem chooseSubset {a b : Z} (ha : a ∈ W) (sub : b ⊆ a)
    {n : ℕ} (v : Fin n → Z) (hv : InModel W v) (p : Form (Option (Fin n)))
    (truth : ∀ z ∈ a, (Holds W p (bindVar z v) ↔ z ∈ b)) : b ∈ W := by
  have eq : b = a.sep (fun z => Holds W p (bindVar z v)) := by
    ext z
    rw [mem_sep]
    exact ⟨fun h => ⟨sub h, (truth _ (sub h)).mpr h⟩, fun h => (truth _ h.1).mp h.2⟩
  rw [eq]
  exact m.sep _ p v hv a ha

theorem intersection {a b : Z} (ha : a ∈ W) (hb : b ∈ W) : a ∩ b ∈ W := by
  apply m.chooseSubset ha (fun _ h => (mem_inter.mp h).1)
    (fun _ : Fin 1 => b) (fun _ => hb) (.mem none (some 0))
  intro z hz
  rw [mem_inter, and_iff_right hz]
  exact Iff.rfl

theorem un {a b : Z} (ha : a ∈ W) (hb : b ∈ W) : a ∪ b ∈ W := by
  have eq : a ∪ b = ⋃₀ ({a,b} : Z) := by
    ext z
    simp
  rw [eq]
  exact m.union _ (m.pair _ ha _ hb)

theorem ordered {x y : Z} (hx : x ∈ W) (hy : y ∈ W) : ZFSet.pair x y ∈ W :=
  m.pair _ (by simpa only [pair_eq_singleton] using m.pair _ hx _ hx) _ (m.pair _ hx _ hy)

theorem product {a b : Z} (ha : a ∈ W) (hb : b ∈ W) : prod a b ∈ W := by
  let V := (a ∪ b).powerset ∩ W
  have hV : V ∈ W := m.power _ (m.un ha hb)
  have sub : prod a b ⊆ V.powerset ∩ W := by
    intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp ht
    have hxW := m.trans _ ha hx
    have hyW := m.trans _ hb hy
    refine mem_inter.mpr ⟨mem_powerset.mpr ?_, m.ordered hxW hyW⟩
    intro z hz
    rcases mem_pair.mp hz with rfl|rfl
    · refine mem_inter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
      · intro t ht
        exact mem_union.mpr (.inl ((mem_singleton.mp ht).symm ▸ hx))
      · simpa only [pair_eq_singleton] using m.pair _ hxW _ hxW
    · refine mem_inter.mpr ⟨mem_powerset.mpr ?_,m.pair _ hxW _ hyW⟩
      intro t ht
      rcases mem_pair.mp ht with rfl|rfl
      · exact mem_union.mpr (.inl hx)
      · exact mem_union.mpr (.inr hy)
  let v : Fin 2 → Z := ![a,b]
  have hv : InModel W v := by
    intro i; fin_cases i
    · exact ha
    · exact hb
  apply m.chooseSubset (m.power _ hV) sub v hv (.productMember (some 0) (some 1) none)
  intro z hz
  exact Form.sat_productMember m.trans _ (bindVar z v) (some 0) (some 1) none
    ha hb (mem_inter.mp hz).2
end ModelsZF
end
end UniversalDet
