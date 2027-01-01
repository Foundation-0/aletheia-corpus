import UniversalDet.LimitHeight

/-!
# Countable collapse of the ordinal-indexed tables

The source table has length θ. Its i-th entry maps to the (up π i)-th
target entry. The limit clause quantifies over all earlier stages in
the target, including stages outside the image of π.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Order

def table (Θ : Ord) (E : Ord → Z) : Z :=
  graphOn Θ.toZFSet (fun i => E i.rank)

variable {M N T : Z} {π : Z → Z} {a θ Θ : Ord} {E D : Ord → Z}

theorem table_iff {x : Z} (ha : a < Θ) :
    pair a.toZFSet x ∈ table Θ E ↔ x = E a := by
  rw [table,pair_graphOn,Ordinal.rank_toZFSet,
    and_iff_right (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)]

theorem Map.link (e : Map M N π) {x y z : Z} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
    pair x y ∈ z ↔ pair (π x) (π y) ∈ π z := by
  let v := ![x,y,z]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  exact (Expressible.link 0 1 2).transfer e.elem e.left e.right v hv

/-- No closure under external countable sequences is asserted of D. -/
structure Tables (M N : Z) (π : Z → Z) (θ Θ : Ord)
    (D E : Ord → Z) (T : Z) : Prop extends Height M N π θ Θ where
  code : T ∈ M
  image_code : π T = table Θ E
  inside : ∀ i < θ, D i ∈ M
  stage : ∀ i < θ, π (D i) = E (up π i)

theorem tables_exist (e : Height M N π θ Θ) (h : Named M π (table Θ E)) :
    ∃ (D : Ord → Z) (T : Z), Tables M N π θ Θ D E T := by
  have read (i : Ord) (hi : i < θ) : Named M π (E (up π i)) :=
    e.graph (A := Θ.toZFSet) (f := fun x => E x.rank) h (e.mem hi)
      (by rw [e.ord (e.mem hi)]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (e.below hi))
  classical
  let D (i : Ord) : Z := if hi : i < θ then (read i hi).choose else ∅
  obtain ⟨T,hT,ht⟩ := h
  refine ⟨D,T,e,hT,ht,?_,?_⟩
  · intro i hi
    unfold D
    rw [dite_eq_left hi]
    exact (read i hi).choose_spec.1
  · intro i hi
    unfold D
    rw [dite_eq_left hi]
    exact (read i hi).choose_spec.2

def Through (M T a x : Z) : Prop :=
  ∀ i ∈ a, ∀ u ∈ M, pair i u ∈ T → x ∈ u

theorem through_iff {x : Z} (h : a < θ) (inside : ∀ i < θ, D i ∈ M)
    (code : ∀ i < θ, ∀ y ∈ M, pair i.toZFSet y ∈ T ↔ y = D i) :
    Through M T a.toZFSet x ↔ ∀ i < a, x ∈ D i := by
  constructor
  · intro u i hi
    have hm := inside i (hi.trans h)
    exact u _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi) _ hm
      ((code i (hi.trans h) _ hm).mpr rfl)
  · intro u x' hx' y hy hp
    obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx'
    obtain rfl := (code i (hi.trans h) _ hy).mp hp
    exact u i hi

namespace Tables
variable (e : Tables M N π θ Θ D E T)
include e

theorem entry (i : Ord) (hi : i < θ) (y : Z) (hy : y ∈ M) :
    pair i.toZFSet y ∈ T ↔ y = D i := by
  rw [e.link (e.mem hi) hy e.code,e.image_code,e.ord (e.mem hi),table_iff (e.below hi),
    ← e.stage i hi]
  exact ⟨e.inj hy (e.inside _ hi),congrArg _⟩

theorem target (i : Ord) (hi : i < Θ) : E i ∈ N := by
  have ht : table Θ E ∈ N := e.image_code ▸ e.elem.maps e.code
  exact snd_in e.right (e.right _ ht ((table_iff hi).mpr rfl))

theorem through (ha : a < θ) {x : Z} (hx : x ∈ M) :
    (∀ i < a, x ∈ D i) ↔ ∀ i < up π a, π x ∈ E i := by
  have p : Expressible (fun W (v : Fin 3 → Z) => Through W (v 0) (v 1) (v 2)) := by
    unfold Through
    firstOrder
  let v := ![T,a.toZFSet,x]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact e.code
    · exact e.mem ha
    · exact hx
  have h : Through M T a.toZFSet x ↔ Through N (π T) (π a.toZFSet) (π x) :=
    p.transfer e.elem e.left e.right v hv
  rw [e.image_code,e.ord (e.mem ha),through_iff ha e.inside e.entry,
    through_iff (e.below ha) e.target (fun _ hi _ _ => table_iff hi)] at h
  exact h

theorem mem_iff (ha : a < θ) {x : Z} (hx : x ∈ M) :
    x ∈ D a ↔ π x ∈ E (up π a) := by
  rw [e.elem.mem hx (e.inside _ ha),e.stage a ha]

theorem limit_iff (ha : a < θ) (lim : IsSuccLimit a)
    (h : ∀ x : Z, x ∈ E (up π a) ↔ ∀ i < up π a, x ∈ E i) :
    ∀ x : Z, x ∈ D a ↔ ∀ i < a, x ∈ D i := by
  intro x
  have core (hx : x ∈ M) := (e.mem_iff ha hx).trans ((h _).trans (e.through ha hx).symm)
  exact ⟨fun hx => (core (e.left _ (e.inside _ ha) hx)).mp hx,
    fun hx => (core (e.left _ (e.inside _ (lim.pos.trans ha)) (hx _ lim.pos))).mpr hx⟩

theorem model (ha : a < θ) (h : ModelsZF (E (up π a))) : ModelsZF (D a) :=
  e.zf (e.inside a ha) (by rwa [e.stage a ha])

theorem same (ha : a < θ) (h : ∀ i : Ord, i < Θ ↔ i.toZFSet ∈ E (up π a))
    (i : Ord) : i < θ ↔ i.toZFSet ∈ D a :=
  e.toHeight.same (e.inside _ ha) (by rw [e.stage _ ha]; exact h) i

theorem descend {b : Ord} (ha : a < θ) (hb : b < θ) (h : E (up π b) ⊆ E (up π a)) :
    D b ⊆ D a := by
  apply (e.subset (e.inside _ hb) (e.inside _ ha)).mpr
  rwa [e.stage _ hb,e.stage _ ha]

theorem elemStage (ha : a < θ) : Elementary (fun _ => False) (D a) (E (up π a)) π := by
  rw [← e.stage a ha]
  exact Iteration.restriction e.elem e.left e.right (e.inside _ ha)

end Tables
end
end UniversalDet.Limit
