import UniversalDet.IterationAutomorphism
import Mathlib.Logic.Equiv.Fin.Basic

/-! The coordinate automorphism interchanges the two conflicting
*values* at each argument. This preserves the domain exactly.
No well-ordering of the set of values is needed. -/
namespace UniversalDet.Iteration
noncomputable section

variable {X Y : Type*} {A B C D L : Graph X Y} {x : X} {y z : Y}

open Classical in
def flipAt (A B : Graph X Y) (x : X) : Y ≃ Y :=
  if h : (∃ y, (x,y) ∈ A) ∧ (∃ z, (x,z) ∈ B) then Equiv.swap h.1.choose h.2.choose
  else Equiv.refl _

def switches (A B C : Graph X Y) : Graph X Y :=
  {e | (e.1,flipAt A B e.1 e.2) ∈ C}

theorem flip_twice : flipAt A B x (flipAt A B x y) = y := by
  classical
  unfold flipAt
  split
  · exact Equiv.swap_apply_self _ _ _
  · rfl

theorem flip_left (ha : Single A) (hb : Single B)
    (hy : (x,y) ∈ A) (hz : (x,z) ∈ B) : flipAt A B x y = z := by
  classical
  have h : (∃ y, (x,y) ∈ A) ∧ (∃ z, (x,z) ∈ B) := ⟨⟨_,hy⟩,_,hz⟩
  unfold flipAt
  rw [dite_eq_left h]
  have eq := ha _ _ _ hy h.1.choose_spec
  have eq' := hb _ _ _ hz h.2.choose_spec
  rw [eq,eq',Equiv.swap_apply_left]

theorem flip_right (ha : Single A) (hb : Single B)
    (hy : (x,y) ∈ A) (hz : (x,z) ∈ B) : flipAt A B x z = y := by
  rw [← flip_left ha hb hy hz,flip_twice]

theorem flip_or (y : Y) : flipAt A B x y = y ∨ (x,flipAt A B x y) ∈ A ∨ (x,flipAt A B x y) ∈ B := by
  classical
  unfold flipAt
  split
  next h =>
    by_cases he : y = h.1.choose
    · rw [he,Equiv.swap_apply_left]
      exact Or.inr (Or.inr h.2.choose_spec)
    by_cases he' : y = h.2.choose
    · rw [he',Equiv.swap_apply_right]
      exact Or.inr (Or.inl h.1.choose_spec)
    exact Or.inl (Equiv.swap_apply_of_ne_of_ne he he')
  · exact Or.inl rfl

theorem switched : (x,flipAt A B x y) ∈ switches A B C ↔ (x,y) ∈ C := by
  change (x,flipAt A B x (flipAt A B x y)) ∈ C ↔ _
  rw [flip_twice]

theorem switch_twice : switches A B (switches A B C) = C := by
  ext ⟨x,y⟩
  exact switched

theorem switch_sub : switches A B C ⊆ switches A B D ↔ C ⊆ D := by
  constructor
  · intro h e he
    exact switched.mp (h (switched.mpr he))
  · exact fun h _ he => h he

theorem switch_domain : domain (switches A B C) = domain C := by
  ext x
  exact ⟨fun ⟨_,h⟩ => ⟨_,h⟩,fun ⟨_,h⟩ => ⟨_,switched.mpr h⟩⟩

theorem switch_allowed (ha : A ⊆ L) (hb : B ⊆ L) (hc : C ⊆ L) :
    switches A B C ⊆ L := by
  rintro ⟨x,y⟩ hy
  change (x,flipAt A B x y) ∈ C at hy
  have h := flip_or (A := A) (B := B) (x := x) (flipAt A B x y)
  rw [flip_twice] at h
  rcases h with h|h|h
  · rw [h]
    exact hc hy
  · exact ha h
  · exact hb h

theorem switch_single (hc : Single C) : Single (switches A B C) := by
  intro x a b ha hb
  apply (flipAt A B x).injective
  exact hc x _ _ ha hb

theorem switch_agree (ha : Single A) (hb : Single B) : Agree (switches A B A) B := by
  intro x y z hy hz
  change (x,flipAt A B x y) ∈ A at hy
  exact flip_twice.symm.trans (flip_left ha hb hy hz)

/-- Relational version of the transposition, used in formulas. -/
def Swapped (A B C : Graph X Y) (x : X) (y : Y) : Prop :=
  (∃ a b, (x,a) ∈ A ∧ (x,b) ∈ B ∧ ((x,a) ∈ C ∧ y = b ∨ (x,b) ∈ C ∧ y = a)) ∨
    ((x,y) ∈ C ∧ ¬ ∃ a b, (x,a) ∈ A ∧ (x,b) ∈ B ∧ (y = a ∨ y = b))

theorem flip_default (hn : ¬ ∃ a b, (x,a) ∈ A ∧ (x,b) ∈ B ∧ (y = a ∨ y = b)) :
    flipAt A B x y = y := by
  classical
  unfold flipAt
  split
  next h =>
    have ht := hn ∘ (fun e => ⟨_,_,h.1.choose_spec,h.2.choose_spec,e⟩)
    exact Equiv.swap_apply_of_ne_of_ne (fun e => ht (.inl e)) (fun e => ht (.inr e))
  · rfl

theorem swapped_iff (ha : Single A) (hb : Single B) :
    Swapped A B C x y ↔ (x,y) ∈ switches A B C := by
  change _ ↔ (x,flipAt A B x y) ∈ C
  constructor
  · rintro (⟨a,b,ha',hb',⟨h,rfl⟩|⟨h,rfl⟩⟩|⟨h,hn⟩)
    · rwa [flip_right ha hb ha' hb']
    · rwa [flip_left ha hb ha' hb']
    · rwa [flip_default hn]
  · intro h
    by_cases hn : ∃ a b, (x,a) ∈ A ∧ (x,b) ∈ B ∧ (y = a ∨ y = b)
    · obtain ⟨a,b,ha',hb',rfl|rfl⟩ := hn
      · rw [flip_left ha hb ha' hb'] at h
        exact .inl ⟨_,_,ha',hb',.inr ⟨h,rfl⟩⟩
      · rw [flip_right ha hb ha' hb'] at h
        exact .inl ⟨_,_,ha',hb',.inl ⟨h,rfl⟩⟩
    · rw [flip_default hn] at h
      exact .inr ⟨h,hn⟩

namespace Frame
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z}

theorem global_valid (A : T.Presentation) (tower : ∀ j, j < T.endPt →
    ∀ g, g ∈ T.worlds → Row (T.small j g)) (p : P) {i : Ord} (hi : i < T.endPt)
    {g : Set P} (hg : g ∈ T.worlds) : T.ok i g (T.entries p i g) := by
  by_contra h
  have he := T.normal_default hg h
  rw [A.readNormal p i hi] at he
  change T.entries p i g = ∅ at he
  rw [he] at h
  have ed : domain (∅ : Graph Z Z) = ∅ := by ext; simp [domain]
  exact h ⟨fun _ _ _ hh => False.elim hh,Set.empty_subset _,ed.symm ▸ (tower i hi g hg).empty⟩

theorem same_name (A : T.Presentation) {p q : P} {i : Ord} (hi : i < T.endPt)
    (same : ∀ g ∈ T.worlds, T.entries p i g = T.entries q i g) : T.read p i = T.read q i := by
  have e : T.normal i (T.read p i) = T.normal i (T.read q i) := by
    ext a
    constructor
    · intro he
      refine ⟨he.1,he.2.1,fun g hg hag => ?_⟩
      have h := he.2.2 g hg hag
      change T.ok i g (T.entries p i g) ∧ _ ∈ T.entries p i g at h
      rw [same g hg] at h
      exact h
    · intro he
      refine ⟨he.1,he.2.1,fun g hg hag => ?_⟩
      have h := he.2.2 g hg hag
      change T.ok i g (T.entries q i g) ∧ _ ∈ T.entries q i g at h
      rw [← same g hg] at h
      exact h
  rwa [A.readNormal p i hi,A.readNormal q i hi] at e

end Frame
end
end UniversalDet.Iteration
