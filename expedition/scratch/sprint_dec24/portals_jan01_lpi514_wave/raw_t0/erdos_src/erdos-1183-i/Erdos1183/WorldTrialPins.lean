import Erdos1183.WorldRows

/-! A packed ordinary table has one new independent pin at every
program slot and legal key. Slots below J keep their old pins. -/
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
variable {w : (P.task J S L R).Space}

def install (p : Pins ι Y) (P : World) (S L : Finset ℕ) (J : ℕ) (R : α → Record) :
    Pins (ι ⊕ (P.task J S L R).Label) Y where
  field := Sum.elim p.field (fun q => .trial q.1.val.1 q.1.val.2)
  home := Sum.elim p.home (fun q => pickKey q.2)
  sign i x := .inl (p.sign i x)
  trial u l x := if hs : (u,l) ∈ (P.task J S L R).table then
    if hx : x ∈ S then .inr ⟨⟨(u,l),hs⟩,P.phase.key S u l ⟨x,hx⟩⟩ else .inl (p.trial u l x)
    else .inl (p.trial u l x)
  bits u x := (p.bits u x).map (injL _)
  hit := p.hit
  cost := p.cost

theorem installed (h : (u,l) ∈ (P.task J S L R).table) (hx : x ∈ S) :
    (p.install P S L J R).trial u l x =
      Sum.inr ⟨⟨(u,l),h⟩,P.phase.key S u l ⟨x,hx⟩⟩ := by
  simp only [install,dite_eq_left h,dite_eq_left hx]

theorem uninstalled (h : u < J) :
    (p.install P S L J R).trial u l x = Sum.inl (p.trial u l x) := by
  have hm : (u,l) ∉ (P.task J S L R).table :=
    fun he => h.not_ge (mem_program.mp (List.mem_toFinset.mp he)).1
  simp only [install,dite_eq_right hm]

theorem Valid.install (h : p.Valid P S A B D J V) :
    (p.install P S L J R).Valid P S A B D (nextEpoch J) V := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact fun i hi hu x hx => h.signs.tag _ hi hu _ hx
  · exact fun i hi hu x hx y hy he => congrArg Sum.inl (h.signs.eq i hi hu x hx y hy he)
  · intro u hu ht l hl x hx
    rcases lt_or_ge u J with hj|hj
    · rw [uninstalled hj]
      exact h.trials.tag _ hu hj _ hl _ hx
    rw [installed (table_entry R L hj ht hl) hx]
    exact ⟨rfl,(pick_spec (P.phase.key S u l ⟨x,hx⟩)).2⟩
  · intro u hu ht l hl x hx y hy he
    rcases lt_or_ge u J with hj|hj
    · rw [uninstalled hj,uninstalled hj,h.trials.eq _ hu hj _ hl _ hx _ hy he]
    have he' : P.phase.key S u l ⟨x,hx⟩ = P.phase.key S u l ⟨y,hy⟩ := Subtype.ext he
    rw [installed (table_entry R L hj ht hl) hx,installed (table_entry R L hj ht hl) hy,he']
  · intro u hu ht x hx k hk
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hk
    exact h.masks.tag _ hu ht _ hx _ hz
  intro u hu ht x hx y hy he
  obtain ⟨hb,hh⟩ := h.masks.eq _ hu ht _ hx _ hy he
  exact ⟨congrArg (Finset.map (injL _)) hb,hh⟩

end Pins
end World
end
end Erdos1183
