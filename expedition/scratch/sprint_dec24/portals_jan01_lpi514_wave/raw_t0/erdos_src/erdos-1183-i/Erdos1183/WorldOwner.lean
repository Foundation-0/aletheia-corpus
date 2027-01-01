import Erdos1183.WorldClaim

/-! Canonical original band for the old-mask bill. Two earlier
occurrences with a common slow label are incompatible. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {α : Type*} {R : α → Record} {g : Near.Schedule.Slot}
  {z q : P.Item S L}
variable [Fintype α] {ν : Law α} {K : P.KeysAt S g.1 g.2}
namespace Station
variable (v : Station P J S L R ν g K)
variable {h l₀ m₀ : List (P.Item S L)} {x y : ℕ}

theorem claim_cons :
    v.Claim (z::h) x i ↔ v.Claim h x i ∨ (x ∈ v.plan.sites h z ∧ z.val.1.i = i) := by
  constructor
  · rintro ⟨l₁,q,⟨r,hr⟩,hx,hi⟩
    cases r with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj hr
      exact Or.inr ⟨hx,hi⟩
    | cons k r =>
      exact Or.inl ⟨_,_,⟨r,(List.cons.inj hr).2⟩,hx,hi⟩
  rintro (⟨l₁,q,⟨r,rfl⟩,hx,hi⟩|⟨hx,hi⟩)
  · exact ⟨_,_,⟨z::r,rfl⟩,hx,hi⟩
  exact ⟨_,_,⟨[],rfl⟩,hx,hi⟩

theorem unique_claim (hx : v.Claim h x i) (hy : v.Claim h y j)
    (he : P.baseName x = P.baseName y) : x = y ∧ i = j := by
  induction h with
  | nil =>
    obtain ⟨_,_,⟨r,hr⟩,_⟩ := hx
    simp at hr
  | cons z h ih =>
    rcases v.claim_cons.mp hx with hx|⟨hx,hi⟩ <;>
      rcases v.claim_cons.mp hy with hy|⟨hy,hj⟩
    · exact ih hx hy
    · obtain ⟨_,_,ho,hx,_⟩ := hx
      exact False.elim (v.separated hy hx ho.member he.symm)
    · obtain ⟨_,_,ho,hy,_⟩ := hy
      exact False.elim (v.separated hx hy ho.member he)
    exact ⟨v.within_one hx hy he,hi.symm.trans hj⟩

theorem origin_of (hx : v.Claim h x i) : v.origin h x = i := by
  have h' : ∃ j, v.Claim h x j := ⟨_,hx⟩
  rw [origin,dite_eq_left h']
  exact (v.unique_claim h'.choose_spec hx rfl).2

theorem grown (h : List (P.Item S L)) (x : ℕ) : 2 ≤ v.origin h x := by
  by_cases hx : ∃ i, v.Claim h x i
  · obtain ⟨i,hi⟩ := hx
    rw [v.origin_of hi]
    obtain ⟨_,z,_,_,rfl⟩ := hi
    have := z.good.active
    have := P.large
    omega
  rw [origin,dite_eq_right hx]

theorem owner (hx : x ∈ priorScope v.plan.sites h) :
    v.Claim h x (v.origin h x) ∧ x ∈ S ∧ v.origin h x ∈ L := by
  obtain ⟨l₁,z,ho,he⟩ := prior_occurs hx
  have hh : v.Claim h x z.val.1.i := ⟨_,_,ho,he,rfl⟩
  obtain ⟨_,a,rfl,_⟩ := v.listed_site he
  rw [v.origin_of hh]
  exact ⟨hh,z.good.covers _,z.member⟩

theorem distinct (h : List (P.Item S L)) : Set.InjOn P.baseName ↑(priorScope v.plan.sites h) :=
  fun _ hx _ hy he => (v.unique_claim (v.owner hx).1 (v.owner hy).1 he).1

end Station
end World
end
end Erdos1183
