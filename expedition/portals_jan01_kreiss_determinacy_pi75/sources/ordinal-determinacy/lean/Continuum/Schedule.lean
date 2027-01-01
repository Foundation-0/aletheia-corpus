import Continuum.Task
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

variable {κ : UniversalDet.Ord} {p q r s T : Z}
local notation "λ₀" => κ.toZFSet
local notation "P₀" => poset M I R λ₀ I
local notation "S₀" => inclusion P₀

local notation "A₀" => prod I λ₀
local notation "L₀" => order I R λ₀
local notation "F₀" => space M A₀

variable {W Y : Z}
local notation "Q₀" => preserving M I R λ₀ C B H
local notation "U₀" => assignments M I H

def IsBranch (I L B t r : Z) :=
  (∀ y ∈ r, y ∈ B) ∧ ∀ y ∈ B, (y ∈ r ↔ ∀ i ∈ I, ∀ a ∈ L, (pair i a ∈ y ↔ pair i a ∈ t))

def Entry (P S X T W I L x B t u : Z) :=
  ∃ r ∈ P, ∃ s ∈ P, IsBranch I L B t r ∧ IsBranch I L B u s ∧ Task P S X T W L x t u r s

def schedule (P S X T W I L x Y U : Z) :=
  (prod (prod U U) Y).sep fun z => ∃ p ∈ prod U U, ∃ E ∈ Y,
    z = pair p E ∧ ∃ t ∈ U, ∃ u ∈ U, p = pair t u ∧ Entry P S X T W I L x E t u

theorem isBranch_iff : IsBranch I (C ∩ H) B t r ↔ r = branchAt I C B H t := by
  have k (y : Z) : (∀ i ∈ I, ∀ a ∈ C ∩ H, (pair i a ∈ y ↔ pair i a ∈ t)) ↔
      Matrix.Agree (prod I (C ∩ H)) y t := by
    constructor
    · intro v x hx
      obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp hx
      exact v _ hi _ ha
    exact fun v _ i _ a => v _ (pair_mem_prod.mpr ⟨i,a⟩)
  constructor
  · rintro ⟨u,v⟩
    ext y
    rw [branchAt_iff]
    exact ⟨fun h => ⟨u _ h,(k _).mp ((v _ (u _ h)).mp h)⟩,
      fun ⟨h,w⟩ => (v _ h).mpr ((k _).mpr w)⟩
  rintro rfl
  exact ⟨fun _ i => (branchAt_iff.mp i).1,fun _ i =>
    branchAt_iff.trans ((and_iff_right i).trans (k _).symm)⟩

theorem schedule_iff {P S : Z} : pair (pair t u) E ∈ schedule P S X T W I L x Y U ↔
    t ∈ U ∧ u ∈ U ∧ E ∈ Y ∧ Entry P S X T W I L x E t u := by
  constructor
  · intro a
    obtain ⟨_,_,_,_,e,y,_,ht,_,hu,z,p⟩ := mem_sep.mp a
    obtain ⟨rfl,rfl⟩ := pair_inj.mp y
    obtain ⟨rfl,rfl⟩ := pair_inj.mp z
    exact ⟨ht,hu,e,p⟩
  rintro ⟨ht,hu,e,p⟩
  have v := pair_mem_prod.mpr ⟨ht,hu⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨v,e⟩,_,v,_,e,rfl,t,ht,u,hu,rfl,p⟩

set_option maxHeartbeats 1500000 in
theorem schedule_mem {P S : Z} (o : Base M P S) (a : X ∈ M) (b : T ∈ M)
    (c : W ∈ M) (i : I ∈ M) (l : L ∈ M) (k : x ∈ M) (y : Y ∈ M) (u : U ∈ M) :
    schedule P S X T W I L x Y U ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 11) → Z) =>
      ∃ p ∈ v (some 0), ∃ E ∈ v (some 1), v none = pair p E ∧
        ∃ t ∈ v (some 2), ∃ u ∈ v (some 2), p = pair t u ∧
          Entry (v (some 3)) (v (some 4)) (v (some 5)) (v (some 6)) (v (some 7)) (v (some 8))
            (v (some 9)) (v (some 10)) E t u) := by
    unfold Entry IsBranch Task Decides Matches Opposite NoBit relates
    firstOrder
  have m := o.model
  have p := m.product u u
  exact e.sep m (m.product p y) ![prod U U,Y,U,P,S,X,T,W,I,L,x] (by
    intro j; fin_cases j
    · exact p
    · exact y
    · exact u
    · exact o.order.conditions
    · exact o.order.order
    · exact a
    · exact b
    · exact c
    · exact i
    · exact l
    · exact k)

namespace Arena
variable (d : Arena M I R κ)
include d

theorem entry_iff (b : Stage M I R κ C B) (h : H ∈ λ₀) (ht : t ∈ F₀) (hu : u ∈ F₀) :
    Entry P₀ S₀ X T W I (C ∩ H) x B t u ↔ TaskAt M I R λ₀ X T W H x C B t u := by
  constructor
  · rintro ⟨r,_,s,_,a,k,v⟩
    rw [isBranch_iff.mp a,isBranch_iff.mp k] at v
    exact v
  exact fun v => ⟨_,(d.branch b h ht).cond,_,(d.branch b h hu).cond,
    isBranch_iff.mpr rfl,isBranch_iff.mpr rfl,v⟩

theorem assignment (h : H ∈ λ₀) (k : t ∈ U₀) : t ∈ F₀ := by
  obtain ⟨a,b⟩ := in_space.mp k
  exact in_space.mpr ⟨fun _ i => prod_sub (fun _ r => r) (d.ordinal.subset_of_mem h) (a i),b⟩

end Arena

end
end CanonicalContinuum.Coding
