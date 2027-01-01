import Continuum.Products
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

variable {α : UniversalDet.Ord}
def preserving (M I R K C B H : Z) :=
  (poset M I R K I).sep fun E => (∀ x ∈ E, x ∈ B) ∧
    ∃ D ∈ space M K, pair E D ∈ marks M I R K ∧ ∀ a ∈ H, (a ∈ D ↔ a ∈ C)

theorem Keeps.between (p : Keeps C B H D E) (q : Keeps C B H U V) (l : V ⊆ E) :
    Keeps D E H U V := ⟨l,q.2.trans p.2.symm⟩

theorem Keeps.refl (C B H : Z) : Keeps C B H C B := ⟨fun _ i => i,rfl⟩

theorem Keeps.columns (k : Keeps C B H D E) (I R t u : Z) :
    compatibleColumns I R D H t u = compatibleColumns I R C H t u := by
  ext i
  rw [compatibleColumns,compatibleColumns,mem_sep,mem_sep]
  apply and_congr_right
  intro _
  constructor
  · intro v j hj l a ha h
    have p : a ∈ D ∩ H := k.2.symm ▸ mem_inter.mpr ⟨ha,h⟩
    exact v j hj l a (mem_inter.mp p).1 h
  intro v j hj l a ha h
  have p : a ∈ C ∩ H := k.2 ▸ mem_inter.mpr ⟨ha,h⟩
  exact v j hj l a (mem_inter.mp p).1 h

local notation "Q₀" => preserving M I R λ₀ C B H

namespace Arena
variable (d : Arena M I R κ)
include d

theorem preserving_iff : E ∈ Q₀ ↔ ∃ D, Stage M I R κ D E ∧ Keeps C B H D E := by
  rw [preserving,mem_sep]
  constructor
  · rintro ⟨_,s,D,_,a,w⟩
    refine ⟨D,d.mark_iff.mp a,fun _ p => s _ p,?_⟩
    ext x
    rw [mem_inter,mem_inter]
    exact ⟨fun ⟨k,h⟩ => ⟨(w _ h).mp k,h⟩,fun ⟨k,h⟩ => ⟨(w _ h).mpr k,h⟩⟩
  rintro ⟨D,v,s,k⟩
  refine ⟨v.cond,fun _ p => s p,D,in_space.mpr ⟨v.club.sub,v.club.mem⟩,v.mark,?_⟩
  intro a h
  have l : a ∈ D ∩ H ↔ a ∈ C ∩ H := by rw [k]
  simpa only [mem_inter,h,and_true] using l

theorem preserving_base (b : Stage M I R κ C B) (h : H ∈ λ₀) :
    Base M Q₀ (inclusion Q₀) := by
  have m := d.base.model
  have e : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      (∀ x ∈ v none, x ∈ v (some 0)) ∧ ∃ D ∈ v (some 1), pair (v none) D ∈ v (some 2) ∧
        ∀ a ∈ v (some 3), (a ∈ D ↔ a ∈ v (some 4))) := by firstOrder
  apply inclusion_base m
  exact e.sep m (d.poset_mem d.toBoard.all.1) ![B,space M λ₀,marks M I R λ₀,H,C] (by
    intro i; fin_cases i
    · exact b.split.body
    · exact m.power _ d.levels
    · exact d.marks_mem
    · exact m.trans _ d.levels h
    · exact b.club.mem)

theorem preserving_closed (b : Stage M I R κ C B) (w : α < κ) :
    OrdinalClosed M Q₀ (inclusion Q₀) α := by
  intro β l G m f r
  have k := l.trans_lt w
  have a := Ordinal.toZFSet_mem_toZFSet_iff.mpr k
  have o := isOrdinal_toZFSet β
  by_cases ne : β.toZFSet.Nonempty
  · have n : Nested M I R λ₀ β.toZFSet G := by
      refine ⟨d.small_level k,m,⟨fun _ i => prod_sub (fun _ h => h)
        (show Q₀ ⊆ P₀ by unfold preserving; exact sep_subset) (f.1 i),f.2⟩,?_⟩
      intro i j X Y x y
      obtain ⟨hi,hx⟩ := pair_mem_prod.mp (f.1 x)
      obtain ⟨hj,hy⟩ := pair_mem_prod.mp (f.1 y)
      rcases (o.mem hi).mem_trichotomous (o.mem hj) with u|rfl|u
      · exact .inr (below_iff.mp (r j hj i u Y hy X hx y x)).2.2
      · rw [isFunc_unique f x y]; exact .inl (fun _ v => v)
      exact .inl (below_iff.mp (r i hi j u X hx Y hy x y)).2.2
    have all : ∀ i D E, pair i E ∈ G → Stage M I R κ D E → Keeps C B H D E := by
      intro i D E p e
      obtain ⟨U,u,v⟩ := d.preserving_iff.mp (pair_mem_prod.mp (f.1 p)).2
      rw [Stage.unique d.toBoard e u]
      exact v
    obtain ⟨t,q⟩ := d.keep_limit n a b ne all
    have hb : bound M I R λ₀ β.toZFSet G ∈ Q₀ := d.preserving_iff.mpr ⟨_,t,q⟩
    exact ⟨_,hb,fun _ _ _ i p => below_iff.mpr ⟨hb,i,fun _ z => ((d.bound_iff n).mp z).2 _ _ p⟩⟩
  exact ⟨B,d.preserving_iff.mpr ⟨C,b,Keeps.refl _ _ _⟩,fun i hi => (ne ⟨i,hi⟩).elim⟩

end Arena

end
end CanonicalContinuum.Coding
