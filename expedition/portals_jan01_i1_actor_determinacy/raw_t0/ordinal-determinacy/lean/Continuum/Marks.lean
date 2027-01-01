import Continuum.Pairs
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

def marks (M I R K : Z) :=
  (prod (poset M I R K I) (space M K)).sep fun z =>
    ∃ B ∈ poset M I R K I, ∃ C ∈ space M K, z = pair B C ∧ Omega.Closed K C ∧
      ∃ U ∈ space M (prod I K),
        (∀ i ∈ I, ∀ a ∈ K, pair i a ∈ U ↔ a ∈ C) ∧
        SplitTest (prod I K) (order I R K) (space M (prod I K)) U B

theorem Stage.unique (d : Board M I R λ₀) (a : Stage M I R κ C B)
    (b : Stage M I R κ D B) : C = D :=
  ZFSet.ext fun _ =>
    ⟨fun p => club_sub a.club.sub b.club.sub a.split b.split d.nonempty (fun _ i => i) p,
     fun p => club_sub b.club.sub a.club.sub b.split a.split d.nonempty (fun _ i => i) p⟩

theorem Stage.mark (b : Stage M I R κ C B) : pair B C ∈ marks M I R λ₀ := by
  have c := in_space.mpr ⟨b.club.sub,b.club.mem⟩
  have f := b.split
  refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨b.cond,c⟩,_,b.cond,_,c,rfl,b.closed,_,
    in_space.mpr ⟨f.cells,f.free⟩,?_,fun _ v => f.matrices v,f.total,f.det⟩
  intro _ i _ _
  exact pair_mem_prod.trans (and_iff_right i)

namespace Arena
variable (d : Arena M I R κ)
include d

theorem mark_iff : pair B C ∈ marks M I R λ₀ ↔ Stage M I R κ C B := by
  refine ⟨?_,Stage.mark⟩
  intro h
  obtain ⟨_,_,a,_,k,e,c,U,hu,w,s,l,r⟩ := mem_sep.mp h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  have eq : U = prod I C := by
    ext x
    by_cases hx : x ∈ A₀
    · obtain ⟨i,hi,z,hz,rfl⟩ := mem_prod.mp hx
      exact (w _ hi _ hz).trans (pair_mem_prod.trans (and_iff_right hi)).symm
    exact iff_of_false (fun v => hx ((in_space.mp hu).1 v))
      (fun v => hx (prod_sub (fun _ i => i) (in_space.mp k).1 v))
  subst U
  exact ⟨(Omega.closed_iff (in_space.mp k).2).mp c,d.frame,(in_space.mp hu).2,
    (in_space.mp hu).1,(in_space.mp (mem_sep.mp a).1).2,fun _ v => s _ v,l,r⟩

theorem marks_mem : marks M I R λ₀ ∈ M := by
  have m := d.base.model
  have a := d.poset_mem d.toBoard.all.1
  have k : space M λ₀ ∈ M := m.power _ d.levels
  have e : Expressible (fun _ (v : Option (Fin 7) → Z) =>
      ∃ B ∈ v (some 0), ∃ C ∈ v (some 1), v none = pair B C ∧ Omega.Closed (v (some 2)) C ∧
        ∃ U ∈ v (some 3), (∀ i ∈ v (some 4), ∀ a ∈ v (some 2), pair i a ∈ U ↔ a ∈ C) ∧
          SplitTest (v (some 5)) (v (some 6)) (v (some 3)) U B) := by
    unfold SplitTest Matrix.Agree Past relates Omega.Closed Omega.Unbounded Limit.NoLast
    firstOrder
  exact e.sep m (m.product a k) ![P₀,space M λ₀,λ₀,F₀,I,A₀,L₀] (by
    intro i; fin_cases i
    · exact a
    · exact k
    · exact d.levels
    · exact d.frame.matrices
    · exact d.toBoard.all.1
    · exact d.frame.cells
    · exact d.frame.order)

theorem marks_fn : IsFunc P₀ (space M λ₀) (marks M I R λ₀) := by
  refine ⟨by unfold marks; exact sep_subset,?_⟩
  intro B a
  obtain ⟨C,c,b⟩ := club_iff.mp a
  have s : Stage M I R κ C B := ⟨c,b⟩
  exact ⟨C,s.mark,fun _ i => Stage.unique d.toBoard (d.mark_iff.mp i) s⟩

end Arena

end
end CanonicalContinuum.Coding
