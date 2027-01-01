import Continuum.CompleteFront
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

def through (i : Z) := insert i i

def bounded (I K i t : Z) :=
  ∀ j ∈ I, ∀ a ∈ K, pair j a ∈ t → (a = i ∨ a ∈ i)

def Early (C i L : Z) := (∀ a ∈ L, a ∈ C) ∧ ∀ a ∈ C, (a ∈ L ↔ a = i ∨ a ∈ i)

def Done (P S I K F Y Z' T W i B : Z) :=
  ∃ C ∈ Y, pair B C ∈ Z' ∧ ∃ L ∈ Y, Early C i L ∧
    ∀ t ∈ F, bounded I K i t → ∀ u ∈ F, bounded I K i u → Entry P S K T W I L i B t u

def milestones (M I R K T W : Z) :=
  (prod K (poset M I R K I)).sep fun z =>
    ∃ i ∈ K, ∃ B ∈ poset M I R K I, z = pair i B ∧
      Done (poset M I R K I) (inclusion (poset M I R K I)) I K (space M (prod I K))
        (space M K) (marks M I R K) T W i B

theorem early_iff : Early C i L ↔ L = C ∩ through i := by
  constructor
  · rintro ⟨s,v⟩
    ext a
    rw [mem_inter,through,mem_insert_iff]
    exact ⟨fun h => ⟨s _ h,(v _ (s _ h)).mp h⟩,fun h => (v _ h.1).mpr h.2⟩
  rintro rfl
  exact ⟨fun _ h => (mem_inter.mp h).1,fun _ h =>
    mem_inter.trans ((and_iff_right h).trans mem_insert_iff)⟩

theorem bounded_iff (k : i ∈ K) (o : K.IsOrdinal) :
    t ∈ assignments M I (through i) ↔ t ∈ space M (prod I K) ∧ bounded I K i t := by
  have s : through i ⊆ K := by
    intro a ha
    exact (mem_insert_iff.mp ha).elim (fun h => h.symm ▸ k) (fun h => o.isTransitive _ k h)
  constructor
  · intro a
    obtain ⟨h,m⟩ := in_space.mp a
    exact ⟨in_space.mpr ⟨fun _ v => prod_sub (fun _ p => p) s (h v),m⟩,
      fun _ _ _ _ v => mem_insert_iff.mp (pair_mem_prod.mp (h v)).2⟩
  rintro ⟨a,b⟩
  obtain ⟨h,m⟩ := in_space.mp a
  refine in_space.mpr ⟨?_,m⟩
  intro x hx
  obtain ⟨j,hj,y,hy,rfl⟩ := mem_prod.mp (h hx)
  exact pair_mem_prod.mpr ⟨hj,mem_insert_iff.mpr (b _ hj _ hy hx)⟩

namespace Arena
variable (d : Arena M I R κ)
include d

theorem through_level (h : i ∈ λ₀) : through i ∈ λ₀ ∧ (through i).Nonempty ∧ ¬Limit.NoLast (through i) := by
  obtain ⟨α,a,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
  refine ⟨?_,⟨_,mem_insert _ _⟩,?_⟩
  · rw [through,← Ordinal.toZFSet_add_one]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((d.big.limit d.base.model).succ_lt a)
  intro v
  obtain ⟨y,hy,k⟩ := v.2 _ (mem_insert _ _)
  rcases mem_insert_iff.mp hy with rfl|t
  · exact mem_irrefl _ k
  exact mem_irrefl _ ((isOrdinal_toZFSet α).isTransitive _ t k)

theorem milestone_iff (h : i ∈ λ₀) (b : Stage M I R κ C B) :
    pair i B ∈ milestones M I R λ₀ T W ↔ Complete M I R λ₀ λ₀ T W (through i) i C B := by
  have u := (d.through_level h).1
  constructor
  · intro p
    obtain ⟨_,_,_,_,_,e,D,_,m,L,_,l,f⟩ := mem_sep.mp p
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    have eq := Stage.unique d.toBoard b (d.mark_iff.mp m)
    subst D
    rw [early_iff.mp l] at f
    intro t ht z hz
    obtain ⟨a,k⟩ := (bounded_iff h d.ordinal).mp ht
    obtain ⟨c,q⟩ := (bounded_iff h d.ordinal).mp hz
    exact (d.entry_iff b u a c).mp (f _ a k _ c q)
  intro w
  have cm := b.club.mem
  have m := d.base.model
  have sub : C ∩ through i ⊆ λ₀ := fun _ p => b.club.sub (mem_inter.mp p).1
  refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨h,b.cond⟩,_,h,_,b.cond,rfl,C,
    in_space.mpr ⟨b.club.sub,cm⟩,b.mark,_,in_space.mpr ⟨sub,
      m.intersection cm (m.trans _ d.levels u)⟩,early_iff.mpr rfl,?_⟩
  intro t a k z c q
  exact (d.entry_iff b u a c).mpr (w _ ((bounded_iff h d.ordinal).mpr ⟨a,k⟩)
    _ ((bounded_iff h d.ordinal).mpr ⟨c,q⟩))

set_option maxHeartbeats 2000000 in
theorem milestones_mem (a : T ∈ M) (b : W ∈ M) : milestones M I R λ₀ T W ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 9) → Z) =>
      ∃ i ∈ v (some 0), ∃ B ∈ v (some 1), v none = pair i B ∧
        Done (v (some 1)) (v (some 2)) (v (some 3)) (v (some 0)) (v (some 4)) (v (some 5))
          (v (some 6)) (v (some 7)) (v (some 8)) i B) := by
    unfold Done Early bounded Entry IsBranch Task Decides Matches Opposite NoBit relates
    firstOrder
  have m := d.base.model
  have o := d.forcing d.toBoard.all.1
  exact e.sep m (m.product d.levels o.order.conditions)
    ![λ₀,P₀,S₀,I,F₀,space M λ₀,marks M I R λ₀,T,W] (by
      intro i; fin_cases i
      · exact d.levels
      · exact o.order.conditions
      · exact o.order.order
      · exact d.toBoard.all.1
      · exact d.frame.matrices
      · exact m.power _ d.levels
      · exact d.marks_mem
      · exact a
      · exact b)
end Arena

end
end CanonicalContinuum.Coding
