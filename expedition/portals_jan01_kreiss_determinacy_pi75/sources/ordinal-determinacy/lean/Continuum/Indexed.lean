import Continuum.Marks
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

structure Nested (M I R K H G : Z) : Prop where
  index : H ∈ M
  mem : G ∈ M
  fn : IsFunc H (poset M I R K I) G
  nested : ∀ {i j B E}, pair i B ∈ G → pair j E ∈ G → B ⊆ E ∨ E ⊆ B

def levelList (M I R K H G : Z) :=
  compose H (poset M I R K I) (space M K) G (marks M I R K)

def bundle (M I R K H G : Z) :=
  (prod (space M (prod I K)) (poset M I R K I)).sep fun z =>
    ∃ U ∈ space M (prod I K), ∃ B ∈ poset M I R K I, z = pair U B ∧
      (∃ i ∈ H, pair i B ∈ G) ∧ ∃ C ∈ space M K, pair B C ∈ marks M I R K ∧
        ∀ i ∈ I, ∀ a ∈ K, pair i a ∈ U ↔ a ∈ C

namespace Arena
variable (d : Arena M I R κ) (n : Nested M I R κ.toZFSet H G)
include d n

theorem levels_list : Omega.Clubs M κ H (levelList M I R λ₀ H G) := by
  have m := d.base.model
  refine ⟨n.index,m.compose_mem n.index (d.poset_mem d.toBoard.all.1) (m.power _ d.levels)
    n.mem d.marks_mem,compose_function n.fn d.marks_fn,?_⟩
  intro _ _ _ h
  obtain ⟨_,_,_,_,_,w⟩ := pair_mem_compose.mp h
  exact (d.mark_iff.mp w).club

theorem level_iff : pair i C ∈ levelList M I R λ₀ H G ↔
    ∃ B, pair i B ∈ G ∧ Stage M I R κ C B := by
  rw [levelList,pair_mem_compose]
  constructor
  · rintro ⟨_,_,B,_,v,w⟩
    exact ⟨B,v,d.mark_iff.mp w⟩
  rintro ⟨B,v,w⟩
  exact ⟨(pair_mem_prod.mp (n.fn.1 v)).1,in_space.mpr ⟨w.club.sub,w.club.mem⟩,
    _,w.cond,v,w.mark⟩

theorem bundle_mem : bundle M I R λ₀ H G ∈ M := by
  have m := d.base.model
  have e : Expressible (fun _ (v : Option (Fin 8) → Z) =>
      ∃ U ∈ v (some 0), ∃ B ∈ v (some 1), v none = pair U B ∧
        (∃ i ∈ v (some 2), pair i B ∈ v (some 3)) ∧
        ∃ C ∈ v (some 4), pair B C ∈ v (some 5) ∧
          ∀ i ∈ v (some 6), ∀ a ∈ v (some 7), pair i a ∈ U ↔ a ∈ C) := by firstOrder
  have p := d.poset_mem d.toBoard.all.1
  exact e.sep m (m.product d.frame.matrices p)
    ![F₀,P₀,H,G,space M λ₀,marks M I R λ₀,I,λ₀] (by
      intro i; fin_cases i
      · exact d.frame.matrices
      · exact p
      · exact n.index
      · exact n.mem
      · exact m.power _ d.levels
      · exact d.marks_mem
      · exact d.toBoard.all.1
      · exact d.levels)

theorem bundle_iff : pair U B ∈ bundle M I R λ₀ H G ↔
    ∃ i C, pair i B ∈ G ∧ Stage M I R κ C B ∧ U = prod I C := by
  constructor
  · intro v
    obtain ⟨_,_,s,_,_,e,⟨j,_,a⟩,C,c,q,w⟩ := mem_sep.mp v
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    refine ⟨j,C,a,d.mark_iff.mp q,?_⟩
    ext x
    by_cases hx : x ∈ A₀
    · obtain ⟨i,hi,z,hz,rfl⟩ := mem_prod.mp hx
      exact (w _ hi _ hz).trans (pair_mem_prod.trans (and_iff_right hi)).symm
    exact iff_of_false (fun v => hx ((in_space.mp s).1 v))
      (fun v => hx (prod_sub (fun _ i => i) (in_space.mp c).1 v))
  rintro ⟨i,C,v,b,rfl⟩
  have k := in_space.mpr ⟨b.split.cells,b.split.free⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨k,b.cond⟩,_,k,_,b.cond,rfl,
    ⟨i,(pair_mem_prod.mp (n.fn.1 v)).1,v⟩,C,in_space.mpr ⟨b.club.sub,b.club.mem⟩,b.mark,
    fun _ p _ _ => pair_mem_prod.trans (and_iff_right p)⟩

theorem chain : Chain M A₀ L₀ (bundle M I R λ₀ H G) := by
  refine ⟨d.frame,d.bundle_mem n,?_,?_⟩
  · intro U B a
    obtain ⟨_,_,_,b,rfl⟩ := (d.bundle_iff n).mp a
    exact b.split
  intro _ _ _ _ a b
  obtain ⟨_,_,x,_⟩ := (d.bundle_iff n).mp a
  obtain ⟨_,_,y,_⟩ := (d.bundle_iff n).mp b
  exact n.nested x y

end Arena

end
end CanonicalContinuum.Coding
