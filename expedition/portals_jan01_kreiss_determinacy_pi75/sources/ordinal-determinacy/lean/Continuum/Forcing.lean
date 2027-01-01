import Continuum.Cells
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

open UniversalDet.Omega

def active (I K J C : Z) := freeOn (prod I K) (prod J K) (prod I C)

def poset (M I R K J : Z) :=
  (space M (space M (prod I K))).sep fun B =>
    ∃ C ∈ space M K, Closed K C ∧ Split M (prod I K) (order I R K) (active I K J C) B

def inclusion (P : Z) := filterPairs (prod P P) fun x y => ∀ z ∈ x, z ∈ y

theorem below_iff {P : Z} : relates (inclusion P) x y ↔ x ∈ P ∧ y ∈ P ∧ x ⊆ y := by
  rw [relates,inclusion,pair_filterPairs,pair_mem_prod]
  exact ⟨fun ⟨⟨h,k⟩,s⟩ => ⟨h,k,fun _ p => s _ p⟩,fun ⟨h,k,s⟩ => ⟨⟨h,k⟩,fun _ p => s p⟩⟩

theorem inclusion_base {P : Z} (m : ModelsZF M) (p : P ∈ M) : Base M P (inclusion P) := by
  refine ⟨m,p,?_,by unfold inclusion filterPairs; exact sep_subset,
    fun _ h => below_iff.mpr ⟨h,h,fun _ v => v⟩,?_⟩
  · have e : Expressible (fun _ (v : Option (Option (Option (Fin 0))) → Z) =>
        ∀ z ∈ v (some none), z ∈ v none) := by firstOrder
    obtain ⟨φ,t⟩ := e
    have v : InModel M Fin.elim0 := fun i => Fin.elim0 i
    apply m.filter (m.product p p) _ _ v φ
    exact fun _ h _ k _ q => t _ m.trans (fun _ => False) _
      (((v.cons (m.trans _ (m.product p p) q)).cons h).cons k)
  intro u v w l k
  obtain ⟨a,_,e⟩ := below_iff.mp l
  obtain ⟨_,b,f⟩ := below_iff.mp k
  exact below_iff.mpr ⟨a,b,fun _ h => f (e h)⟩

theorem active_iff (hi : i ∈ I) (ha : a ∈ K) :
    pair i a ∈ active I K J C ↔ (i ∈ J → a ∈ C) := by
  rw [active,freeOn_mem,pair_mem_prod,pair_mem_prod,pair_mem_prod]
  simp only [hi,ha,true_and,and_true]
  tauto

theorem active_sub (h : C ⊆ K) : active I K J C ⊆ prod I K := by
  intro z hz
  rcases freeOn_mem.mp hz with ⟨v,_⟩|v
  · obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp v
    exact pair_mem_prod.mpr ⟨hi,h ha⟩
  exact v.1

theorem full_active (h : C ⊆ K) : active I K I C = prod I C := by
  ext z
  constructor
  · intro p
    obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp (active_sub h p)
    exact pair_mem_prod.mpr ⟨hi,(active_iff hi ha).mp p hi⟩
  intro p
  obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp p
  exact (active_iff hi (h ha)).mpr (fun _ => ha)

def SplitTest (A L F U B : Z) :=
  (∀ x ∈ B, x ∈ F) ∧ (∀ x ∈ F, ∃ y ∈ B, Agree U x y) ∧
    ∀ i ∈ A, i ∉ U → ∀ x ∈ B, ∀ y ∈ B, Past L U i x y → (i ∈ x ↔ i ∈ y)

def Test (I K J A L F W T B : Z) :=
  ∃ C ∈ T, Closed K C ∧ ∃ U ∈ F,
    (∀ i ∈ I, ∀ a ∈ K, pair i a ∈ U ↔ (i ∈ J → a ∈ C)) ∧
      SplitTest A L F U B ∧ B ∈ W

namespace Board
variable (d : Board M I R K)
include d

theorem active_mem (j : J ∈ M) (c : C ∈ M) : active I K J C ∈ M :=
  d.frame.free_mem (d.base.model.product j d.levels)
    (d.base.model.product d.base.order.conditions c)

theorem poset_mem (j : J ∈ M) : poset M I R K J ∈ M := by
  let A := prod I K
  let F := space M A
  let W := space M F
  let T := space M K
  let L := order I R K
  have m := d.base.model
  have f := d.frame
  have w : W ∈ M := m.power _ f.matrices
  have v : InModel M ![I,K,J,A,L,F,W,T] := by
    intro n; fin_cases n
    · exact d.base.order.conditions
    · exact d.levels
    · exact j
    · exact f.cells
    · exact f.order
    · exact f.matrices
    · exact w
    · exact m.power _ d.levels
  have e : Expressible (fun _ (a : Option (Fin 8) → Z) =>
      Test (a (some 0)) (a (some 1)) (a (some 2)) (a (some 3)) (a (some 4)) (a (some 5))
        (a (some 6)) (a (some 7)) (a none)) := by
    unfold Test SplitTest Matrix.Agree Past relates Omega.Closed Omega.Unbounded Limit.NoLast
    firstOrder
  have eq : poset M I R K J = W.sep (Test I K J A L F W T) := by
    ext B
    rw [poset,mem_sep,mem_sep]
    apply and_congr_right
    intro h
    constructor
    · rintro ⟨C,hc,k,b⟩
      exact ⟨C,hc,k,_,in_space.mpr ⟨b.cells,b.free⟩,fun _ i _ a => active_iff i a,
        ⟨fun _ q => b.matrices q,b.total,b.det⟩,h⟩
    rintro ⟨C,hc,k,U,hu,a,⟨s,t,p⟩,_⟩
    have q : U = active I K J C := by
      ext x
      by_cases y : x ∈ prod I K
      · obtain ⟨i,hi,z,hz,rfl⟩ := mem_prod.mp y
        exact (a _ hi _ hz).trans (active_iff hi hz).symm
      exact iff_of_false (fun r => y ((in_space.mp hu).1 r))
        (fun r => y (active_sub (in_space.mp hc).1 r))
    subst U
    exact ⟨C,hc,k,f,(in_space.mp hu).2,(in_space.mp hu).1,(in_space.mp h).2,
      fun _ r => s _ r,t,p⟩
  rw [eq]
  exact e.sep m w _ v

theorem forcing (j : J ∈ M) :
    Base M (poset M I R K J) (inclusion (poset M I R K J)) :=
  inclusion_base d.base.model (d.poset_mem j)

end Board

theorem pos_iff : B ∈ poset M I R K J ↔ ∃ C ∈ M, Closed K C ∧
    Split M (prod I K) (order I R K) (active I K J C) B := by
  constructor
  · intro p
    obtain ⟨C,c,h,b⟩ := (mem_sep.mp p).2
    exact ⟨C,(in_space.mp c).2,h,b⟩
  rintro ⟨C,c,h,b⟩
  exact mem_sep.mpr ⟨in_space.mpr ⟨b.matrices,b.body⟩,C,
    in_space.mpr ⟨fun _ p => h.1 _ p,c⟩,h,b⟩

theorem whole_iff : B ∈ poset M I R K I ↔ ∃ C ∈ M, Closed K C ∧
    Split M (prod I K) (order I R K) (prod I C) B := by
  rw [pos_iff]
  apply exists_congr
  intro C
  apply and_congr_right
  intro _
  apply and_congr_right
  intro h
  rw [full_active (show C ⊆ K from fun _ p => h.1 _ p)]

end
end CanonicalContinuum.Coding
