import Continuum.Amalgamation
import Continuum.Chain
import UniversalDet.OmegaInter
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

open Classical in
def second (x : Z) := if h : ∃ b, ∃ i, pair i b = x then h.choose else (∅ : Z)

theorem second_pair (i a : Z) : second (pair i a) = a := by
  have h : ∃ b, ∃ j, pair j b = pair i a := ⟨a,i,rfl⟩
  rw [second,dite_eq_left h]
  obtain ⟨j,hj⟩ := h.choose_spec
  exact (pair_inj.mp hj).2

def prior (I R K x y : Z) :=
  ∃ i ∈ I, ∃ j ∈ I, ∃ a ∈ K, ∃ b ∈ K,
    x = pair i a ∧ y = pair j b ∧ relates R i j ∧ a ∈ b

def order (I R K : Z) := filterPairs (prod (prod I K) (prod I K)) (prior I R K)

theorem ordered : relates (order I R K) x y ↔ prior I R K x y := by
  rw [relates,order,pair_filterPairs]
  refine ⟨And.right,fun p => ⟨?_,p⟩⟩
  obtain ⟨_,i,_,j,_,a,_,b,rfl,rfl,_⟩ := p
  exact pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨i,a⟩,pair_mem_prod.mpr ⟨j,b⟩⟩

theorem cell_lt (p : relates (order I R K) (pair i a) (pair j b)) : relates R i j ∧ a ∈ b := by
  obtain ⟨_,_,_,_,_,_,_,_,e,f,u⟩ := ordered.mp p
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp f
  exact u

structure Board (M I R K : Z) : Prop where
  base : Base M I R
  nonempty : I.Nonempty
  antisymm : ∀ {i j}, relates R i j → relates R j i → i = j
  levels : K ∈ M
  ordinal : K.IsOrdinal

namespace Board
variable (d : Board M I R K)
include d

theorem frame : Frame M (prod I K) (order I R K) := by
  have q := d.base
  have m := q.model
  have cells := m.product q.order.conditions d.levels
  refine ⟨m,cells,?_,by unfold order filterPairs; exact sep_subset,?_,?_⟩
  · have h : Expressible (fun _ (v : Option (Option (Option (Fin 3))) → Z) =>
        prior (v (some (some (some 0)))) (v (some (some (some 1)))) (v (some (some (some 2))))
          (v (some none)) (v none)) := by
      unfold prior relates
      firstOrder
    obtain ⟨φ,e⟩ := h
    have v : InModel M ![I,R,K] := by
      intro n; fin_cases n; exact q.order.conditions; exact q.order.order; exact d.levels
    apply m.filter (m.product cells cells) _ _ v φ
    intro x hx y hy z hz
    exact e _ m.trans (fun _ => False) _ (((v.cons
      (m.trans _ (m.product cells cells) hz)).cons hx).cons hy)
  · intro x y z p r
    obtain ⟨i,hi,j,hj,a,ha,b,hb,rfl,rfl,u,v⟩ := ordered.mp p
    obtain ⟨l,_,k,hk,g,_,c,hc,e,rfl,s,t⟩ := ordered.mp r
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ordered.mpr ⟨i,hi,k,hk,a,ha,c,hc,rfl,rfl,q.chain u s,
      (d.ordinal.mem hc).isTransitive _ t v⟩
  apply Subrelation.wf _ (InvImage.wf second ZFSet.mem_wf)
  intro x y p
  obtain ⟨i,_,j,_,a,_,b,_,rfl,rfl,_,l⟩ := ordered.mp p
  change second (pair i a) ∈ second (pair j b)
  rw [second_pair,second_pair]
  exact l

omit d in
theorem time_lower (h : H.IsTransitive) : Lower (order I R K) (prod I H) := by
  intro x y hx l
  obtain ⟨i,hi,j,_,a,_,b,_,rfl,rfl,_,v⟩ := ordered.mp l
  exact pair_mem_prod.mpr ⟨hi,h _ (pair_mem_prod.mp hx).2 v⟩

omit d in
theorem column_lower (h : Lower R J) : Lower (order I R K) (prod J K) := by
  intro x y hx l
  obtain ⟨i,_,j,_,a,ha,b,_,rfl,rfl,p,_⟩ := ordered.mp l
  exact pair_mem_prod.mpr ⟨h (pair_mem_prod.mp hx).1 p,ha⟩

end Board

def compatibleColumns (I R C H t u : Z) :=
  I.sep fun i => ∀ j ∈ I, relates R j i → ∀ a ∈ C, a ∈ H → (pair j a ∈ t ↔ pair j a ∈ u)

namespace Board
variable (d : Board M I R K)
include d

theorem common (hc : C ∈ M) (h : H ∈ M) (ht : t ∈ M) (hu : u ∈ M) :
    compatibleColumns I R C H t u ∈ M ∧ Lower R (compatibleColumns I R C H t u) ∧
    (∀ J, J ⊆ I → Lower R J →
      (J ⊆ compatibleColumns I R C H t u ↔ Agree (prod J (C ∩ H)) t u)) := by
  have m := d.base.model
  have p := d.base.order.conditions
  refine ⟨?_,?_,?_⟩
  · have e : Expressible (fun _ (v : Option (Fin 6) → Z) =>
        ∀ j ∈ v (some 0), relates (v (some 1)) j (v none) → ∀ a ∈ v (some 2),
          a ∈ v (some 3) → (pair j a ∈ v (some 4) ↔ pair j a ∈ v (some 5))) := by
      unfold relates
      firstOrder
    exact e.sep m p ![I,R,C,H,t,u] (by
      intro n; fin_cases n; exact p; exact d.base.order.order; exact hc; exact h; exact ht; exact hu)
  · intro i j k l
    exact mem_sep.mpr ⟨d.base.left l,
      fun x hx a => (mem_sep.mp k).2 x hx (d.base.chain a l)⟩
  intro J s low
  constructor
  · intro a z hz
    obtain ⟨i,hi,b,hb,rfl⟩ := mem_prod.mp hz
    exact (mem_sep.mp (a hi)).2 i (s hi) (d.base.reflexive (s hi)) b
      (mem_inter.mp hb).1 (mem_inter.mp hb).2
  intro a i hi
  exact mem_sep.mpr ⟨s hi,fun j _ l b hb v =>
    a _ (pair_mem_prod.mpr ⟨low hi l,mem_inter.mpr ⟨hb,v⟩⟩)⟩

end Board

end
end CanonicalContinuum.Coding
