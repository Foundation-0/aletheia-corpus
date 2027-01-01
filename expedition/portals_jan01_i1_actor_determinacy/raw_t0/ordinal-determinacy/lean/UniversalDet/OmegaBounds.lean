import UniversalDet.OmegaChoice
import UniversalDet.OmegaWalk

/-!
# Simultaneous club hits below a larger ordinal

For fixed x below κ, fewer than κ indices have to be considered.
Internal choice gives a graph on x. Regularity bounds that graph.
-/
namespace UniversalDet.Omega
noncomputable section
open ZFSet Order
variable {W I G : Z} {κ α : Ord}

def Next (I J G x i t : Z) : Prop :=
  i ∈ I → ∃ C ∈ J, pair i C ∈ G ∧ x ∈ t ∧ t ∈ C

def Jump (I J G x y : Z) : Prop :=
  x ∈ y ∧ ∀ i ∈ x, ∃ t ∈ y, Next I J G x i t

def jumps (W : Z) (κ : Ord) (I G : Z) :=
  filterPairs (prod κ.toZFSet κ.toZFSet) (Jump I (subsets W κ) G)

theorem Clubs.nexts (c : Clubs W κ I G) (m : ModelsZFC W) (b : Big W κ) (lt : α < κ) :
    ∃ f ∈ W, IsFunc α.toZFSet κ.toZFSet f ∧
      ∀ i ∈ α.toZFSet, ∀ t, pair i t ∈ f → Next I (subsets W κ) G α.toZFSet i t := by
  let J := subsets W κ
  let R := filterPairs (prod α.toZFSet κ.toZFSet) (Next I J G α.toZFSet)
  have ha := b.low m.1 lt
  have hr : R ∈ W := by
    let k := fun j : Fin 4 => some (some (some j))
    have code : Expressible (fun _ (v : Option (Option (Option (Fin 4))) → Z) =>
        Next (v (k 0)) (v (k 1)) (v (k 2)) (v (k 3)) (v (some none)) (v none)) := by
      unfold Next
      firstOrder
    obtain ⟨p,hp⟩ := code
    let v := ![I,J,G,α.toZFSet]
    have hv : InModel W v := by
      intro n; fin_cases n; exact c.index; exact b.subsets_mem m.1; exact c.mem; exact ha
    have a := m.1.product ha b.card.1
    apply m.1.filter a _ _ hv p
    intro x hx y hy z hz
    exact hp W m.1.trans (fun _ => False) (bindVar y (bindVar x (bindVar z v)))
      (((hv.cons (m.1.trans _ a hz)).cons hx).cons hy)
  have total : ∀ i ∈ α.toZFSet, ∃ t ∈ κ.toZFSet, pair i t ∈ R := by
    intro i hi
    by_cases l : i ∈ I
    · obtain ⟨C,e,_⟩ := c.fn.2 i l
      obtain ⟨t,ht,at',k⟩ := (c.club i l _ e).unbounded _ lt
      have u := Ordinal.toZFSet_mem_toZFSet_iff.mpr ht
      exact ⟨_,u,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,u⟩,fun _ =>
        ⟨C,(pair_mem_prod.mp (c.fn.1 e)).2,e,Ordinal.toZFSet_mem_toZFSet_iff.mpr at',k⟩⟩⟩
    · have u := Ordinal.toZFSet_mem_toZFSet_iff.mpr lt
      exact ⟨_,u,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,u⟩,fun h => (l h).elim⟩⟩
  obtain ⟨f,hf,fn,sub⟩ := select m ha b.card.1 hr total
  exact ⟨f,hf,fn,fun _ _ _ e => (pair_filterPairs.mp (sub e)).2⟩

theorem Clubs.jumps_mem (c : Clubs W κ I G) (m : ModelsZF W) (b : Big W κ) :
    jumps W κ I G ∈ W := by
  let k := fun j : Fin 3 => some (some (some j))
  have code : Expressible (fun _ (v : Option (Option (Option (Fin 3))) → Z) =>
      Jump (v (k 0)) (v (k 1)) (v (k 2)) (v (some none)) (v none)) := by
    unfold Jump Next
    firstOrder
  obtain ⟨p,hp⟩ := code
  let v := ![I,subsets W κ,G]
  have hv : InModel W v := by
    intro n; fin_cases n; exact c.index; exact b.subsets_mem m; exact c.mem
  have a := m.product b.card.1 b.card.1
  apply m.filter a _ _ hv p
  intro x hx y hy z hz
  exact hp W m.trans (fun _ => False) (bindVar y (bindVar x (bindVar z v)))
    (((hv.cons (m.trans _ a hz)).cons hx).cons hy)

theorem Clubs.jump (c : Clubs W κ I G) (m : ModelsZFC W) (b : Big W κ) :
    ∀ x ∈ κ.toZFSet, ∃ y ∈ κ.toZFSet, pair x y ∈ jumps W κ I G := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  obtain ⟨f,hf,fn,k⟩ := c.nexts m b ha
  obtain ⟨d,hd,h⟩ := b.reg a ha f hf fn
  let y := succ (max a d)
  have hy := Ordinal.toZFSet_mem_toZFSet_iff.mpr ((b.limit m.1).succ_lt (max_lt ha hd))
  have ay : a < y := (le_max_left a d).trans_lt (lt_succ _)
  refine ⟨_,hy,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hx,hy⟩,
    Ordinal.toZFSet_mem_toZFSet_iff.mpr ay,?_⟩⟩
  intro i hi
  obtain ⟨t,e,_⟩ := fn.2 i hi
  obtain ⟨z,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp (pair_mem_prod.mp (fn.1 e)).2
  have zd : z ≤ d := by
    by_contra! bad
    exact ZFSet.mem_irrefl _ (h i hi _ e (Ordinal.toZFSet_mem_toZFSet_iff.mpr bad))
  have zy : z < y := (zd.trans (le_max_right a d)).trans_lt (lt_succ _)
  exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr zy,k i hi _ e⟩

end
end UniversalDet.Omega
