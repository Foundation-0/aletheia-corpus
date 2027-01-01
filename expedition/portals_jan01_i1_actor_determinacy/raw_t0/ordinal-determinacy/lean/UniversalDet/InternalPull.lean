import UniversalDet.TreeCodes

/-! Membership in the ZF universe of the two syntactic pullbacks. -/
namespace UniversalDet
noncomputable section
open ZFSet Descriptive
variable {W X Y U : Z}

/-- Candidate bound contains many relations, including nonfunctions.
The defining test cuts down to synchronized finite histories. -/
def nodeBound (W X U : Z) : Z :=
  prod ((prod omegaZ X).powerset ∩ W) ((prod omegaZ U).powerset ∩ W)

theorem nodeBound_mem (m : ModelsZF W) (hx : X ∈ W) (hu : U ∈ W) :
    nodeBound W X U ∈ W :=
  m.product (m.power _ (m.product m.omega_mem hx)) (m.power _ (m.product m.omega_mem hu))

theorem pos_subset (l : List (Letter X)) : posZ l ⊆ prod omegaZ X := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (posZ_mem_iff l z).mp hz
  exact pair_mem_prod.mpr ⟨natZ_in_omega i,l[i].property⟩

theorem node_mem_bound (m : ModelsZF W) (hx : X ∈ W) (hu : U ∈ W)
    (l : List (Letter X × Letter U)) : nodeZ l ∈ nodeBound W X U :=
  pair_mem_prod.mpr
    ⟨mem_inter.mpr ⟨mem_powerset.mpr (pos_subset _),posZ_internal m hx _⟩,
     mem_inter.mpr ⟨mem_powerset.mpr (pos_subset _),posZ_internal m hu _⟩⟩

def inverseTest (D : Z) (v : Option (Fin 6) → Z) :=
  ∃ n ∈ v (some 0), ∃ s ∈ D, ∃ u ∈ D, ∃ t ∈ D,
    v none = pair s u ∧ IsFunc n (v (some 3)) u ∧
    PushRel (v (some 1)) (v (some 2)) (v (some 4)) n s t ∧
    pair t u ∈ v (some 5)

theorem test_expressible : Expressible inverseTest := by
  unfold inverseTest PushRel
  firstOrder

theorem internal_pull (m : ModelsZF W) (hx : X ∈ W) (hy : Y ∈ W) (hu : U ∈ W)
    (f : Letter X → Letter Y) (hf : letterZ f ∈ W)
    (T : tree (Letter Y × Letter U)) (ht : treeZ T ∈ W) :
    treeZ (pull f T) ∈ W := by
  let v : Fin 6 → Z := ![omegaZ,X,Y,U,letterZ f,treeZ T]
  have hv : InModel W v := by
    intro i
    fin_cases i
    · exact m.omega_mem
    · exact hx
    · exact hy
    · exact hu
    · exact hf
    · exact ht
  have eq : treeZ (pull f T) = (nodeBound W X U).sep
      (fun z => inverseTest W (bindVar z v)) := by
    ext z
    rw [mem_sep]
    constructor
    · intro hz
      obtain ⟨⟨l,hl⟩,rfl⟩ := ZFSet.mem_range.mp hz
      let a := l.map Prod.fst
      let b := l.map Prod.snd
      have e : b.length = a.length := by simp [a,b]
      have h1 : IsFunc (natZ a.length) U (posZ b) := by rw [← e]; exact posZ_isFunc b
      have hp := (mem_treeZ T (pushNode f l)).mpr hl
      rw [nodeZ_push] at hp
      exact ⟨node_mem_bound m hx hu l,natZ a.length,natZ_in_omega _,
        _,posZ_internal m hx a,_,posZ_internal m hu b,_,posZ_internal m hy (a.map f),
        rfl,h1,push_graph f a,hp⟩
    · rintro ⟨_,n,hn,s,_,u,_,t,_,he,hu',hrel,hT⟩
      change z = pair s u at he
      change IsFunc n U u at hu'
      change PushRel X Y (letterZ f) n s t at hrel
      change pair t u ∈ treeZ T at hT
      obtain ⟨k,rfl⟩ := omegaZ_cases hn
      obtain ⟨a,ha,rfl⟩ := posZ_onto hrel.1
      obtain ⟨b,hb,rfl⟩ := posZ_onto hu'
      have eq := ha.trans hb.symm
      have map_eq := push_graph_unique f a (t := t) (by rw [ha]; exact hrel)
      rw [he, ← nodeZ_zip eq, mem_treeZ]
      change pushNode f (a.zip b) ∈ T
      rw [← mem_treeZ,nodeZ_push,List.map_fst_zip eq.le,List.map_snd_zip eq.ge,map_eq]
      exact hT
  rw [eq]
  exact test_expressible.sep m (nodeBound_mem m hx hu) v hv

def TreePairIn (W : Z) {V : Z} (t : PairTrees (Letter X) (Letter U) (Letter V)) :=
  treeZ t.positive ∈ W ∧ treeZ t.negative ∈ W

theorem TreePairIn.inverse {V : Z} {t : PairTrees (Letter Y) (Letter U) (Letter V)}
    (h : TreePairIn W t) (m : ModelsZF W) (hx : X ∈ W) (hy : Y ∈ W)
    (hu : U ∈ W) (hv : V ∈ W)
    (f : Letter X → Letter Y) (hf : letterZ f ∈ W) :
    TreePairIn W (t.inverse f) :=
  ⟨internal_pull m hx hy hu f hf _ h.1,internal_pull m hx hy hv f hf _ h.2⟩
end
end UniversalDet
