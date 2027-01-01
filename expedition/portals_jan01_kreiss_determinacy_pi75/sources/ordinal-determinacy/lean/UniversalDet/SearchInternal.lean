import UniversalDet.SearchRound

/-! Both actual search trees, coded with ordinal witnesses, lie in the ground. -/
namespace UniversalDet.Search.Code
noncomputable section
variable {M Ω : Z} {c : Parameters}

def TreeTest (M : Z) (v : Option (Fin 15) → Z) :=
  ∃ n ∈ v (some 14), ∃ a ∈ M, ∃ b ∈ M,
    v none = ZFSet.pair a b ∧ ZFSet.IsFunc n (v (some 0)) a ∧ ZFSet.IsFunc n (v (some 2)) b ∧
    ∀ i ∈ n, Round M (v (some 0)) (v (some 1)) (v (some 2))
      (v (some 3)) (v (some 4)) (v (some 5)) (v (some 6))
      (v (some 7)) (v (some 8)) (v (some 9)) (v (some 10)) (v (some 11))
      (v (some 12)) (v (some 13)) (v (some 14)) a b i

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem test_expressible : Expressible TreeTest := by
  unfold TreeTest Round Earlier Scheduled Lookup Cut TripleAt Row3 Row5
  firstOrder

def codedPair (w : Ground M c) (f : Decoder Ω (c 0)) (e : Enums (c 1) Ω (c 0)) :
    PairTrees (El (c 1)) (El Ω) (El Ω) :=
  renamePair f (pair (tbl w) (unname f e))

theorem internal_tree (w : Ground M c) (f : Decoder Ω (c 0)) (hf : InternalDecoder M f)
    (e : Enums (c 1) Ω (c 0)) (he : enumGraph e ∈ M) (s : Bool) :
    treeZ (renameTree f (searchTree (tbl w) (unname f e) s)) ∈ M := by
  let v : Fin 15 → Z := ![c 1,c 0,Ω,RCode f,TCode f,PCode f,enumGraph e,
    c 2,c 3,c 4,c 5,c 6,c (signIndex s),c 9,omegaZ]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact w.inside 1
    · exact w.inside 0
    · exact hf.alphabet
    · exact hf.ordGraph
    · exact hf.nameGraph
    · exact hf.conditionGraph
    · exact he
    · exact w.inside 2
    · exact w.inside 3
    · exact w.inside 4
    · exact w.inside 5
    · exact w.inside 6
    · exact w.inside (signIndex s)
    · exact w.inside 9
    · exact w.model.omega_mem
  let T := renameTree f (searchTree (tbl w) (unname f e) s)
  have test (l : Stems (c 1) Ω) : l ∈ T ↔ ∀ i ∈ natZ l.length,
      Round M (c 1) (c 0) Ω (RCode f) (TCode f) (PCode f) (enumGraph e)
        (c 2) (c 3) (c 4) (c 5) (c 6) (c (signIndex s)) (c 9) omegaZ
        (posZ (l.map Prod.fst)) (posZ (l.map Prod.snd)) i := by
    unfold T
    rw [renamed_at]
    constructor
    · intro h i hi
      obtain ⟨n,hn,rfl⟩ := natZ_cases hi
      exact (round_iff w f hf.alphabet e he l hn s).mpr (h n hn)
    · intro h n hn
      exact (round_iff w f hf.alphabet e he l hn s).mp (h _ (natZ_lt.mpr hn))
  have eq : treeZ T = (nodeBound M (c 1) Ω).sep (fun z => TreeTest M (bindVar z v)) := by
    ext z
    rw [ZFSet.mem_sep]
    constructor
    · intro hz
      obtain ⟨⟨l,hl⟩,rfl⟩ := ZFSet.mem_range.mp hz
      have hx := posZ_isFunc (l.map Prod.fst)
      have ho := posZ_isFunc (l.map Prod.snd)
      rw [List.length_map] at hx ho
      exact ⟨node_mem_bound w.model (w.inside 1) hf.alphabet l,natZ l.length,natZ_in_omega _,
        _,posZ_internal w.model (w.inside 1) _,_,posZ_internal w.model hf.alphabet _,
        rfl,hx,ho,(test l).mp hl⟩
    · rintro ⟨_,n,hn,a,_,b,_,eq,ha,hb,h⟩
      change z = ZFSet.pair a b at eq
      change ZFSet.IsFunc n (c 1) a at ha
      change ZFSet.IsFunc n Ω b at hb
      obtain ⟨k,rfl⟩ := omegaZ_cases hn
      obtain ⟨x,hx,rfl⟩ := posZ_onto ha
      obtain ⟨u,hu,rfl⟩ := posZ_onto hb
      have len := hx.trans hu.symm
      rw [eq,← nodeZ_zip len,mem_treeZ,test,List.map_fst_zip len.le,List.map_snd_zip len.ge,
        List.length_zip,hx,hu,min_self]
      exact h
  change treeZ T ∈ M
  rw [eq]
  exact test_expressible.sep w.model (nodeBound_mem w.model (w.inside 1) hf.alphabet) v hv

theorem internal_pair (w : Ground M c) (f : Decoder Ω (c 0)) (hf : InternalDecoder M f)
    (e : Enums (c 1) Ω (c 0)) (he : enumGraph e ∈ M) :
    TreePairIn M (codedPair w f e) :=
  ⟨internal_tree w f hf e he true,internal_tree w f hf e he false⟩

end
end UniversalDet.Search.Code
