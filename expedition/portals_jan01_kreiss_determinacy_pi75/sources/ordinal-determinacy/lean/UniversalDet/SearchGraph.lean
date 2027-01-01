import UniversalDet.SearchRecursive

/-! Separation yields the full enumeration graph, independent of any
external countable sequences. -/
namespace UniversalDet.Search.Code
noncomputable section
variable {M C Ω X D : Z} {c : Parameters} {w : Ground M c}

def EnumTest (M : Z) (v : Option (Fin 12) → Z) :=
  ∃ n ∈ v (some 9), ∃ s ∈ M, ∃ u ∈ M, ∃ b ∈ M, ∃ y ∈ v (some 0),
    v none = ZFSet.pair b y ∧ b = ZFSet.pair s u ∧
    ZFSet.IsFunc n (v (some 1)) s ∧ ZFSet.IsFunc n (v (some 4)) u ∧
    Run M (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4))
      (v (some 5)) (v (some 6)) (v (some 7)) (v (some 8)) (v (some 9))
      (v (some 10)) (v (some 11)) s u n y

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem enumTest_expressible : Expressible EnumTest := by
  unfold EnumTest Run Advance Succ Step TripleAt CanExtend Fills
  firstOrder

theorem Setup.schedule_in (a : Setup w C Ω) : enumGraph a.schedule ∈ M := by
  let v : Fin 12 → Z := ![c 11,c 1,c 0,C,Ω,RCode a.f,TCode a.f,PCode a.f,a.select.graph,
    omegaZ,natZ 0,playZ a.init]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact w.inside 11
    · exact w.inside 1
    · exact w.inside 0
    · exact a.club.member
    · exact a.hf.alphabet
    · exact a.hf.ordGraph
    · exact a.hf.nameGraph
    · exact a.hf.conditionGraph
    · exact a.select.member
    · exact w.model.omega_mem
    · exact natZ_mem w.model 0
    · exact a.inside
  let B := ZFSet.prod (nodeBound M (c 1) Ω) (c 11)
  have hB : B ∈ M := w.model.product
    (nodeBound_mem w.model (w.inside 1) a.hf.alphabet) (w.inside 11)
  have eq : enumGraph a.schedule = B.sep (fun z => EnumTest M (bindVar z v)) := by
    ext z
    rw [ZFSet.mem_sep]
    constructor
    · intro h
      obtain ⟨l,rfl⟩ := ZFSet.mem_range.mp h
      have hx := posZ_isFunc (l.map Prod.fst)
      have ho := posZ_isFunc (l.map Prod.snd)
      rw [List.length_map] at hx ho
      have sx := posZ_internal w.model (w.inside 1) (l.map Prod.fst)
      have su := posZ_internal w.model a.hf.alphabet (l.map Prod.snd)
      exact ⟨ZFSet.pair_mem_prod.mpr
        ⟨node_mem_bound w.model (w.inside 1) a.hf.alphabet l,a.enum_inside l⟩,
        natZ l.length,natZ_in_omega _,_,sx,_,su,_,w.model.ordered sx su,_,a.enum_inside l,
        rfl,rfl,hx,ho,a.run l⟩
    · rintro ⟨_,n,hn,s,_,u,_,b,_,y,_,eq,rfl,hx,ho,hrun⟩
      change z = ZFSet.pair (ZFSet.pair s u) y at eq
      change ZFSet.IsFunc n (c 1) s at hx
      change ZFSet.IsFunc n Ω u at ho
      obtain ⟨k,rfl⟩ := omegaZ_cases hn
      obtain ⟨x,lenx,rfl⟩ := posZ_onto hx
      obtain ⟨d,hd,rfl⟩ := posZ_onto ho
      have len := lenx.trans hd.symm
      rw [eq,← nodeZ_zip len,enumGraph_iff]
      apply a.run_unique
      unfold Setup.runAt
      rw [List.map_fst_zip len.le,List.map_snd_zip len.ge,List.length_zip,lenx,hd,min_self]
      exact hrun
  rw [eq]
  exact enumTest_expressible.sep w.model hB v hv

theorem cut_play (x : Play (El X)) (n : ℕ) {s : Z} :
    Cut X (natZ n) (playZ x) s ↔ posZ (prefixAt x n) = s := by
  constructor
  · rintro ⟨hf,h⟩
    obtain ⟨l,len,rfl⟩ := posZ_onto hf
    apply congrArg posZ
    apply List.ext_getElem
    · rw [prefix_length,len]
    · intro i _ hi
      simp only [prefixAt,List.getElem_ofFn]
      exact Subtype.ext ((at_nat _ _).mp (h _ (posZ_at l i hi)))
  · rintro rfl
    refine ⟨by simpa only [prefix_length] using posZ_isFunc (prefixAt x n),?_⟩
    intro z hz
    obtain ⟨i,_,rfl⟩ := (posZ_mem_iff _ _).mp hz
    simp only [prefixAt,List.getElem_ofFn]
    exact (at_nat _ _).mpr rfl

theorem lookup_play (m : ModelsZF M) (hx : X ∈ M) (ho : Ω ∈ M)
    (e : Enums X Ω D) (x : Play (El X)) (u : Play (El Ω)) (i : ℕ) (L : Z) :
    Lookup M X Ω (enumGraph e) (playZ x) (playZ u) (natZ i) L ↔
    playZ (e (prefixAt (fun n => (x n,u n)) i)) = L := by
  have eq : nodeZ (prefixAt (fun n => (x n,u n)) i) =
      ZFSet.pair (posZ (prefixAt x i)) (posZ (prefixAt u i)) := by
    simp [nodeZ,prefixAt,List.map_ofFn,Function.comp_def]
  rw [← enumGraph_iff,eq]
  constructor
  · rintro ⟨s,_,b,_,_,_,hs,hb,rfl,h⟩
    rw [(cut_play x i).mp hs,(cut_play u i).mp hb]
    exact h
  · intro h
    have sa := posZ_internal m hx (prefixAt x i)
    have sb := posZ_internal m ho (prefixAt u i)
    exact ⟨_,sa,_,sb,_,m.ordered sa sb,(cut_play _ _).mpr rfl,(cut_play _ _).mpr rfl,rfl,h⟩

end
end UniversalDet.Search.Code
