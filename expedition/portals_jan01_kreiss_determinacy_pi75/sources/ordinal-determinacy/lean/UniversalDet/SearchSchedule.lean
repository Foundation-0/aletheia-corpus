import UniversalDet.SearchGraph

/-! A ground input and a ground witness give an internal sequence of
members of the club. This assertion is never required on an added play. -/
namespace UniversalDet.Search.Code
noncomputable section
variable {M C Ω X D : Z} {c : Parameters} {w : Ground M c}

def ChainTest (M : Z) (v : Option (Fin 8) → Z) :=
  ∃ i ∈ v (some 0), ∃ a ∈ v (some 1), ∃ L ∈ M,
    v none = ZFSet.pair i a ∧
    Lookup M (v (some 2)) (v (some 3)) (v (some 4))
      (v (some 5)) (v (some 6)) i L ∧ Fills (v (some 0)) (v (some 7)) L a

theorem chainTest_expressible : Expressible ChainTest := by
  unfold ChainTest Lookup Cut Fills
  firstOrder

namespace Setup
variable (a : Setup w C Ω)

theorem chain_in (x : Play (El (c 1))) (u : Play (El Ω)) (hx : old M x) (hu : old M u) :
    chain M (fun n => Set.range (a.schedule (prefixAt (fun i => (x i,u i)) n))) := by
  let v : Fin 8 → Z := ![omegaZ,C,c 1,Ω,enumGraph a.schedule,playZ x,playZ u,c 0]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact w.model.omega_mem
    · exact a.club.member
    · exact w.inside 1
    · exact a.hf.alphabet
    · exact a.schedule_in
    · exact hx
    · exact hu
    · exact w.inside 0
  let q n := a.schedule (prefixAt (fun i => (x i,u i)) n)
  let f n := filterZ (Set.range (q n))
  have mem (n) : f n ∈ C := a.enum_member _
  have rel := lookup_play w.model (w.inside 1) a.hf.alphabet a.schedule x u
  have eq : seqZ f = (ZFSet.prod omegaZ C).sep (fun z => ChainTest M (bindVar z v)) := by
    ext z
    rw [ZFSet.mem_sep]
    constructor
    · intro hz
      obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hz
      exact ⟨ZFSet.pair_mem_prod.mpr ⟨natZ_in_omega n,mem n⟩,_,natZ_in_omega n,
        _,mem n,_,enum_old w.model a.schedule_in _,rfl,(rel _ _).mpr rfl,
        (fills_iff (q n) ZFSet.sep_subset).mpr rfl⟩
    · rintro ⟨_,i,hi,b,hb,L,_,he,hL,hf⟩
      change z = ZFSet.pair i b at he
      obtain ⟨n,rfl⟩ := omegaZ_cases hi
      obtain rfl := (rel n L).mp hL
      rw [he,seqZ_apply]
      exact (fills_iff (q n) (a.club.domain _ hb)).mp hf
  change seqZ f ∈ M
  rw [eq]
  exact chainTest_expressible.sep w.model (w.model.product w.model.omega_mem a.club.member) v hv

theorem scope : Scoped (tbl w) (unname a.f a.schedule) (pool (c 0) C)
    (inputs c) (witnessScope a.f (old M)) (conditions c) (chain M) := by
  refine ⟨fun _ => a.enum_member _,?_,?_,?_,?_,a.club.closed⟩
  · intro t b
    unfold unname
    rw [List.map_append,List.map_singleton]
    exact a.enum_monotone _ _
  · intro t b
    let l := t.map (Prod.map id a.f.symm)
    let k := (b.1,a.f.symm b.2)
    have u := (a.at_step l k).1
    change (tbl w).code b.1 ∈ Set.range (unname _ _ _) ∧ _
    simp only [unname,List.map_append,List.map_singleton]
    simp only [grows,k,Equiv.apply_symm_apply] at u
    exact ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1⟩
  · intro u hu
    exact a.full.sequences _ (a.hf.conditions_old w.model (w.inside 0) hu)
  · intro x u hx hu
    have h := a.chain_in x (a.f.symm ∘ u) (w.model.trans _ (w.inside 10) hx) hu
    unfold scheduled unname
    simpa only [unname,prefixAt,List.map_ofFn,Function.comp_def,Prod.map_def,id_eq] using h

end Setup

theorem good_pool {A : Set (Play (El (c 1)))}
    (good : ∀ b ∈ C, CorrectIn (tbl w) A (inputs c) (conditions c) (trace c b)) :
    ∀ L ∈ pool (c 0) C, CorrectIn (tbl w) A (inputs c) (conditions c) L := by
  intro L h
  have he : trace c (filterZ L) = L := by
    ext z
    exact filterZ_mem L z.property
  rw [← he]
  exact good _ h

end
end UniversalDet.Search.Code
