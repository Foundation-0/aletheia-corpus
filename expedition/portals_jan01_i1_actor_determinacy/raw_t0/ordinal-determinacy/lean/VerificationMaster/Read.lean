import VerificationMaster.Code

namespace VerificationMaster.GH
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Successor Foundations
variable {M I U J W F A B X Y R x y H T D S C L G : Z} {δ κ η α β : Ord} {f g : Probe M Y δ}

namespace Code
variable {r : Kind}
theorem on_iff (m : ModelsZF M) (d : D ∈ M) (i : I ∈ D) (u : F ∈ M) :
    On M omegaZ Y I F ↔ Sieve.testAt (Sieve.inside M) D Y F I := by
  have h := m.trans _ d i
  constructor
  · rintro ⟨P,hp,p,f⟩
    exact ⟨i,P,(ct_iff m h).mpr (ClubCode.unique m hp p),maps_iff.mpr ⟨u,f⟩⟩
  rintro ⟨_,P,p,f⟩
  obtain rfl := (ct_iff m h).mp p
  exact ⟨_,countable_in m h,ClubCode.space M I,(maps_iff.mp f).2⟩

theorem internal (h : Sieve.testAt (Sieve.inside M) D Y F I) : F ∈ M := by
  obtain ⟨_,_,_,k⟩ := h
  exact (maps_iff.mp k).1

theorem fun_iff (m : ModelsZF M) (d : D ∈ M) (u : F ∈ M) :
    Fun M omegaZ D Y F ↔ Sieve.probe (Sieve.inside M) D Y F :=
  ⟨fun ⟨_,i,t⟩ => ⟨_,(on_iff m d i u).mp t⟩,fun ⟨_,t⟩ => ⟨_,t.1,(on_iff m d t.1 u).mpr t⟩⟩

theorem related_iff (m : ModelsZF M) (d : D ∈ M) (u : F ∈ M) (v : G ∈ M) :
    Related r M omegaZ D Y F G ↔ Sieve.gh (Sieve.inside M) D Y F G r.test := by
  constructor
  · rintro ⟨i,a,j,b,l,h,f,g,p,q,C,k,c,z⟩
    have w := m.trans _ d h
    refine ⟨i,j,l,(on_iff m d a u).mp f,(on_iff m d b v).mp g,h,p,q,C,
      (club_iff m w).mpr ((ClubCode.club m w k).mp c),?_⟩
    intro s x
    obtain ⟨A,_,B,_,x,_,y,_,a,b,h,g,r⟩ := z _ x
    exact ⟨A,B,x,y,restrict_iff.mpr a,restrict_iff.mpr b,at_iff.mpr h,at_iff.mpr g,r⟩
  rintro ⟨i,j,l,f,g,h,p,q,C,c,z⟩
  have w := m.trans _ d h
  have k := (club_iff m w).mp c
  refine ⟨i,f.1,j,g.1,l,h,(on_iff m d f.1 u).mpr f,(on_iff m d g.1 v).mpr g,p,q,C,k.member,
    (ClubCode.club m w k.member).mpr k,?_⟩
  obtain ⟨_,_,_,ff⟩ := f
  obtain ⟨_,_,_,gg⟩ := g
  intro s x
  obtain ⟨A,B,x,y,a,b,e,w,r⟩ := z _ x
  have t := at_iff.mp e
  have n := at_iff.mp w
  exact ⟨A,fst_in m.trans (m.trans _ u t),B,fst_in m.trans (m.trans _ v n),
    x,(pair_mem_prod.mp ((maps_iff.mp ff).2.1 t)).2,y,(pair_mem_prod.mp ((maps_iff.mp gg).2.1 n)).2,
    restrict_iff.mp a,restrict_iff.mp b,t,n,r⟩

theorem step_iff (m : ModelsZF M) (d : D ∈ M) (u : F ∈ M) (h : H ∈ M) :
    Step M omegaZ D Y H F ↔ Sieve.constantStep (Sieve.inside M) D Y H F := by
  constructor
  · rintro ⟨p,q⟩
    refine ⟨(fun_iff m d u).mp p,?_⟩
    intro G g a
    have v := internal g.choose_spec
    obtain ⟨x,k,l,t,z⟩ := q G v ((fun_iff m d v).mpr g)
      (mt (related_iff m d v u).mp a)
    have w := m.trans _ h k
    exact ⟨x,k,(fun_iff m d w).mp l,(related_iff m d w u).mp t,
      mt (related_iff (r := .diff) m d v w).mpr z⟩
  rintro ⟨p,q⟩
  refine ⟨(fun_iff m d u).mpr p,?_⟩
  intro G v g a
  obtain ⟨x,k,l,t,z⟩ := q G ((fun_iff m d v).mp g)
    (mt (related_iff (r := .ge) m d v u).mpr a)
  have w := m.trans _ h k
  exact ⟨x,k,(fun_iff m d w).mpr l,(related_iff m d w u).mpr t,
    mt (related_iff m d v w).mp z⟩

end Code

end
end VerificationMaster.GH
