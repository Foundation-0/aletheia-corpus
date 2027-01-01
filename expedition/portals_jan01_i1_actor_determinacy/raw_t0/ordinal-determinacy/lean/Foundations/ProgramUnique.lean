import Foundations.Program

/-! Uniqueness of evaluation across arbitrary certificates follows by
descent through the marked pairs of the program. -/
namespace UniversalDet.Foundations.Names
noncomputable section
open ZFSet Search.Code Join
variable {M C F H G T x y : Z}

def Agree (M H G : Z) (α : Ord) :=
  ∀ {t a b : Z}, t ∈ M → t.rank < α → a ∈ M → b ∈ M → pair t a ∈ H → pair t b ∈ G → a = b

theorem Args.unique (m : ModelsZF M) {α : Ord} (ih : Agree M H G α)
    (ht : T ∈ M) (lt : T.rank < α) {a b c d : Z} (ha : a ∈ M) (hb : b ∈ M)
    (hc : c ∈ M) (hd : d ∈ M) (r : Args M H T a b) (s : Args M G T c d) :
    a = c ∧ b = d := by
  obtain ⟨_,hi,_,hj,p,u,v⟩ := r
  obtain ⟨_,_,_,_,q,w,z⟩ := s
  obtain ⟨rfl,rfl⟩ := p.unique m ht q
  exact ⟨ih hi (p.lower.1.trans lt) ha hc u w,ih hj (p.lower.2.trans lt) hb hd v z⟩

theorem Apply.unique (m : ModelsZF M) {α : Ord} (ih : Agree M H G α)
    (ht : T ∈ M) (lt : T.rank < α) (hy : y ∈ M) (r : Apply M H T x) (s : Apply M G T y) :
    x = y := by
  obtain ⟨_,_,_,hp,p,_,hr,_,hs,q,_,a,_,b,_,c,_,d,u,v,e⟩ := r
  obtain ⟨_,_,_,_,p',_,_,_,_,q',_,a',_,b',_,c',_,d',u',v',e'⟩ := s
  obtain ⟨rfl,rfl⟩ := p.unique m ht p'
  obtain ⟨rfl,rfl⟩ := q.unique m hp q'
  have k := p.lower.2.trans lt
  obtain ⟨rfl,rfl⟩ := u.unique m ih hr (q.lower.1.trans k) a b a' b' u'
  obtain ⟨rfl,rfl⟩ := v.unique m ih hs (q.lower.2.trans k) c d c' d' v'
  exact (e.2 y hy e'.1).symm

theorem Line.unique (m : ModelsZF M) (ih : Agree M H G T.rank) (ht : T ∈ M) (hy : y ∈ M)
    (r : Line M C F H T x) (s : Line M C F G T y) : x = y := by
  obtain ⟨k,_,t,h,p,w⟩ := r
  obtain ⟨_,_,_,_,q,v⟩ := s
  obtain ⟨rfl,rfl⟩ := p.unique m ht q
  rcases w with ⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,u⟩ <;>
    obtain rfl := numeral_iff.mp z <;> simp [numeral_iff,natZ_inj] at v
  · exact v.symm
  · exact v.symm
  · exact v.symm
  exact u.unique m ih h p.lower.2 hy v

theorem Eval.unique (m : ModelsZF M) (r : Eval M C F T x) (s : Eval M C F T y) : x = y := by
  obtain ⟨H,h,v,e⟩ := r
  obtain ⟨G,k,w,f⟩ := s
  have ht := fst_in m.trans (m.trans _ h e)
  have hx := snd_in m.trans (m.trans _ h e)
  have hy := snd_in m.trans (m.trans _ k f)
  induction q : T.rank using WellFoundedLT.induction generalizing T x y with
  | ind α ih =>
    apply Line.unique m _ ht hy (v _ ht _ hx e) (w _ ht _ hy f)
    intro t a b it l ia ib p u
    exact ih t.rank (l.trans_eq q) p u it ia ib rfl

end
end UniversalDet.Foundations.Names
