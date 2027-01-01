import Boundary.Iterate

/-! Interpreting a joint relation through the membership structure only.
No requirement that the two supports be disjoint. -/
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

variable {E : Z} {S : Step D I U} {T : Step D J V} {a b c d : Pt D}

def Pattern (S : Step D I U) (a b e : Pt D) :=
  ∃ z p q : Pt D, S.mem z e ∧ S.mem p z ∧ S.mem q z ∧
    S.mem a p ∧ ¬ S.mem b p ∧ S.mem a q ∧ S.mem b q

theorem Over.pattern (e : Over S T) (ha : e.link a c) (hb : e.link b d) {u v : Pt D}
    (hu : e.link u v) : Pattern S a b u → Pattern T c d v := by
  rintro ⟨z,p,q,h,k,l,r,t,x,y⟩
  obtain ⟨_,j⟩ := e.forth z
  obtain ⟨_,g⟩ := e.forth p
  obtain ⟨_,f⟩ := e.forth q
  exact ⟨_,_,_,(e.mem j hu).mp h,(e.mem g j).mp k,(e.mem f j).mp l,(e.mem ha g).mp r,
    fun w => t ((e.mem hb g).mpr w),(e.mem ha f).mp x,(e.mem hb f).mp y⟩

theorem decode_pair {u v p q : Z} (r : p ∈ pair u v) (t : q ∈ pair u v)
    (a : x ∈ p) (b : y ∉ p) (_c : x ∈ q) (d : y ∈ q) : x = u ∧ y = v := by
  rcases mem_pair.mp r with rfl|rfl
  · obtain rfl := mem_singleton.mp a
    rcases mem_pair.mp t with rfl|rfl
    · exact (b d).elim
    · exact ⟨rfl,(mem_pair.mp d).resolve_left fun e => b (mem_singleton.mpr e)⟩
  · rcases mem_pair.mp t with rfl|rfl
    · exact (b (mem_pair.mpr (.inl (mem_singleton.mp d)))).elim
    · exact (b d).elim

theorem pattern_iff (m : ModelsZF D) (h : E ∈ D) (k : E ⊆ prod I J)
    {L M : Z} (W : Step D L M) (ne : ¬ W.eq a b) :
    Pattern W a b (Pt.const h) ↔ W.big fun i x => pair (a i x) (b i x) ∈ E := by
  constructor
  · rintro ⟨z,p,q,u,r,t,l,n,c,d⟩
    apply W.mono (W.conj u (W.conj r (W.conj t (W.conj l
      (W.conj (W.not_mem m n) (W.conj c d))))))
    intro i _ x _ e
    obtain ⟨hz,hp,hq,A,B,C,H⟩ := e
    change z i x ∈ E at hz
    obtain ⟨j,_,y,_,eq⟩ := mem_prod.mp (k hz)
    rw [eq] at hp hq hz
    obtain ⟨e₁,e₂⟩ := decode_pair hp hq A B C H
    rwa [e₁,e₂]
  · intro t
    refine ⟨Pt.paired m a b,Pt.singleton m a,Pt.double m a b,t,?_,?_,?_,?_,?_,?_⟩
    · exact W.full fun _ _ _ _ => mem_pair.mpr (.inl rfl)
    · exact W.full fun _ _ _ _ => mem_pair.mpr (.inr rfl)
    · exact W.full fun _ _ _ _ => mem_singleton.mpr rfl
    · exact fun l => ne (W.mono l fun _ _ _ _ g => (mem_singleton.mp g).symm)
    · exact W.full fun _ _ _ _ => mem_pair.mpr (.inl rfl)
    · exact W.full fun _ _ _ _ => mem_pair.mpr (.inr rfl)

theorem diagonal_test {L M : Z} (W : Step D L M) (eq : W.eq a b)
    (h : I.sep (fun i => pair i i ∈ E) ∈ D) (k : E ⊆ prod I J) :
    W.mem a (Pt.const h) ↔ W.big fun i x => pair (a i x) (b i x) ∈ E := by
  constructor
  · intro t
    apply W.mono (W.conj eq t)
    intro i _ x _ l
    rw [← l.1]
    have w : a i x ∈ I.sep (fun i => pair i i ∈ E) := l.2
    have z := (mem_sep.mp w).2
    exact z
  · intro t
    apply W.mono (W.conj eq t)
    intro i _ x _ l
    change a i x ∈ I.sep (fun i => pair i i ∈ E)
    rw [mem_sep]
    have v := l.2
    rw [← l.1] at v
    exact ⟨(pair_mem_prod.mp (k v)).1,v⟩

theorem Over.joint (e : Over S T) (m : ModelsZF D)
    (ha : e.link a c) (hb : e.link b d) (h : E ∈ powers D (prod I J)) :
    (S.big fun i x => pair (a i x) (b i x) ∈ E) ↔
    (T.big fun j y => pair (c j y) (d j y) ∈ E) := by
  obtain ⟨old,k⟩ := mem_powers.mp h
  by_cases t : S.eq a b
  · have hd : I.sep (fun i => pair i i ∈ E) ∈ D := by
      apply Rel.sep m (dom S.base)
      model
    exact (diagonal_test S t hd k).symm.trans ((e.mem ha (e.ground hd)).trans
      (diagonal_test T ((e.eq ha hb).mp t) hd k))
  · have f := e.ground old
    have s : ¬ T.eq c d := fun w => t ((e.eq ha hb).mpr w)
    exact (pattern_iff m old k S t).symm.trans (Iff.trans
      ⟨e.pattern ha hb f,e.symm.pattern ha hb f⟩ (pattern_iff m old k T s))


end
end UniversalDet.Boundary

