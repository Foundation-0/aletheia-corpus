import Literature.Simulation
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Heights
variable {h l n p q r u v c d e T : Z}


theorem failure (m : ModelsZF D) (a : x ∈ D) (b : y ∈ D) (s : i ∈ omegaZ) (t : j ∈ omegaZ)
    (h : v ∈ omegaZ) (e : Child D y j v) (p : pair i j ∉ pool D x y) :
    ∃ u ∈ omegaZ, Child D x i u ∧ pair u v ∉ pool D x y := by
  by_contra r
  exact p (force m a b s t h ⟨e,fun u d g => by_contra fun l => r ⟨_,d,g,l⟩⟩)

theorem starts (m : ModelsZF D) (k : OmegaOne D K) (a : x ∈ D) (b : y ∈ D)
    (lt : height D K x ∈ height D K y) :
    ∃ j, Starts D x y (pool D x y) j := by
  have h := height_le k.ord lt
  have o := k.ord.mem h
  obtain ⟨F,q,d⟩ := bound k.ord h
  by_contra r
  let A := fun j => (height D K x).sep fun z =>
    ∃ i ∈ omegaZ, Node D x i ∧ pair i j ∉ pool D x y ∧ ev F i = z
  let g := fun j => firstIn (A j)
  have gfn : Fn D g := by
    have w := m.omega_mem
    have z := m.empty
    have u := m.trans _ k.old h
    have n := table_mem m
    have e := pool_old m a b
    unfold g A firstIn Node num
    model
  have p : Ranks D y (height D K x) g := by
    intro j t v
    have non : (A j).Nonempty := by
      by_contra bad
      exact r ⟨_,t,v,fun i s l => by_contra fun f =>
        bad ⟨_,mem_sep.mpr ⟨(d _ s l).1,i,s,l,f,rfl⟩⟩⟩
    have g₁ := (minimum o sep_subset non).1
    obtain ⟨u,i,s,l,w,z⟩ := mem_sep.mp g₁
    refine ⟨u,?_⟩
    intro c t' d'
    obtain ⟨i',s',l',w'⟩ := failure m a b s t t' d' w
    have e : ev F i' ∈ A c := mem_sep.mpr ⟨(d _ s' l'.1).1,_,s',l'.1,w',rfl⟩
    have e' := minimum o sep_subset ⟨_,e⟩
    exact (o.mem (mem_sep.mp e'.1).1).mem_of_subset_of_mem (o.mem u) (e'.2 _ e)
      (by change ev F i = g j at z; rw [← z]; exact (d _ s l).2 _ s' l')
  exact mem_irrefl _ (below m k.ord h gfn p lt)

theorem wins (m : ModelsZF D) (k : OmegaOne D K) (x₀ : x ∈ D) (y₀ : y ∈ D)
    (h : a ∈ K) (rank : boundedBy D x a) (r : R ∈ D)
    (sim : Simulation D x y R) (start : Starts D x y R j) :
    height D K x ∈ height D K y := by
  have t := (best (D := D) (x := x) k.ord).2 _
    (mem_union.mpr (.inr (mem_sep.mpr ⟨h,rank⟩)))
  by_cases l : height D K y ∈ K
  case neg =>
    have i := allowed_sub (best (D := D) (x := y) k.ord).1
    rw [(mem_insert_iff.mp i).resolve_right l]
    exact (height_ord k.ord).mem_of_subset_of_mem k.ord t h
  obtain ⟨F,hf,f⟩ := bound k.ord l
  obtain ⟨hj,nd,atj⟩ := start
  have g := f _ hj nd
  have b := k.ord.mem_trans g.1 l
  have o := k.ord.mem b
  let A := fun i => (ev F j).sep fun z =>
    ∃ u ∈ omegaZ, ∃ v ∈ omegaZ, pair i u ∈ R ∧ Step D x y R i u v ∧ ev F v = z
  let d := fun i => firstIn (A i)
  have dfn : Fn D d := by
    have w := m.omega_mem
    have n := table_mem m
    have j' := m.trans _ w hj
    have z := m.empty
    unfold d A firstIn Step Child Node num
    model
  have e : Ranks D x (ev F j) d := by
    intro i s p
    have empty' : (A i).Nonempty := by
      obtain ⟨v,w,z⟩ := sim _ s _ hj (atj _ s p)
      exact ⟨_,mem_sep.mpr ⟨g.2 _ w z.1,_,hj,_,w,atj _ s p,z,rfl⟩⟩
    obtain ⟨c,u,s',v,w,_,z,eq⟩ := mem_sep.mp (minimum o sep_subset empty').1
    change ev F v = d i at eq
    refine ⟨c,?_⟩
    intro i' l' child
    have p' := z.2 _ l' child
    obtain ⟨v',w',z'⟩ := sim _ l' _ w p'
    have h' := (f _ w z.1.1).2 _ w' z'.1
    rw [eq] at h'
    have h'' : ev F v' ∈ A i' :=
      mem_sep.mpr ⟨o.mem_trans h' c,_,w,_,w',p',z',rfl⟩
    have b' := minimum o sep_subset ⟨_,h''⟩
    exact (o.mem (mem_sep.mp b'.1).1).mem_of_subset_of_mem (o.mem c) (b'.2 _ h'') h'
  exact (height_ord k.ord).mem_of_subset_of_mem (k.ord.mem l) (below m k.ord b dfn e) g.1

end Heights
end
end UniversalDet.Literature
