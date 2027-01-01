import Literature.Priority
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Propagation
variable {S T E H' U' V' L' : Z}



theorem below_box (o : K.IsOrdinal) (t : z ∈ prod K K) (a : i ∈ K) (b : level x ∈ i)
    (e : level x ∉ level z) : z ∈ prod i i := by
  have sub : level z ⊆ level x := ((o.mem (o.mem_trans b a)).notMem_iff_subset
    (o.mem (level_mem o t))).mp e
  have k : level z ∈ i := by
    rcases ((o.mem (level_mem o t)).subset_iff_eq_or_mem
      (o.mem (o.mem_trans b a))).mp sub with h|h
    · rwa [h]
    exact (o.mem a).mem_trans h b
  obtain ⟨r,u,s,v,rfl⟩ := mem_prod.mp t
  simp only [level,left_pair,right_pair] at k
  apply pair_mem_prod.mpr
  rcases (o.mem u).mem_trichotomous (o.mem v) with h|h|h
  · have w := (o.mem a).mem_trans (mem_union.mpr (.inr h) : r ∈ r ∪ s) k
    have j : r ∪ s = s := by
      ext y
      exact mem_union.trans ⟨fun p => p.elim (fun e => (o.mem v).mem_trans e h) id,Or.inr⟩
    exact ⟨w,j ▸ k⟩
  · subst s
    have eq := (Game.either_union (o.mem u) (o.mem u)).elim id id
    rw [eq] at k
    exact ⟨k,k⟩
  have w := (o.mem a).mem_trans (mem_union.mpr (.inl h) : s ∈ r ∪ s) k
  have j : r ∪ s = r := by
    ext y
    exact mem_union.trans ⟨fun p => p.elim id (fun e => (o.mem u).mem_trans e h),Or.inl⟩
  exact ⟨j ▸ k,w⟩

def BoxMap (K : Z) (f : Z → Z) :=
  (∀ x ∈ prod K K, f x ∈ K) ∧
  (∀ x ∈ prod K K, ∀ y ∈ prod K K, f x = f y → x = y) ∧
  ∀ i ∈ K, ∀ x ∈ prod i i, ∀ j ∈ f x, ∃ y ∈ prod i i, f y = j

theorem box_map (m : ModelsZF D) (hk : K ∈ D) (o : K.IsOrdinal)
    (steps : ∀ i ∈ K, ∃ j ∈ K, i ∈ j ∧ ¬ Emb D K (prod j j)) :
    ∃ f, Fn D f ∧ BoxMap K f := by
  have a := m.product hk hk
  obtain ⟨w,b⟩ := prioritize m hk o
  have bound (x : Z) (hx : x ∈ prod K K) (i : Z)
      (t : Listing.Index D (prod K K) w.graph i x) : i ∈ K := by
    by_contra bad
    have s := (t.ordinal.notMem_iff_subset o).mp bad
    obtain ⟨j,e,l,r⟩ := steps _ (level_mem o hx)
    obtain ⟨Y,hY,F,hF,p,hi,u⟩ := t
    have d := Listing.ordinal_iff.mp p.1
    have z := fun y (y' : y ∈ K) => d.mem_trans (s y') hi
    have test := fun y (y' : y ∈ K) => entry p.2.1 (z y y')
    refine r ⟨F,hF,?_,?_⟩
    · intro y hy
      obtain ⟨C,_,q,t,v⟩ := p.have (z _ hy) (test _ hy)
      have xx : x ∈ C := by
        apply (q.2 x hx).mpr
        intro k l h
        have j := (Listing.index_unique w
          (show Listing.Index D (prod K K) w.graph k x from
            ⟨Y,hY,F,hF,p,d.mem_trans l (z _ hy),h⟩) ⟨Y,hY,F,hF,p,hi,u⟩)
        exact mem_asymm l (j.symm ▸ s hy)
      exact below_box o (q.1 _ t) e l ((b _ _ v).2 _ xx).1
    intro y hy z' hz e
    have f := test _ hy
    rw [e] at f
    exact Listing.index_unique w ⟨_,hY,_,hF,p,z _ hy,f⟩ ⟨_,hY,_,hF,p,z _ hz,test _ hz⟩
  obtain ⟨_,_,_,_,_,_,_,c⟩ := portion m a w
  let f := position D K w.graph (prod K K)
  have r := w.member
  have code : Fn D f := by
    unfold f position Listing.Index Listing.Portion Listing.OrdinalTest Listing.Unused
    zf
  have spec (x : Z) (hx : x ∈ prod K K) : f x ∈ K ∧ Listing.Index D (prod K K) w.graph (f x) x := by
    obtain ⟨i,_,u⟩ := c _ hx
    have z := bound _ hx _ u
    have eq : f x = i := singleton_union z fun _ _ =>
      ⟨fun h => Listing.index_unique w h u,by rintro rfl; exact u⟩
    rwa [eq,and_iff_right z]
  refine ⟨f,code,fun _ t => (spec _ t).1,?_,?_⟩
  · intro x hx y hy e
    have z := (spec _ hx).2
    rw [e] at z
    exact Listing.value_unique w z (spec _ hy).2
  intro i hi x hx j hj
  have k : x ∈ prod K K := by
    obtain ⟨s,r,t,u,rfl⟩ := mem_prod.mp hx
    exact pair_mem_prod.mpr ⟨o.mem_trans r hi,o.mem_trans u hi⟩
  obtain ⟨Y,hY,F,hF,p,hi',u⟩ := (spec x k).2
  have z := (Listing.ordinal_iff.mp p.1).mem_trans hj hi'
  have t := entry p.2.1 z
  obtain ⟨C,_,q,r,v⟩ := p.have z t
  have xx : x ∈ C := by
    apply (q.2 x k).mpr
    intro a ha h
    have eq := Listing.index_unique w
      (show Listing.Index D (prod K K) w.graph a x from
        ⟨Y,hY,F,hF,p,(Listing.ordinal_iff.mp p.1).mem_trans ha z,h⟩)
      (spec x k).2
    exact mem_asymm ha (eq.symm ▸ hj)
  exact ⟨_,below_box o (q.1 _ r) hi (level_mem (o.mem hi) hx) ((b _ _ v).2 _ xx).1,
    Listing.index_unique w (spec _ (q.1 _ r)).2 ⟨_,hY,_,hF,p,z,t⟩⟩

theorem local_square (m : ModelsZF D) (hk : K ∈ D) (o : K.IsOrdinal)
    (steps : ∀ i ∈ K, ∃ j ∈ K, i ∈ j ∧ ¬ Emb D K (prod j j)) :
    Emb D (prod K K) K := by
  obtain ⟨f,p,q⟩ := box_map m hk o steps
  exact emb_of_fn m (m.product hk hk) p q.1 q.2.1

end Propagation

end
end UniversalDet.Literature
