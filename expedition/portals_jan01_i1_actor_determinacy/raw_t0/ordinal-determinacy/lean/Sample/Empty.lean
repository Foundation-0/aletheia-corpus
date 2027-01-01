import Sample.Unary

namespace VerificationMaster.Sample
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

def eligible (D K M F t : Z) :=
  (Cantor D).sep fun r => ∃ B ∈ t, reports K M F r B

namespace Copy
variable (h : Copy D T K x M F)
include h

theorem options (e : t ∈ D) : eligible D K M F t ∈ D := by
  have m := h.zf
  have k := dom h.m
  have l := left_fn m
  have r := right_fn m
  have y := m.empty
  have w := h.m.internal
  have f := h.f
  apply Rel.sep m (cantor_mem m)
  unfold reports clip un
  model

theorem sample (dc : DC D) (g : x ∈ D)
    (s' : s ∈ traces D L) (t' : t ∈ traces D (prod K K))
    (k : ∀ A ∈ s, ∃ B ∈ t, pair B A ∈ unary D K L M F x)
    (e : ¬ ∃ a ∈ L, ∀ A ∈ s, a ∈ A) (u : Full D L x) :
    ∃ r ∈ CountableIn D (Cantor D), r ⊆ eligible D K M F t ∧ void x r := by
  have m := h.zf
  have d := h.options (countable_parts t').1
  have l := left_fn m
  have b := right_fn m
  have a : Fn D (un x) := by unfold un; model
  let Z := graphOn (eligible D K M F t) (un x)
  have old : Z ∈ D := graph_mem m d a
  have y : ∀ A ∈ s, ∃ r ∈ eligible D K M F t, pair r A ∈ Z := by
    intro A p
    obtain ⟨B,v,q⟩ := k _ p
    obtain ⟨r,c,w,o⟩ := (unary_iff ((countable_parts t').2 v) ((countable_parts s').2 p)).mp q
    have i : r ∈ eligible D K M F t := mem_sep.mpr ⟨c,B,v,o⟩
    exact ⟨_,i,pair_graphOn.mpr ⟨i,w.symm⟩⟩
  by_cases p : s.Nonempty
  · obtain ⟨A,c⟩ := p
    obtain ⟨_,q,_⟩ := y _ c
    obtain ⟨f,w,o⟩ := TA.cover m dc d old s' ⟨_,q⟩ y
    have z := range_small m d (p := fun n => (f n).val) w (fun n => (f n).property)
    refine ⟨_,small_mono z sep_subset,(countable_parts z).2,?_⟩
    rintro ⟨i,h,v⟩
    refine e ⟨_,u.1 ▸ h,?_⟩
    intro A a
    obtain ⟨n,b⟩ := o A a
    rw [(pair_graphOn.mp b).2]
    exact v _ (mem_range.mpr ⟨n,rfl⟩)
  exact ⟨_,empty_small m,fun _ z => (notMem_empty _ z).elim,
    fun ⟨i,y,_⟩ => e ⟨i,u.1 ▸ y,fun _ b => (p ⟨_,b⟩).elim⟩⟩

theorem no_common (p : t ∈ D) (b : s ∈ CountableIn D (Cantor D))
    (d : s ⊆ eligible D K M F t) (e : void x s) :
    AE M fun i => ¬ ∃ z ∈ prod K K, left z = i ∧ ∀ C ∈ t, z ∈ C := by
  have m := h.zf
  have k := dom h.m
  have l := left_fn m
  have r := right_fn m
  have y := m.empty
  have f := h.f
  have v := AE.count m h.m b (P := fun a i => ∃ B ∈ t, ∀ j ∈ K,
    pair i j ∈ B ↔ clip (ev F i) j ∈ un (ev F i) a) (by unfold clip un; model) (by
      intro a u
      obtain ⟨_,B,w,q⟩ := mem_sep.mp (d u)
      exact q.mono h.m fun _ _ r => ⟨_,w,r⟩)
  refine ((h.good.and h.m v).and h.m (h.void_ok b e)).mono h.m ?_
  rintro i _ ⟨⟨g,v⟩,z⟩ ⟨p,a,b,c⟩
  obtain ⟨j,_,s,hj,rfl⟩ := mem_prod.mp a
  rw [left_pair] at b
  subst j
  have empty : (∅ : Z) ∈ Cantor D := mem_powers.mpr ⟨m.empty,fun _ i => (notMem_empty _ i).elim⟩
  refine z ⟨_,clip_mem h.theta.2.1 g.1 empty s,?_⟩
  intro r l
  obtain ⟨B,d,w⟩ := v r l
  exact (w s hj).mp (c _ d)

theorem table (dc : DC D) (g : x ∈ D) (l : L ∈ D) (u : Full D L x) :
    Table D K L M (unary D K L M F x) := by
  refine ⟨h.zf,dc,h.m,l,h.unary_old l g,?_,fun _ a _ y d => h.change l u a y d,?_⟩
  · intro A t
    obtain ⟨r,a,w⟩ := u.2.2.1 A t
    exact ⟨_,h.piece_mem a,(unary_iff (h.piece_mem a) t).mpr ⟨_,a,w,h.piece_ok r⟩⟩
  intro s s' t t' k e
  obtain ⟨r,b,d,v⟩ := h.sample dc g s' t' k e u
  exact h.no_common (countable_parts t').1 b d v

end Copy

end
end VerificationMaster.Sample
