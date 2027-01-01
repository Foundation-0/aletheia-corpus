import SupportBase.Application

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

variable {r : Family D} {u v : Z} {T : Finset Z}

theorem Family.graph_app (a : r.Applies) {q : Z → Z}
    (f : r.Has (graphOn X q)) (b : r.Has x) (h : x ∈ X) : r.Has (q x) :=
  a f b (fun _ _ _ s t => (pair_graphOn.mp s).2.trans (pair_graphOn.mp t).2.symm)
    (pair_graphOn.mpr ⟨h,rfl⟩)

theorem Family.cons (m : ModelsZF D) (r : Family D) (h : x ∈ D) :
    ∃ s : Family D, s.Has x ∧ ∀ y, r.Has y → s.Has y := by
  let f := graphOn r.I (ev r.H)
  have g := r.graph
  have b : f ∈ D := graph_mem m r.dom (by model)
  let G := insert (pair r.I x) f
  have c := m.adjoin (m.ordered r.dom h) b
  have k : UniqueValues G := by
    intro i y z p q
    rcases mem_insert_iff.mp p with s|s <;> rcases mem_insert_iff.mp q with t|t
    · exact (pair_inj.mp s).2.trans (pair_inj.mp t).2.symm
    · exact (mem_irrefl _ ((pair_inj.mp s).1 ▸ (pair_graphOn.mp t).1)).elim
    · exact (mem_irrefl _ ((pair_inj.mp t).1 ▸ (pair_graphOn.mp s).1)).elim
    exact (pair_graphOn.mp s).2.trans (pair_graphOn.mp t).2.symm
  refine ⟨⟨insert r.I r.I,_,isOrdinal_succ r.ordinal,m.adjoin r.dom r.dom,c,k⟩,
    ⟨_,mem_insert _ _,mem_insert _ _⟩,?_⟩
  rintro y ⟨i,e,t⟩
  exact ⟨_,mem_insert_of_mem _ e,mem_insert_of_mem _ (pair_graphOn.mpr ⟨e,(ev_eq r.unique t).symm⟩)⟩

theorem Family.more (m : ModelsZF D) (r : Family D) (w : ∀ y ∈ T, y ∈ D) :
    ∃ s : Family D, (∀ x ∈ T, s.Has x) ∧ ∀ y, r.Has y → s.Has y := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨r,by simp,fun _ h => h⟩
  | @insert x T _ ih =>
    obtain ⟨p,f,g⟩ := ih (fun _ h => w _ (Finset.mem_insert_of_mem h))
    obtain ⟨s,k,u⟩ := p.cons m (w _ (Finset.mem_insert_self _ _))
    refine ⟨s,?_,fun _ h => u _ (g _ h)⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|e
    · exact k
    exact u _ (f _ e)

def Uses (D : Z) (P : Family D → Prop) :=
  ∃ T : Finset Z, (∀ x ∈ T, x ∈ D) ∧ ∀ r : Family D, r.Applies → (∀ x ∈ T, r.Has x) → P r

variable {P Q : Family D → Prop}

theorem Uses.one (m : x ∈ D) : Uses D (fun r => r.Has x) :=
  ⟨{x},by simpa,fun _ _ a => a _ (Finset.mem_singleton_self _)⟩

theorem Uses.join (p : Uses D P) (q : Uses D Q) : Uses D (fun r => P r ∧ Q r) := by
  classical
  obtain ⟨T,a,b⟩ := p
  obtain ⟨S,c,d⟩ := q
  exact ⟨T ∪ S,fun x h => (Finset.mem_union.mp h).elim (a x) (c x),
    fun r e w => ⟨b r e (fun _ h => w _ (Finset.mem_union.mpr (.inl h))),
      d r e (fun _ h => w _ (Finset.mem_union.mpr (.inr h)))⟩⟩

theorem Uses.gives (p : Uses D P) (h : ∀ r, r.Applies → P r → Q r) : Uses D Q := by
  obtain ⟨T,t,k⟩ := p
  exact ⟨_,t,fun r a w => h r a (k r a w)⟩

theorem Uses.realize (p : Uses D P) (m : ModelsZF D) (h : I ∈ D) (o : I.IsOrdinal) :
    ∃ r : Family D, P r ∧ r.Applies ∧ ∀ i ∈ I, r.Has i := by
  obtain ⟨T,t,k⟩ := p
  let r : Family D := ⟨I,graphOn I id,o,h,graph_mem m h (by unfold id; model),
    fun _ _ _ u v => (pair_graphOn.mp u).2.trans (pair_graphOn.mp v).2.symm⟩
  obtain ⟨s,b,c⟩ := r.more m t
  obtain ⟨q,d,e⟩ := closed_seed m s.ordinal s.dom s.graph s.unique
  have u (x : Z) (hx : s.Has x) : q.Has x := by
    obtain ⟨_,i,j⟩ := hx
    exact e _ i _ j
  exact ⟨q,k q d (fun _ w => u _ (b _ w)),d,
    fun _ l => u _ (c _ ⟨_,l,pair_graphOn.mpr ⟨l,rfl⟩⟩)⟩

end
end VerificationMaster.Support
