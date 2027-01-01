import SmallRange.Target

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

open Limit.Packing
theorem Regular.ordinal (h : Regular M K) : K.IsOrdinal := by
  obtain ⟨κ,rfl,_⟩ := h
  exact isOrdinal_toZFSet κ

theorem Regular.nonzero (h : Regular M K) : K ≠ ∅ := by
  obtain ⟨κ,rfl,c,k,_⟩ := h
  have l : (0 : Ord) < κ := lt_of_lt_of_le Ordinal.omega0_pos k
  exact fun e => notMem_empty _ (e ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr l)

theorem Regular.bound (m : ModelsZF M) (r : Regular M K)
    (a : X ⊆ K) (s : Few M K X) : ∃ b ∈ K, X ⊆ b := by
  obtain ⟨i,t,G,g,u,y⟩ := s.resolve_left r.nonzero
  obtain ⟨κ,rfl,c,k,v⟩ := r
  obtain ⟨α,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp t
  have x0 : (∅ : Z) ∈ κ.toZFSet := by
    rw [← Ordinal.toZFSet_zero]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_of_lt_of_le Ordinal.omega0_pos k)
  let f := fun j => if ev G j ∈ κ.toZFSet then ev G j else ∅
  have e := m.empty
  have j := c.1
  have d : Fn M f := by unfold f; model
  have q : IsFunc α.toZFSet κ.toZFSet (graphOn α.toZFSet f) := by
    apply graph_fn
    intro i _
    unfold f
    split <;> assumption
  obtain ⟨β,b,h⟩ := v α l _ (graph_mem m (low m j l) d) q
  refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr ((c.limit m k).succ_lt b),?_⟩
  intro z p
  obtain ⟨i,w,t⟩ := y _ p
  have t' : f i = z := by unfold f; rw [ev_eq u t,ite_eq_left (a p)]
  have zsub := h _ w z (pair_graphOn.mpr ⟨w,t'.symm⟩)
  have q' := (isOrdinal_toZFSet κ).mem (a p)
  have n := ((isOrdinal_toZFSet β).notMem_iff_subset q').mpr zsub
  change z ∈ (β+1).toZFSet
  rw [Ordinal.toZFSet_add_one,mem_insert_iff]
  rcases Arena.compare q' (isOrdinal_toZFSet β) with l|l|l
  · exact .inr l
  · exact .inl l
  exact (n l).elim

namespace Frame
variable (w : Frame M I K U)
include w

theorem restrict (f : Rep M I ∅ F) (a : b ∈ K) (l : ∀ i ∈ I, ev F i ∈ b) :
    Rep M I K F := by
  refine ⟨f.old,f.fn,.inr ⟨_,a,(Lists.idle w.model (w.model.trans _ w.index a)).adjust
    (fun _ e => e) ?_⟩⟩
  intro x t
  obtain ⟨i,d,rfl⟩ := im_iff.mp t
  exact l _ d

theorem on_bound (a : b ∈ K) (o : b.IsOrdinal) (f : F ∈ rows M I K b) :
    w.valueOf F = w.full.valueOf F := by
  suffices h : ∀ x, ∀ t ∈ rows M I K b, w.valueOf t = x → x = w.full.valueOf t from
    h _ _ f rfl
  intro x
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    rintro G g rfl
    have m := w.model
    have l := m.trans _ w.index a
    have r := row_rep m l g
    have d := lift r
    have q : ∀ H, Rep M I ∅ H → Below U H G →
        ∃ T ∈ rows M I K b, Same U H T := by
      intro H u z
      obtain ⟨i,t⟩ := w.law.domain
      obtain ⟨T,y,e⟩ := w.full.pad u l (row_at g t)
        (AE.mono z w.law (fun _ v k => o.isTransitive _ (row_at g v) k))
      exact ⟨_,as_row (w.restrict (row_rep m l y) a (fun _ p => row_at y p))
        (fun _ p => row_at y p),e⟩
    ext z
    constructor
    · intro h
      obtain ⟨H,s,v⟩ := (w.node r).child w h
      obtain ⟨T,y,e⟩ := q H (lift (s.rep w)) v
      have rt := row_rep m l y
      have eq := s.agree w (w.node rt) e
      have b' := ih z h T y eq.symm
      exact b'.symm ▸ (((w.full.node (lift rt)).mem w.full (w.full.node d)).mpr (v.left w e))
    intro h
    obtain ⟨H,s,v⟩ := (w.full.node d).child w.full h
    obtain ⟨T,y,e⟩ := q H (s.rep w.full) v
    have rt := row_rep m l y
    have p := ((w.node rt).mem w (w.node r)).mpr (v.left w e)
    have eq := s.agree w.full (w.full.node (lift rt)) e
    exact ((ih _ p T y rfl).trans eq.symm) ▸ p

theorem fixed (r : Regular M K) (f : Rep M I K F) (h : w.valueOf F ∈ w.up K) :
    w.valueOf F = w.full.valueOf F := by
  obtain ⟨G,g,e⟩ := (w.member w.index).mp h
  have a := row_rep w.model w.index g
  have s : im I (ev G) ⊆ K := by
    intro x y
    obtain ⟨i,t,rfl⟩ := im_iff.mp y
    exact row_at g t
  obtain ⟨b,t,l⟩ := r.bound w.model s a.few
  have p := w.on_bound t (r.ordinal.mem t) (as_row a fun i v => l (im_iff.mpr ⟨i,v,rfl⟩))
  have d := ((w.node a).eq w (w.node f)).mp e
  exact e.symm.trans (p.trans ((w.full.node (lift a)).agree w.full (w.full.node (lift f)) d))

theorem truncate (r : Regular M K) (a : A ∈ M) (s : A ⊆ K) :
    w.up A = w.full.up A ∩ w.up K := by
  ext z
  rw [mem_inter]
  by_cases l : z ∈ w.up K
  · obtain ⟨F,f,rfl⟩ := w.target_iff.mp (w.trans _ (w.elem.maps w.index) l)
    rw [and_iff_left l,w.belongs f a,w.fixed r f l,w.full.belongs (lift f) a]
  exact iff_of_false (fun t => l (w.preserves_sub a w.index s t)) (fun t => l t.2)

theorem initial (r : Regular M K) : w.up K ⊆ w.full.up K := by
  intro z h
  exact (mem_inter.mp ((show z ∈ w.full.up K ∩ w.up K from
    (w.truncate r w.index (fun _ e => e)) ▸ h))).1
end Frame

end
end VerificationMaster.SmallRange
