import Literature.Support

/-! Exact inner-world convention. Countable lists in W on a D-real image
have graphs in D. Only the original choice principle of W is used. -/
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Reduction

theorem reals (h : RealInner W D) : Cantor W = Cantor D := by
  ext x
  rw [Cantor,Cantor,mem_powers,mem_powers]
  exact ⟨fun a => ⟨h.2.2.2 (mem_powers.mpr a),a.2⟩,fun a => ⟨h.2.1 a.1,a.2⟩⟩

theorem real_columns (w : ModelsZF W) (lr : RealInner W D) (h : F ∈ W)
    (f : IsFunc omegaZ (Cantor W) F) :
    ∃ z ∈ Cantor D, ∀ i ∈ omegaZ, Game.col D i z = ev F i := by
  have m := lr.1
  refine ⟨_,(reals lr) ▸ join_real w h,?_⟩
  intro i a
  have t := Game.unjoin w a (value f a)
  refine Eq.trans ?_ t
  ext j
  rw [Game.col,Game.col,mem_sep,mem_sep]
  apply and_congr_right
  intro b
  obtain ⟨i,rfl⟩ := omegaZ_cases a
  obtain ⟨j,rfl⟩ := omegaZ_cases b
  rw [num_eq m,num_eq w]

theorem list_real (w : ModelsZFC W) (lr : RealInner W D)
    (s : ImageOf D (Cantor D) X) (h : F ∈ W) (f : IsFunc omegaZ X F) :
    F ∈ D := by
  have m := lr.1
  obtain ⟨H,a,v,b⟩ := s
  have u := lr.2.1 a
  let g := fun i => (Cantor W).sep fun y => ev H y = ev F i
  have ow := cantor_mem w.1
  have mw := w.1
  have r : Fn W g := by unfold g; model
  have ne : ∀ A ∈ im omegaZ g, A.Nonempty := by
    intro A t
    obtain ⟨i,hi,rfl⟩ := im_iff.mp t
    obtain ⟨y,hy,p⟩ := b _ (value f hi)
    exact ⟨_,mem_sep.mpr ⟨(reals lr).symm ▸ hy,p⟩⟩
  obtain ⟨G,c,d,k⟩ := w.2 _ (im_mem mw mw.omega_mem r) ne
  let p := fun i => ev G (g i)
  have hit (i : Z) (hi : i ∈ omegaZ) : p i ∈ g i :=
    k _ (im_iff.mpr ⟨_,hi,rfl⟩) _ (entry d (im_iff.mpr ⟨_,hi,rfl⟩))
  have of' : Fn W p := by unfold p; model
  have ok : IsFunc omegaZ (Cantor W) (graphOn omegaZ p) :=
    graph_fn fun _ a => (mem_sep.mp (hit _ a)).1
  obtain ⟨z,hz,e⟩ := real_columns mw lr (graph_mem mw mw.omega_mem of') ok
  let j := fun i => ev H (Game.col D i z)
  have val (i : Z) (t : i ∈ omegaZ) : j i = ev F i := by
    unfold j
    rw [e i t,ev_graph t]
    exact (mem_sep.mp (hit i t)).2
  have eq : F = graphOn omegaZ j := by
    ext z
    constructor
    · intro t
      obtain ⟨i,l,y,_,rfl⟩ := mem_prod.mp (f.1 t)
      exact pair_graphOn.mpr ⟨l,((val _ l).trans (ev_eq (isFunc_iff.mp f).2.1 t)).symm⟩
    intro t
    obtain ⟨i,rfl⟩ := mem_range.mp t
    rw [val i.val i.property]
    exact entry f i.property
  have z' := (mem_powers.mp hz).1
  have w' := m.omega_mem
  have tab := table_mem m
  rw [eq]
  apply graph_mem m w'
  unfold j Game.col num
  model

theorem same_sequences (w : ModelsZFC W) (lr : IsLR W D) (s : ImageOf D (Cantor D) X) :
    sequences W X = sequences D X := by
  ext p
  constructor
  · intro a
    obtain ⟨b,f⟩ := mem_sep.mp a
    obtain ⟨c,d⟩ := mem_inter.mp b
    exact mem_sep.mpr ⟨mem_inter.mpr ⟨c,list_real w lr.1 s d f⟩,f⟩
  intro a
  obtain ⟨b,f⟩ := mem_sep.mp a
  obtain ⟨c,d⟩ := mem_inter.mp b
  exact mem_sep.mpr ⟨mem_inter.mpr ⟨c,lr.1.2.1 d⟩,f⟩

theorem dependent (w : ModelsZFC W) (lr : IsLR W D) (hx : X ∈ D) (s : ImageOf D (Cantor D) X)
    (hr : R ∈ D) (total : ∀ x ∈ X, ∃ y ∈ X, pair x y ∈ R) (a : Letter X) :
    ∃ f : Play (Letter X), playZ f ∈ D ∧ f 0 = a ∧ ∀ i, pair (f i).val (f (i+1)).val ∈ R := by
  obtain ⟨f,old,b,c⟩ := Search.Code.Foundation.dependent_choice w.1 w.2 (lr.1.2.1 hx) (lr.1.2.1 hr) total a
  exact ⟨_,list_real w lr.1 s old (play_isFunc f),b,c⟩

end Reduction

end
end UniversalDet.Literature
