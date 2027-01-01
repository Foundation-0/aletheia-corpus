import Intrinsic.Basic
import Boundary.Positions

/-! Fixed hits and almost-everywhere selectors.
The only ordering used to choose entries comes from the supplied
internal surjection. The domain may be any member of the measure. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z l r s w : Z}


theorem FixedHit.on_domain (h : FixedHit D I U Y F)
    (m : ModelsZF D) (u : IsMeasure D I U) (b : B ∈ U)
    {f : Z} (hf : f ∈ D) (fn : IsFunc B Y f) (s : ∀ i ∈ B, ev f i ∈ ev F i) :
    ∃ y ∈ Y, AE U fun i => i ∈ B ∧ ev f i = y := by
  have hb := (u.parts b).1
  let q := fun i => ({ev f i} : Z).sep (fun _ => i ∈ B)
  have d : Fn D q := by unfold q; model
  have t : IsFunc I (powers D Y) (graphOn I q) := by
    apply graph_fn
    intro i k
    refine mem_powers.mpr ⟨d.val (m.trans _ (dom u) k),?_⟩
    intro y a
    obtain ⟨p,l⟩ := mem_sep.mp a
    rw [mem_singleton.mp p]
    exact value fn l
  have sub : ∀ i ∈ I, ev (graphOn I q) i ⊆ ev F i := by
    intro i k y a
    rw [ev_graph k] at a
    obtain ⟨p,l⟩ := mem_sep.mp a
    rw [mem_singleton.mp p]
    exact s _ l
  have large : AE U (fun i => (ev (graphOn I q) i).Nonempty) := by
    apply (AE.of_mem b).mono u
    intro i k a
    rw [ev_graph k]
    exact ⟨_,mem_sep.mpr ⟨mem_singleton.mpr rfl,a⟩⟩
  obtain ⟨y,k,p⟩ := h _ (graph_mem m (dom u) d) t sub large
  refine ⟨_,k,p.mono u ?_⟩
  intro i l a
  rw [ev_graph l] at a
  exact ⟨(mem_sep.mp a).2,(mem_singleton.mp (mem_sep.mp a).1).symm⟩

theorem selector_of_domains (m : ModelsZF D) (u : IsMeasure D I U)
    (p : ∀ B ∈ U, ∀ f ∈ D, IsFunc B Y f → (∀ i ∈ B, ev f i ∈ ev F i) →
      ∃ y ∈ Y, AE U fun i => i ∈ B ∧ ev f i = y)
    (f : Z) (hf : f ∈ D) (fn : IsFunc I Y f) (large : AE U fun i => ev f i ∈ ev F i) :
    ∃ y ∈ Y, AE U fun i => ev f i = y := by
  obtain ⟨B,b,c⟩ := large
  obtain ⟨hb,sub⟩ := u.parts b
  obtain ⟨y,k,a⟩ := p B b _ (graph_mem m hb (q := ev f) (by model))
    (graph_fn (fun _ e => value fn (sub e))) (fun i e => by rw [ev_graph e]; exact c i e)
  exact ⟨_,k,a.mono u fun _ _ e => (ev_graph e.1).symm.trans e.2⟩

theorem FixedHit.selector (h : FixedHit D I U Y F) (m : ModelsZF D) (u : IsMeasure D I U) :
    ∀ f ∈ D, IsFunc I Y f → (AE U fun i => ev f i ∈ ev F i) →
      ∃ y ∈ Y, AE U fun i => ev f i = y :=
  selector_of_domains m u (fun _ b _ => h.on_domain m u b)

theorem fixedHit_iff_selector (m : ModelsZF D) (u : IsMeasure D I U)
    (wo : Wellorderable D Y) :
    FixedHit D I U Y F ↔ ∀ f ∈ D, IsFunc I Y f → (AE U fun i => ev f i ∈ ev F i) →
      ∃ y ∈ Y, AE U fun i => ev f i = y := by
  classical
  refine ⟨fun h => h.selector m u,?_⟩
  intro p A ha fn sub large
  obtain ⟨L,hl,o,G,hg,g,onto⟩ := wo
  obtain ⟨i,hi,y,k⟩ := large.get u
  have h : y ∈ Y := (mem_powers.mp (value fn hi)).2 k
  obtain ⟨a,ka,_⟩ := onto y h
  have old := m.trans _ hl ka
  let T := fun i => L.sep (fun j => ev G j ∈ ev A i)
  let r := fun i => if firstIn (T i) ∈ L then firstIn (T i) else a
  let f := fun i => ev G (r i)
  have d : Fn D T := by unfold T; model
  have ef : Fn D f := by unfold f r firstIn T; model
  have t : IsFunc I Y (graphOn I f) := by
    apply graph_fn
    intro i _
    apply value g
    unfold r
    split
    · assumption
    · exact ka
  have s : AE U (fun i => ev (graphOn I f) i ∈ ev A i) := by
    apply large.mono u
    rintro i l ⟨z,b⟩
    obtain ⟨j,hj,e⟩ := onto z ((mem_powers.mp (value fn l)).2 b)
    have ne : (T i).Nonempty := ⟨j,mem_sep.mpr ⟨hj,e.symm ▸ b⟩⟩
    let v := Boundary.pick m hl o (A := L) (fun _ k => k)
    obtain ⟨j,hj,t,_⟩ := v.picks _ (d.val (m.trans _ (dom u) l)) sep_subset ne
    have eq : j = firstIn (T i) := (pair_graphOn.mp t).2
    rw [eq] at hj
    rw [ev_graph l]
    unfold f r
    rw [ite_eq_left (mem_sep.mp hj).1]
    exact (mem_sep.mp hj).2
  obtain ⟨z,hz,c⟩ := p _ (graph_mem m (dom u) ef) t
    (s.mono u (fun _ a b => sub _ a b))
  refine ⟨_,hz,(s.and u c).mono u ?_⟩
  exact fun _ _ k => k.2 ▸ k.1

theorem fixedHit_iff_partial (m : ModelsZF D) (u : IsMeasure D I U)
    (wo : Wellorderable D Y) :
    FixedHit D I U Y F ↔ ∀ B ∈ U, ∀ f ∈ D, IsFunc B Y f →
      (∀ i ∈ B, ev f i ∈ ev F i) → ∃ y ∈ Y, AE U fun i => i ∈ B ∧ ev f i = y :=
  ⟨fun h _ b _ => h.on_domain m u b,fun p =>
    (fixedHit_iff_selector m u wo).mpr (selector_of_domains m u p)⟩

theorem fixedHit_empty (u : IsMeasure D I U) : FixedHit D I U ∅ F := by
  intro A _ fn _ large
  obtain ⟨i,hi,y,k⟩ := large.get u
  exact (notMem_empty _ ((mem_powers.mp (value fn hi)).2 k)).elim

theorem no_empty_selector (u : IsMeasure D I U) (b : B ∈ U) : ¬ IsFunc B ∅ F := by
  intro fn
  obtain ⟨i,hi⟩ := u.nonempty b
  exact notMem_empty _ (value fn hi)

end
end UniversalDet.Intrinsic
