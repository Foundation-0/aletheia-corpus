import Boundary.Separation
import UniversalDet.WeakChoice
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

open Weak Weak.Device Companion

def leastPick (F A : Z) := ⋃₀ (A.sep fun x => ∀ y ∈ A, ev F y ∉ ev F x)

theorem least_mem (h : Injects X omegaZ F) (s : A ⊆ X) (a : A.Nonempty) :
    leastPick F A ∈ A := by
  obtain ⟨x,b⟩ := a
  obtain ⟨_,⟨z,t,rfl⟩,l⟩ := ZFSet.mem_wf.has_min
    {i : Z | ∃ y ∈ A, ev F y = i} ⟨_,x,b,rfl⟩
  have o : omegaZ.IsOrdinal := isOrdinal_toZFSet _
  have e : leastPick F A = z := by
    apply singleton_union t
    intro y c
    constructor
    · intro k
      rcases (o.mem (h.1 y (s c))).mem_trichotomous (o.mem (h.1 z (s t))) with u|u|u
      · exact (l _ ⟨y,c,rfl⟩ u).elim
      · exact h.2 _ (s c) _ (s t) u
      · exact (k z t u).elim
    · rintro rfl w d
      exact l _ ⟨_,d,rfl⟩
  exact e.symm ▸ t

/-- Local variant of Weak.Device.exists_device. Every answer belongs
to a single countable internal set with an old ordering. -/
theorem countable_device (m : ModelsZF D) (hx : X ∈ D) (w : Program D X)
    (small : prod w.state X ∈ CountableIn D Y) : _root_.Nonempty (Device D w) := by
  obtain ⟨N,hn,h⟩ := count_emb m small
  let F := graphOn (powers D (prod w.state X)) (leastPick N)
  have hf : F ∈ D := graph_mem m (m.power _ (m.product w.states hx))
    (by unfold leastPick; model)
  have u : UniqueValues F :=
    fun _ _ _ a b => (pair_graphOn.mp a).2.trans (pair_graphOn.mp b).2.symm
  have g (l : List (Letter X)) (r : Letter w.state) :
      ∃ z ∈ w.ask l r, pair (w.ask l r) z ∈ F := by
    have s : w.ask l r ⊆ prod w.state X := by unfold Program.ask request; exact sep_subset
    exact ⟨_,least_mem h s (w.total l r),pair_graphOn.mpr
      ⟨mem_powers.mpr ⟨w.ask_internal m hx l r,s⟩,rfl⟩⟩
  have b := w.states
  have y := m.product b hx
  have r := w.instructions
  have picks (l : List (Letter X)) (a : Letter w.state) :
      ∃ z : Letter w.state × Letter X, pair z.1.val z.2.val ∈ w.ask l a ∧
        pair (w.ask l a) (pair z.1.val z.2.val) ∈ F := by
    obtain ⟨z,hz,fz⟩ := g l a
    obtain ⟨d,rfl,_⟩ := w.decode hz
    exact ⟨d,hz,fz⟩
  choose pick hpick using picks
  refine ⟨⟨_,Device.table_mem m (positions_in m hx) b y r hf,pick,
    fun l a => (hpick l a).1,?_⟩⟩
  intro l a s x
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,h⟩
    obtain ⟨_,U,_,t,e,hU⟩ := pair_filterPairs.mp h
    have eq : U = w.ask l a := by
      ext z
      unfold Program.ask request
      rw [mem_sep]
      exact ⟨fun h => ⟨t _ h,(e _ (t _ h)).mp h⟩,fun h => (e _ h.1).mpr h.2⟩
    subst U
    exact pair_inj.mp (u (hpick l a).2 hU)
  · rintro ⟨rfl,rfl⟩
    have l' := pair_mem_prod.mpr ⟨Companion.position m hx l,a.property⟩
    have x' := pair_mem_prod.mpr ⟨(pick l a).1.property,(pick l a).2.property⟩
    refine ⟨_,m.trans _ (m.product (positions_in m hx) b) l',_,
      m.trans _ y x',rfl,rfl,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l',x'⟩,
        _,w.ask_internal m hx l a,?_,?_,(hpick l a).2⟩⟩
    · intro z h
      unfold Program.ask request at h
      exact (mem_sep.mp h).1
    · intro z hz
      unfold Program.ask request
      rw [mem_sep,and_iff_right hz]



end
end UniversalDet.Boundary

