import Descent.Result

namespace VerificationMaster.Descent
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical

def Ordered (D K L M B : Z) :=
  ∀ a ∈ L, ∀ i ∈ a, ∀ f ∈ reg D K, pair f i ∈ B →
    ∀ g ∈ reg D K, pair g a ∈ B → Lower M f g

def Rich (D K L : Z) :=
  ∃ M B R, Points D K L M B ∧ Ordered D K L M B ∧ Table D K L M R ∧ TwoSided D K L M B R

theorem Rich.presentation (h : Rich D K L) : PresentedAt D K L := by
  obtain ⟨M,B,R,p,_,q,t⟩ := h
  exact ⟨_,_,_,p,q,t⟩

theorem index_lower (p : Points D K L M B) (r : Ordered D K L M B)
    (h : OrdinalPower D K M J G) (o : L.IsOrdinal) :
    ∀ a ∈ L, ∀ f ∈ reg D K, pair f a ∈ B → a ⊆ ev G f := by
  intro a
  induction a using ZFSet.mem_wf.induction with
  | h a ih =>
    intro i f x y b d
    obtain ⟨g,l,t⟩ := p.total _ (o.mem_trans d i)
    have a' := (mem_sep.mp x).1
    have b' := (mem_sep.mp l).1
    obtain ⟨_,v,_⟩ := h.fn.2 _ a'
    obtain ⟨_,u,_⟩ := h.fn.2 _ b'
    have hi : ev G g ∈ ev G f := by
      rw [ev_eq (isFunc_iff.mp h.fn).2.1 u,ev_eq (isFunc_iff.mp h.fn).2.1 v]
      exact (h.lt u v).mpr (r _ i _ d _ l t _ x y)
    have w := ih _ d (o.mem_trans d i) _ l t
    by_contra z
    have k := ((o.mem (o.mem_trans d i)).notMem_iff_subset
      (h.ordinal.mem (value h.fn a'))).mp z
    exact mem_irrefl _ (w (k hi))

theorem positive (p : Points D K L M B) (r : Ordered D K L M B)
    (h : OrdinalPower D K M J G) (o : L.IsOrdinal) (v : omegaZ ∈ L) :
    AE M fun i => (∅ : Z) ∈ i := by
  obtain ⟨a,b⟩ := (show omegaZ.Nonempty from ⟨_,natZ_in_omega 0⟩)
  obtain ⟨f,c,e⟩ := p.total _ (o.mem_trans b v)
  obtain ⟨g,d,u⟩ := p.total _ v
  have w := r _ v _ b _ c e _ d u
  refine w.mono h.base ?_
  intro i t y
  rcases (mem_sep.mp d).2 i t with l|l
  · by_contra q
    exact notMem_empty _ (((isOrdinal_empty.notMem_iff_subset (h.ord.mem t)).mp q) l)
  exact (notMem_empty _ (l ▸ y)).elim

theorem high (p : Points D K L M B) (r : Ordered D K L M B)
    (h : OrdinalPower D K M J G) (o : L.IsOrdinal) (v : omegaZ ∈ L) :
    L ∈ J := by
  have m := h.zf
  have k := dom h.base
  have s := positive p r h o v
  have e := index_lower p r h o
  let F := graphOn K (fun i => i)
  have w : F ∈ names D K := name_iff.mpr
    ⟨graph_mem m k (by model),graph_fn fun _ a => a⟩
  obtain ⟨x,a,_⟩ := h.fn.2 _ w
  have y := (pair_mem_prod.mp (h.fn.1 a)).2
  have l : L ⊆ x := by
    intro i t
    obtain ⟨g,b,u⟩ := p.total _ t
    obtain ⟨j,d,_⟩ := h.fn.2 _ (mem_sep.mp b).1
    have z := e _ t _ b u
    rw [ev_eq (isFunc_iff.mp h.fn).2.1 d] at z
    have lt : j ∈ x := (h.lt d a).mpr <| s.mono h.base fun i r c => by
      unfold F
      rw [ev_graph r]
      exact ((mem_sep.mp b).2 i r).elim id fun y => y.symm ▸ c
    by_contra q
    have sub := ((o.mem t).notMem_iff_subset (h.ordinal.mem y)).mp q
    exact mem_irrefl _ (z (sub lt))
  by_contra q
  exact mem_irrefl _ (l ((o.notMem_iff_subset h.ordinal).mp q y))

theorem heights (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D T)
    (k : K ∈ T) (d : Initial D K) (r : ∀ L ∈ T, omegaZ ∈ L → Rich D K L) :
    ∀ L ∈ T, ∃ M J G, OrdinalPower D K M J G ∧ L ∈ J := by
  have b (L : Z) (l : L ∈ T) (e : omegaZ ∈ L) :
      ∃ M J G, OrdinalPower D K M J G ∧ L ∈ J := by
    obtain ⟨M,B,_,p,f,q,_⟩ := r L l e
    obtain ⟨J,G,h⟩ := collapse w lr ad t k q.base
    exact ⟨_,_,_,h,high p f h (t.2.1.mem l) e⟩
  intro L l
  by_cases e : omegaZ ∈ L
  · exact b L l e
  obtain ⟨_,_,_,h,z⟩ := b K k d.1
  have a : L ⊆ omegaZ := (((t.2.1.mem k).mem d.1).notMem_iff_subset (t.2.1.mem l)).mp e
  refine ⟨_,_,_,h,?_⟩
  by_contra q
  have y := ((t.2.1.mem l).notMem_iff_subset h.ordinal).mp q
  exact mem_irrefl _ (a (y (h.ordinal.mem_trans d.1 z)))

end
end VerificationMaster.Descent
