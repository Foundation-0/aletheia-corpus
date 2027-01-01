import Literature.Restricted
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Propagation
variable {S T E H' U' V' L' : Z}


open Search.Code.Foundation


/-- A point of the ordinary ultrapower is given by an internal graph of
subsets of K. Each large set must be a member of the represented measure.
The definition imposes no simultaneous choice of these points. -/
def Internal (D K N B U : Z) :=
  ∃ F, Family D K K F ∧ ∀ A ∈ U,
    ∃ G ∈ D, IsFunc K (powers D K) G ∧ (AE N fun i => ev G i ∈ ev F i) ∧
      ∀ H ∈ names D K, (ev B H ∈ A ↔ AE N fun i => ev H i ∈ ev G i)


namespace OrdinalPower
variable (h : OrdinalPower D K N J B)
include h

theorem over_base (f : Family D K K F) (u : IsMeasure D (prod K K) U)
    (r : Rolls D N F U) : Refines D J N B U := by
  intro C c
  have m := h.zf
  have d := (u.parts c).1
  obtain ⟨g,hg,b,k⟩ := hit m h.base h.ord d (((r _ (by model)).mp
    (AE.of_mem c)).mono h.base fun i a t => t.get (f.atIndex a))
  have t := entry h.fn (name_iff.mpr ⟨hg,b⟩)
  exact ⟨_,h.new t,_,hg,t,k⟩

theorem to_pair (f : Family D K K F) (u : IsMeasure D (prod K K) U)
    (r : Rolls D N F U) (d : G ∈ D)
    (e : AE N fun i => ev G i ∈ ev F i)
    (q : ∀ H ∈ names D K, ev B H ∈ A ↔ AE N fun i => ev H i ∈ ev G i) :
    ∃ C ∈ U, CodesSet D J N B A C := by
  have m := h.zf
  have k := dom h.base
  let C := (prod K K).sep fun z => right z ∈ ev G (left z)
  have c : C ∈ D := by
    have l : Fn D left := by unfold left; model
    have y : Fn D right := by unfold right; model
    apply Rel.sep m (m.product k k)
    model
  refine ⟨C,?_,?_⟩
  · apply AE.to_mem _ u (mem_powers.mpr ⟨c,sep_subset⟩)
    rw [r _ (by model)]
    refine e.mono h.base ?_
    intro i hi j
    exact (AE.of_mem j).mono (f.atIndex hi) fun x hx z =>
      mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,hx⟩,by rwa [left_pair,right_pair]⟩
  intro x _ H _ w
  have z := q _ (pair_mem_prod.mp (h.fn.1 w)).1
  rw [ev_eq (isFunc_iff.mp h.fn).2.1 w] at z
  refine z.trans (AE.congr h.base ?_)
  intro i hi
  have g := value (h.typed w).2 hi
  simp only [node,C,mem_sep,pair_mem_prod,hi,g,true_and,left_pair,right_pair]

theorem presented (e : pair T L ∈ B) (u : IsMeasure D L U)
    (d : Window D K L N B (strip K T)) (a : Internal D K N B U) :
    Presented D K L N B (strip K T) U := by
  have m := h.zf
  obtain ⟨F,f,q⟩ := a
  obtain ⟨V,v,r⟩ := rolled m h.base f
  have sub (A : Z) (b : A ∈ U) : ∃ C ∈ V, CodesSet D J N B A C := by
    obtain ⟨G,c,_,p,j⟩ := q A b
    exact h.to_pair f v r c p j
  have cover : strip K T ∈ V := by
    by_contra bad
    obtain ⟨C,c,g⟩ := sub _ u.unit
    have v' := (v.decides _ (mem_powers.mpr ⟨d.cut,sep_subset⟩)).resolve_left bad
    obtain ⟨x,hx,H,b,p,t⟩ := h.over_base f v r _ (v.inter _ c _ v')
    have l := (g x hx H b p).mpr (t.mono h.base fun _ _ z => (mem_inter.mp z).1)
    obtain ⟨i,hi,r',s⟩ := (t.and h.base ((h.lt p e).mp l)).get h.base
    apply (mem_sdiff.mp (mem_inter.mp r').2).2
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,value (h.typed p).2 hi⟩,
      by simpa only [node,left_pair,right_pair] using s⟩
  have v' := (r (p := fun z => z ∈ strip K T) (by have j := d.cut; model)).mp (AE.of_mem cover)
  have ref := d.refines v (by
    intro C c
    have z := (v.parts c).1
    have s := (r (p := fun z => z ∈ C) (by model)).mp (AE.of_mem c)
    exact (v'.and h.base s).mono h.base fun i k t =>
      ((t.1.and (f.atIndex k) t.2).mono (f.atIndex k) fun _ _ j => mem_inter.mpr j).get (f.atIndex k))
  have eq := agree m u (d.down_measure v ref) (by
    intro A a
    obtain ⟨C,c,g⟩ := sub _ a
    exact mem_sep.mpr ⟨u.onAlgebra a,_,c,fun x b => g x (h.ordinal.mem_trans b (h.new e))⟩)
  refine ⟨F,f,v',?_⟩
  intro A a C c g
  have j := (mem_powers.mp c).1
  rw [eq,d.down_iff v ref a c g]
  exact (Iff.intro AE.of_mem (fun t => t.to_mem v c)).trans (r _ (by model))

end OrdinalPower

end Propagation

end
end UniversalDet.Literature
