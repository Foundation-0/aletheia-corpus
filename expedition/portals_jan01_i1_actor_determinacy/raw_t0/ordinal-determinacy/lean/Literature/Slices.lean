import Literature.Window
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Propagation
variable {S T E H' U' V' L' : Z}


namespace Window
variable (h : Window D K L N B S)
include h


theorem node_mem (ha : a ∈ L) (hf : F ∈ D) (e : pair F a ∈ B) (hi : i ∈ K) :
    node F i ∈ prod K K := pair_mem_prod.mpr ⟨hi,value (h.typed _ ha _ hf e) hi⟩

theorem slices (hf : F ∈ D) :
    ∃ g, Fn D g ∧ ∀ i ∈ omegaZ,
      g i ∈ powers D (prod K K) ∧ CodesSet D L N B (ev F i) (g i) := by
  have m := h.zf
  have hk := dom h.base
  have hh := m.product hk hk
  have l : Fn D left := by unfold left; model
  have r : Fn D right := by unfold right; model
  let E := (prod L L).sep fun z => right z ∈ ev F (left z)
  have e : E ∈ powers D (prod L L) :=
    mem_powers.mpr ⟨Rel.sep m (m.product h.domain h.domain) (by model),sep_subset⟩
  obtain ⟨R,hr,c⟩ := h.lift E e
  let g := fun i => (prod K K).sep fun z => pair (pair (left z) i) z ∈ R
  have k : Fn D g := by unfold g; model
  refine ⟨g,k,?_⟩
  intro i hi
  have d := m.trans _ m.omega_mem hi
  refine ⟨mem_powers.mpr ⟨k.val d,sep_subset⟩,?_⟩
  intro a ha f u p
  have t := c _ (h.omega hi) _ (graph_mem m hk (q := fun _ => i) (by model))
    (h.numerals i hi) a ha f u p
  have b := pair_mem_prod.mpr ⟨h.omega hi,ha⟩
  rw [show pair i a ∈ E ↔ a ∈ ev F i by simp only [E,mem_sep,b,left_pair,right_pair,true_and]] at t
  refine t.trans (AE.congr h.base ?_)
  intro j hj
  have x := h.node_mem ha u p hj
  simp only [g,mem_sep,node,left_pair,ev_graph hj]
  exact (and_iff_right x).symm

theorem comp {C : Z} (a : CodesSet D L N B A C) (c : C ∈ D) :
    CodesSet D L N B (L \ A) (prod K K \ C) := by
  intro x hx f hf p
  have m := h.zf
  rw [mem_sdiff,and_iff_right hx,a x hx f hf p]
  constructor
  · intro w
    exact (AE.other w m h.base (by unfold node; model)).mono h.base fun _ hi e =>
      mem_sdiff.mpr ⟨h.node_mem hx hf p hi,e⟩
  intro u w
  obtain ⟨_,_,e,r⟩ := (u.and h.base w).get h.base
  exact (mem_sdiff.mp e).2 r

theorem represents (ha : A ∈ powers D L) :
    ∃ C ∈ powers D (prod K K), CodesSet D L N B A C := by
  have m := h.zf
  have q := (mem_powers.mp ha).1
  obtain ⟨g,_,e⟩ := h.slices (graph_mem m m.omega_mem (q := fun _ => A) (by model))
  have t := e _ (natZ_in_omega 0)
  rw [ev_graph (natZ_in_omega 0)] at t
  exact ⟨_,t⟩



theorem down_measure (t : IsMeasure D (prod K K) T) (r : Refines D L N B T) :
    IsMeasure D L (descend D L N B T) := by
  have m := h.zf
  have d := h.down_fn.val t.internal
  apply from_tests m h.domain d sep_subset
  · intro A a
    obtain ⟨C,c,p⟩ := h.represents a
    rcases t.decides _ c with b|b
    · exact .inl ((h.down_iff t r a c p).mpr b)
    have z : L \ A ∈ powers D L :=
      mem_powers.mpr ⟨m.difference h.domain (mem_powers.mp a).1,fun _ e => (mem_sdiff.mp e).1⟩
    exact .inr (mem_sep.mpr ⟨z,_,b,h.comp p (mem_powers.mp c).1⟩)
  intro s hs
  have k : small D s := count_of_lists m (countable_parts hs).1 (fun _ e => e) (lists_of_count hs m)
  obtain ⟨F,hf,e,_⟩ := k.list m
  obtain ⟨g,hg,j⟩ := h.slices hf
  have w : small D omegaZ := omega_small m (fun _ u => u)
  have z := AE.count m t w (P := fun i y => ev F i ∈ descend D L N B T → y ∈ g i)
    (by model) fun i b => by
      by_cases yes : ev F i ∈ descend D L N B T
      · have q := (h.down_iff t r (mem_sep.mp yes).1 (j i b).1 (j i b).2).mp yes
        exact (AE.of_mem q).mono t fun _ _ u _ => u
      exact .of_all t fun _ _ u => (yes u).elim
  obtain ⟨C,c,v⟩ := z
  obtain ⟨a,ha,f,u,p,y⟩ := r C c
  refine ⟨_,ha,?_⟩
  intro A a b
  obtain ⟨i,hi,rfl⟩ := e A a
  exact ((j i hi).2 _ ha f u p).mpr (y.mono h.base fun _ _ l => v _ l i hi b)

end Window

end Propagation

end
end UniversalDet.Literature
