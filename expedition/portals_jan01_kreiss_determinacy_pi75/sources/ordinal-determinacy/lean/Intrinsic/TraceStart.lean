import Intrinsic.Basic
import Comparison.Freeze

/-! The index of the first game is a pair. We freeze digits in
its second coordinate by a diagonal on the entire product measure. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Forcing Companion
open TA.Tuples
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

namespace FirstPlay
variable {R S P e n x : Z}

open Enumeration (Alph Pos enum_of_member)

abbrev Base (D I X : Z) := prod I (CountableIn D X)
abbrev Moves (D I X U : Z) := moves D (Base D I X) (Alph D X) U
abbrev Links (D I X U : Z) := links D (Base D I X) (Alph D X) U

structure Setup (D I X U : Z) : Prop where
  zf : ModelsZF D
  dc : DC D
  support : I ∈ D
  base : X ∈ D
  ne : X.Nonempty
  measure : IsMeasure D (Base D I X) U
  fine : ∀ x ∈ X, prod I (cone D X x) ∈ U
  diag : JointDiag D I (CountableIn D X) U X

variable (c : Setup D I X U)
include c

theorem arena : Arena D (Base D I X) (Alph D X) U := by
  refine ⟨c.zf,c.dc,Boundary.dom c.measure,sequences_in c.zf c.base,?_,c.measure⟩
  obtain ⟨x,hx⟩ := c.ne
  obtain ⟨e,k,_⟩ := enum_of_member (adjoin_countable c.zf c.base (empty_small c.zf) hx)
    ⟨x,mem_insert _ _⟩
  exact ⟨_,k⟩

theorem regressive (hr : R ∈ D) (ha : A ∈ U)
    (hit : ∀ i ∈ I, ∀ s ∈ CountableIn D X, pair i s ∈ A →
      ∃ x ∈ s, pair (pair i s) x ∈ R) :
    ∃ x ∈ X, TA.fiber (Base D I X) R x ∈ U := by
  let J := Base D I X
  have m := c.zf
  have v := c.measure
  have hj : J ∈ D := Boundary.dom v
  by_contra no
  let F := filterPairs (prod X U) (excludesRel J R)
  have code : Definable (α := Fin 2) (fun _ v => excludesRel (v 0) (v 1)) := by
    intro β g a b; unfold excludesRel; firstOrder
  have w : InModel D ![J,R] := by intro i; fin_cases i; exact hj; exact hr
  have hf : F ∈ D := internal_pairs m (m.product c.base v.internal) (@code) w
  have funF : IsFunc X U F := by
    refine ⟨by unfold F filterPairs; exact sep_subset,?_⟩
    intro x x'
    have good : TA.fiber J R x ∈ powers D J :=
      mem_powers.mpr ⟨TA.fiber_in m hj hr (m.trans _ c.base x'),sep_subset⟩
    have k := (v.decides _ good).resolve_left (fun a => no ⟨x,x',a⟩)
    refine ⟨_,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨x',k⟩,
      (excludes_iff (v.parts k).2).mpr rfl⟩,?_⟩
    intro y hy
    unfold F at hy
    obtain ⟨a,b⟩ := pair_filterPairs.mp hy
    exact (excludes_iff (v.parts (pair_mem_prod.mp a).2).2).mp b
  obtain ⟨z,hz,a,b⟩ := v.somewhere ha (c.diag F hf funF)
  obtain ⟨i,hi,s,hs,rfl⟩ := mem_prod.mp hz
  obtain ⟨x,hx,k⟩ := hit i hi s hs a
  have e := Boundary.entry funF ((countable_parts hs).2 hx)
  have t := (pair_filterPairs.mp b).2 x hx
  unfold F at e
  exact ((pair_filterPairs.mp e).2 _ (pair_mem_prod.mpr ⟨hi,hs⟩)).mp t k

def opening (w z n Y I C i t : Z) := IsFunc n Y t ∧
  ∃ a ∈ I, ∃ s ∈ C, i = pair a s ∧ ∃ e ∈ Y, pair z e ∈ t ∧ Onto w s e

def initial (D I X : Z) := filterPairs (prod (Base D I X) (Pos D X))
  (opening omegaZ (natZ 0) (natZ 1) (Alph D X) I (CountableIn D X))

set_option maxHeartbeats 800000 in
theorem legal : initial D I X ∈ Moves D I X U := by
  have d := arena c
  have m := c.zf
  have h := positions_in m d.domain
  have code : Definable (α := Fin 6) (fun _ v =>
      opening (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
    intro β g i t; unfold opening Onto; firstOrder
  have v : InModel D ![omegaZ,natZ 0,natZ 1,Alph D X,I,CountableIn D X] := by
    intro i; fin_cases i; exact m.omega_mem; exact natZ_mem m _; exact natZ_mem m _
    exact d.domain
    exact c.support
    exact countable_in m c.base
  have old : initial D I X ∈ D := internal_pairs m (m.product d.index h) (@code) v
  obtain ⟨x,hx⟩ := c.ne
  apply form d old (natZ_in_omega 1) _ (c.fine x hx)
  · intro i hi
    obtain ⟨a,ha,s,k,rfl⟩ := mem_prod.mp hi
    obtain ⟨r,b⟩ := mem_sep.mp k
    obtain ⟨e,he,o⟩ := enum_of_member r ⟨_,b⟩
    let z : Letter (Alph D X) := ⟨e,he⟩
    have p := position m d.domain [z]
    exact ⟨_,p,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨ha,r⟩,p⟩,
      posZ_isFunc [z],_,ha,_,r,rfl,_,he,posZ_at [z] 0 (by simp),o⟩⟩
  · intro z hz
    unfold initial filterPairs at hz
    obtain ⟨k,_,_,rfl,fn,_⟩ := mem_sep.mp hz
    exact ⟨_,(pair_mem_prod.mp k).1,_,(pair_mem_prod.mp k).2,rfl,fn⟩

omit c in
theorem read_initial (h : Fits (Pos D X) (pair a s) t (initial D I X)) :
    ∃ e ∈ Alph D X, pair (natZ 0) e ∈ t ∧ Onto omegaZ s e := by
  obtain ⟨_,_,h,sub⟩ := h
  unfold initial at h
  obtain ⟨_,_,_,_,_,_,eq,e,he,p,v⟩ := pair_filterPairs.mp h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  exact ⟨e,he,sub _ p,v⟩

theorem prepare_cones :
    Prepare D (fun _ H => ∀ x ∈ X, x ∈ H → prod I (cone D X x) ∈ H) := by
  have p : Definable (α := Fin 2) (fun _ v x i =>
    ∃ a ∈ v 0, ∃ s ∈ v 1, i = pair a s ∧ x ∈ s) := by intro β g x y; firstOrder
  have v : InModel D ![I,CountableIn D X] := by
    intro i; fin_cases i; exact c.support; exact countable_in c.zf c.base
  apply (Prepare.sets c.zf c.base (arena c).index (@p) v).refine_of
  intro _ _ _ H _ _ h x hx a
  have e : prod I (cone D X x) = (Base D I X).sep (fun i =>
      ∃ b ∈ I, ∃ s ∈ CountableIn D X, i = pair b s ∧ x ∈ s) := by
    ext y
    rw [mem_sep]
    constructor
    · intro k
      obtain ⟨b,hb,s,g,rfl⟩ := mem_prod.mp k
      obtain ⟨hs,r⟩ := mem_sep.mp g
      exact ⟨pair_mem_prod.mpr ⟨hb,hs⟩,_,hb,_,hs,rfl,r⟩
    · rintro ⟨_,b,hb,s,hs,rfl,r⟩
      exact pair_mem_prod.mpr ⟨hb,mem_sep.mpr ⟨hs,r⟩⟩
  rw [e]
  exact h x hx a

end FirstPlay

end
end UniversalDet.Intrinsic
