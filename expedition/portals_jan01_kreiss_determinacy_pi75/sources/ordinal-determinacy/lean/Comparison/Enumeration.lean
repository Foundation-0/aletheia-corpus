import Comparison.DiagonalChoice

/-! Open with a length-one tuple containing an enumeration of the
index. All enumerations allowed by the positive set are retained. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tuples
namespace Enumeration
variable {R S P e t' p q i' : Z}

abbrev Dom (D X : Z) := CountableIn D X
abbrev Alph (D X : Z) := sequences D X
abbrev Pos (D X : Z) := Positions D (Alph D X)
abbrev Moves (D X U : Z) := moves D (Dom D X) (Alph D X) U
abbrev Links (D X U : Z) := links D (Dom D X) (Alph D X) U

structure Case (D X U : Z) : Prop where
  zf : ModelsZF D
  dc : DC D
  base : X ∈ D
  ne : X.Nonempty
  ultra : FineMeasure D X U

theorem enum_of_member (s : a ∈ Dom D X) (h : a.Nonempty) :
    ∃ e ∈ Alph D X, Onto omegaZ a e := by
  obtain ⟨b,k⟩ := h
  obtain ⟨f,hf,g,t⟩ := (mem_sep.mp s).2.resolve_left (fun v => v ⟨_,k,rfl⟩)
  have fn : IsFunc omegaZ X f := by
    refine ⟨?_,g.2⟩
    intro z hz
    obtain ⟨_,hi,_,hx,rfl⟩ := mem_prod.mp (g.1 hz)
    exact pair_mem_prod.mpr ⟨hi,(countable_parts s).2 hx⟩
  exact ⟨_,mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr fn.1,hf⟩,fn⟩,g,t⟩

variable {n x : Z}
variable (c : Case D X U)
include c

theorem arena : Arena D (Dom D X) (Alph D X) U := by
  refine ⟨c.zf,c.dc,countable_in c.zf c.base,sequences_in c.zf c.base,?_,c.ultra.measure⟩
  obtain ⟨x,hx⟩ := c.ne
  obtain ⟨e,k,_⟩ := enum_of_member (adjoin_countable c.zf c.base (empty_small c.zf) hx)
    ⟨x,mem_insert _ _⟩
  exact ⟨_,k⟩

def openingTest (w z n Y S i t : Z) := i ∈ S ∧ IsFunc n Y t ∧
  ∃ e ∈ Y, pair z e ∈ t ∧ Onto w i e

def initial (D X S : Z) := filterPairs (prod (Dom D X) (Pos D X))
  (openingTest omegaZ (natZ 0) (natZ 1) (Alph D X) S)

theorem legal (hS : S ∈ U) : initial D X S ∈ Moves D X U := by
  have a := arena c
  have m := c.zf
  have h := positions_in m a.domain
  have code : Definable (α := Fin 5) (fun _ v =>
      openingTest (v 0) (v 1) (v 2) (v 3) (v 4)) := by
    intro β g i t; unfold openingTest Onto; firstOrder
  have v : InModel D ![omegaZ,natZ 0,natZ 1,Alph D X,S] := by
    intro i; fin_cases i; exact m.omega_mem; exact natZ_mem m _; exact natZ_mem m _
    exact a.domain
    exact (a.measure.parts hS).1
  have old : initial D X S ∈ D := internal_pairs m (m.product a.index h) (@code) v
  obtain ⟨x,hx⟩ := c.ne
  apply form a old (natZ_in_omega 1) _ (a.measure.inter _ hS _ (c.ultra.fine x hx))
  · intro i hi
    obtain ⟨k,l⟩ := mem_inter.mp hi
    obtain ⟨r,b⟩ := mem_sep.mp l
    obtain ⟨e,he,o⟩ := enum_of_member r ⟨_,b⟩
    let z : Letter (Alph D X) := ⟨e,he⟩
    have p := position m a.domain [z]
    exact ⟨_,p,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨r,p⟩,k,posZ_isFunc [z],
      _,he,posZ_at [z] 0 (by simp),o⟩⟩
  · intro z hz
    unfold initial filterPairs at hz
    obtain ⟨k,_,_,rfl,_,fn,_⟩ := mem_sep.mp hz
    exact ⟨_,(pair_mem_prod.mp k).1,_,(pair_mem_prod.mp k).2,rfl,fn⟩

omit c in
theorem read_initial (h : Fits (Pos D X) i t (initial D X S)) :
    i ∈ S ∧ ∃ e ∈ Alph D X, pair (natZ 0) e ∈ t ∧ Onto omegaZ i e := by
  obtain ⟨_,_,h,sub⟩ := h
  unfold initial at h
  obtain ⟨_,k,_,e,he,p,v⟩ := pair_filterPairs.mp h
  exact ⟨k,e,he,sub _ p,v⟩

def Value (Y z n t x : Z) :=
  ∃ e ∈ Y, pair z e ∈ t ∧ pair n x ∈ e

def possibles (I P Y X z R n : Z) := filterPairs (prod I X)
  fun i x => ∃ t ∈ P, pair i t ∈ R ∧ Value Y z n t x

theorem possible_mem (hr : R ∈ Moves D X U) (hn : n ∈ omegaZ) :
    possibles (Dom D X) (Pos D X) (Alph D X) X (natZ 0) R n ∈ D := by
  have a := arena c
  have m := c.zf
  have p : Definable (α := Fin 5) (fun _ v i x =>
    ∃ t ∈ v 0, pair i t ∈ v 1 ∧ Value (v 2) (v 3) (v 4) t x) := by
    intro β g i x; unfold Value; firstOrder
  have v : InModel D ![Pos D X,R,Alph D X,natZ 0,n] := by
    intro i; fin_cases i
    exact positions_in m a.domain
    exact (data hr).1
    exact a.domain
    exact natZ_mem m _
    exact m.trans _ m.omega_mem hn
  exact internal_pairs m (m.product a.index c.base) (@p) v

theorem common_value (hr : R ∈ Moves D X U) (hn : n ∈ omegaZ)
    (pres : ∀ i ∈ Dom D X, ∀ t ∈ Pos D X, pair i t ∈ R → Fits (Pos D X) i t (initial D X S)) :
    ∃ x ∈ X, ∃ A ∈ U, ∀ i ∈ A, ∃ t ∈ Pos D X, pair i t ∈ R ∧ Value (Alph D X) (natZ 0) n t x := by
  let L := possibles (Dom D X) (Pos D X) (Alph D X) X (natZ 0) R n
  have f := mass (arena c) hr
  have hit : ∀ i ∈ projection (Dom D X) (Pos D X) R, ∃ x ∈ i, pair i x ∈ L := by
    intro i h
    obtain ⟨hi,t,ht,p⟩ := mem_sep.mp h
    obtain ⟨_,e,he,k,g,_⟩ := read_initial (pres i hi t ht p)
    obtain ⟨x,s,b⟩ := (isFunc_iff.mp g).2.2 _ hn
    exact ⟨_,s,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,(countable_parts hi).2 s⟩,
      _,ht,p,_,he,k,b⟩⟩
  obtain ⟨x,hx,t⟩ := c.ultra.regressive c.zf c.base (possible_mem c hr hn) f hit
  refine ⟨x,hx,_,t,?_⟩
  intro i hi
  have k := (mem_sep.mp hi).2
  unfold possibles at k
  exact (pair_filterPairs.mp k).2

end Enumeration

end
end UniversalDet.TA
