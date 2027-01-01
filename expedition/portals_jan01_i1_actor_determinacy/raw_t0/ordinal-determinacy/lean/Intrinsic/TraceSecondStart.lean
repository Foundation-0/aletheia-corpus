import Intrinsic.TraceDecisions

/-! Play the enumeration opening with an arbitrary enlarged alphabet.
This leaves all later coordinates available for existential requests. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Forcing Companion
open TA.Tuples
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

namespace SecondPlay
variable {R S P e n x : Z}

open Enumeration (Value Fixed possibles Dom Alph enum_of_member)

abbrev Moves (D X L U : Z) := moves D (Dom D X) L U
abbrev Links (D X L U : Z) := links D (Dom D X) L U

structure Setup (D X L U : Z) : Prop where
  zf : ModelsZF D
  dc : DC D
  base : X ∈ D
  ne : X.Nonempty
  ultra : FineMeasure D X U
  alphabet : L ∈ D
  enums : Alph D X ⊆ L

variable (c : Setup D X L U)
include c

theorem arena : Arena D (Dom D X) L U := by
  have p : Enumeration.Case D X U := ⟨c.zf,c.dc,c.base,c.ne,c.ultra⟩
  obtain ⟨e,k⟩ := (Enumeration.arena p).letters
  exact ⟨c.zf,c.dc,countable_in c.zf c.base,c.alphabet,⟨_,c.enums k⟩,c.ultra.measure⟩

def openingTest (w z n Y i t : Z) := IsFunc n Y t ∧
  ∃ e ∈ Y, pair z e ∈ t ∧ Onto w i e

def initial (D X L : Z) := filterPairs (prod (Dom D X) (Positions D L))
  (openingTest omegaZ (natZ 0) (natZ 1) L)

set_option maxHeartbeats 800000 in
theorem legal : initial D X L ∈ Moves D X L U := by
  have a := arena c
  have m := c.zf
  have h := positions_in m a.domain
  have code : Definable (α := Fin 4) (fun _ v =>
      openingTest (v 0) (v 1) (v 2) (v 3)) := by
    intro β g i t; unfold openingTest Onto; firstOrder
  have v : InModel D ![omegaZ,natZ 0,natZ 1,L] := by
    intro i; fin_cases i; exact m.omega_mem; exact natZ_mem m _; exact natZ_mem m _
    exact a.domain
  have old : initial D X L ∈ D := internal_pairs m (m.product a.index h) (@code) v
  obtain ⟨x,hx⟩ := c.ne
  apply form a old (natZ_in_omega 1) _ (c.ultra.fine x hx)
  · intro i hi
    obtain ⟨r,b⟩ := mem_sep.mp hi
    obtain ⟨e,he,o⟩ := enum_of_member r ⟨_,b⟩
    let z : Letter L := ⟨e,c.enums he⟩
    have p := position m a.domain [z]
    exact ⟨_,p,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨r,p⟩,posZ_isFunc [z],
      _,c.enums he,posZ_at [z] 0 (by simp),o⟩⟩
  · intro z hz
    unfold initial filterPairs at hz
    obtain ⟨k,_,_,rfl,fn,_⟩ := mem_sep.mp hz
    exact ⟨_,(pair_mem_prod.mp k).1,_,(pair_mem_prod.mp k).2,rfl,fn⟩

omit c in
theorem read_initial (h : Fits (Positions D L) i t (initial D X L)) :
    ∃ e ∈ L, pair (natZ 0) e ∈ t ∧ Onto omegaZ i e := by
  obtain ⟨_,_,h,sub⟩ := h
  unfold initial at h
  obtain ⟨_,_,e,he,p,v⟩ := pair_filterPairs.mp h
  exact ⟨e,he,sub _ p,v⟩

theorem possible_mem (hr : R ∈ Moves D X L U) (hn : n ∈ omegaZ) :
    possibles (Dom D X) (Positions D L) L X (natZ 0) R n ∈ D := by
  have a := arena c
  have m := c.zf
  have p : Definable (α := Fin 5) (fun _ v i x =>
    ∃ t ∈ v 0, pair i t ∈ v 1 ∧ Value (v 2) (v 3) (v 4) t x) := by
    intro β g i x; unfold Value; firstOrder
  have v : InModel D ![Positions D L,R,L,natZ 0,n] := by
    intro i; fin_cases i
    exact positions_in m a.domain
    exact (data hr).1
    exact a.domain
    exact natZ_mem m _
    exact m.trans _ m.omega_mem hn
  exact internal_pairs m (m.product a.index c.base) (@p) v

theorem common_value (hr : R ∈ Moves D X L U) (hn : n ∈ omegaZ)
    (pres : ∀ i ∈ Dom D X, ∀ t ∈ Positions D L, pair i t ∈ R → Fits (Positions D L) i t (initial D X L)) :
    ∃ x ∈ X, ∃ A ∈ U, ∀ i ∈ A, ∃ t ∈ Positions D L, pair i t ∈ R ∧ Value L (natZ 0) n t x := by
  let W := possibles (Dom D X) (Positions D L) L X (natZ 0) R n
  have f := mass (arena c) hr
  have hit : ∀ i ∈ projection (Dom D X) (Positions D L) R, ∃ x ∈ i, pair i x ∈ W := by
    intro i h
    obtain ⟨hi,t,ht,p⟩ := mem_sep.mp h
    obtain ⟨e,he,k,g,_⟩ := read_initial (pres i hi t ht p)
    obtain ⟨x,s,b⟩ := (isFunc_iff.mp g).2.2 _ hn
    exact ⟨_,s,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,(countable_parts hi).2 s⟩,
      _,ht,p,_,he,k,b⟩⟩
  obtain ⟨x,hx,t⟩ := c.ultra.regressive c.zf c.base (possible_mem c hr hn) f hit
  refine ⟨x,hx,_,t,?_⟩
  intro i hi
  have k := (mem_sep.mp hi).2
  unfold possibles at k
  exact (pair_filterPairs.mp k).2

end SecondPlay

end
end UniversalDet.Intrinsic
