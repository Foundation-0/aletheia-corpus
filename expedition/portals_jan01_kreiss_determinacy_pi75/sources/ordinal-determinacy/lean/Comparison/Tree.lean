import Comparison.Tower
import Comparison.Restricted

/-! Nodes record a whole answer tape, a fixed index and a tuple.
Rank the nodes on the ambient product, isolating non-nodes. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tape
namespace Tuples
variable {R S P n k j x y p q r l G O E N : Z} {w : Weak.Program D X}

def Token (D p i b R : Z) := ∃ z ∈ D, z = pair b R ∧ pair i z ∈ p

def Valid (D ω z O B X C q E I P p a t : Z) :=
  ∀ i ∈ ω, ∀ b ∈ B, ∀ R ∈ X, Token D p i b R →
    Fits P a t R ∧
    (∀ j ∈ ω, Succ i j → ∀ d ∈ B, ∀ S ∈ X, Token D p j d S →
      (i ∈ O → Sub S R) ∧ (i ∉ O → Grow I P R S)) ∧
    (∀ h ∈ D, Sub h p → ∀ l ∈ D, ∀ r ∈ B, View z C B X q h i l r →
      (i ∈ O → ∃ u ∈ D, ∃ v ∈ D, u = pair l r ∧ v = pair b R ∧ pair u v ∈ E) ∧
      (i ∉ O → b = r))

def Last (D ω O B X C p a t : Z) :=
  ∃ i ∈ O, ∃ n ∈ ω, Succ i n ∧ IsFunc n C p ∧
    ∃ b ∈ B, ∃ R ∈ X, Token D p i b R ∧ pair a t ∈ R

def nodes (D I Y B X : Z) :=
  prod (Positions D (prod B X)) (prod I (Positions D Y))

def Good (D ω z O B X C q E I P u : Z) :=
  ∃ p ∈ D, ∃ a ∈ I, ∃ t ∈ P, ∃ v ∈ D,
    u = pair p v ∧ v = pair a t ∧ Last D ω O B X C p a t ∧ Valid D ω z O B X C q E I P p a t

def stages (w : Weak.Program D X) (I Y : Z) :=
  (nodes D I Y w.state X).sep (Good D omegaZ (natZ 0) (Weak.Device.rounds .first D)
    w.state X (prod w.state X) w.start.val w.rule I (Positions D Y))

def Child (D ω C I P u v : Z) :=
  ∃ p ∈ D, ∃ q ∈ D, ∃ a ∈ I, ∃ s ∈ P, ∃ t ∈ P, ∃ b ∈ D, ∃ d ∈ D,
    u = pair p b ∧ v = pair q d ∧ b = pair a s ∧ d = pair a t ∧
    Prolong p q ∧ Prolong s t ∧
    ∃ i ∈ ω, ∃ j ∈ ω, ∃ k ∈ ω, Succ i j ∧ Succ j k ∧ IsFunc i C p ∧ IsFunc k C q

def children (w : Weak.Program D X) (I Y : Z) :=
  filterPairs (prod (stages w I Y) (stages w I Y))
    (Child D omegaZ (prod w.state X) I (Positions D Y))

theorem nodes_mem (m : ModelsZF D) (hi : I ∈ D) (hy : Y ∈ D)
    (hb : B ∈ D) (hx : X ∈ D) : nodes D I Y B X ∈ D :=
  m.product (positions_in m (m.product hb hx)) (m.product hi (positions_in m hy))

set_option maxHeartbeats 1000000 in
theorem stages_mem (m : ModelsZF D) (hi : I ∈ D) (hy : Y ∈ D)
    (hx : X ∈ D) (w : Weak.Program D X) : stages w I Y ∈ D := by
  have h : Expressible (fun W (v : Option (Fin 10) → Z) =>
    Good W (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4))
      (v (some 5)) (v (some 6)) (v (some 7)) (v (some 8)) (v (some 9)) (v none)) := by
    unfold Good Last Valid Token Fits Grow Prolong Sub View Succ
    firstOrder
  exact h.sep m (nodes_mem m hi hy w.states hx)
    ![omegaZ,natZ 0,Weak.Device.rounds .first D,w.state,X,prod w.state X,
      w.start.val,w.rule,I,Positions D Y] (by
    intro i; fin_cases i
    exact m.omega_mem
    exact natZ_mem m _
    exact Weak.Device.rounds_mem m _
    exact w.states
    exact hx
    exact m.product w.states hx
    exact m.trans _ w.states w.start.property
    exact w.instructions
    exact hi
    exact positions_in m hy)

theorem children_mem (m : ModelsZF D) (hi : I ∈ D) (hy : Y ∈ D)
    (hx : X ∈ D) (w : Weak.Program D X) : children w I Y ∈ D := by
  have c : Definable (α := Fin 4) (fun W v => Child W (v 0) (v 1) (v 2) (v 3)) := by
    intro β f u v; unfold Child Prolong Sub Succ; firstOrder
  have a := stages_mem m hi hy hx w
  have v : InModel D ![omegaZ,prod w.state X,I,Positions D Y] := by
    intro i; fin_cases i; exact m.omega_mem; exact m.product w.states hx; exact hi; exact positions_in m hy
  exact internal_pairs m (m.product a a) (@c) v

def Certified (w : Weak.Program D X) (I Y p a t : Z) :=
  Valid D omegaZ (natZ 0) (Weak.Device.rounds .first D) w.state X (prod w.state X)
    w.start.val w.rule I (Positions D Y) p a t

theorem certified (e : pair p (pair a t) ∈ stages w I Y) : Certified w I Y p a t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,l,r,_,k⟩ := mem_sep.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp l
  obtain ⟨rfl,rfl⟩ := pair_inj.mp r
  exact k

theorem child (e : pair (pair p (pair a s)) (pair q (pair b t)) ∈ children w I Y) :
    a = b ∧ Prolong p q ∧ Prolong s t ∧ Certified w I Y q b t := by
  unfold children at e
  obtain ⟨k,_,_,_,_,_,_,_,_,_,_,_,_,_,_,l,r,i,j,h,g,_⟩ := pair_filterPairs.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp l
  obtain ⟨rfl,rfl⟩ := pair_inj.mp r
  obtain ⟨rfl,rfl⟩ := pair_inj.mp i
  obtain ⟨rfl,rfl⟩ := pair_inj.mp j
  exact ⟨rfl,h,g,certified (pair_mem_prod.mp k).2⟩

end Tuples

end
end UniversalDet.TA
