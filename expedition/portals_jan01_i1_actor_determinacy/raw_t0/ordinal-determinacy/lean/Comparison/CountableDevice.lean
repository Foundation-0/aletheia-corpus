import Comparison.Choose
import UniversalDet.WeakChoice

/-! Ordinary determinacy of countable alphabets in D. DC first
restricts the program to countably many states. A fixed enumeration
then determines one answer to every request by its least index. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}


namespace Ordinary
open Weak
variable {w : Program D X} {seat : Seat}

def Selects (ω P E F k z : Z) :=
  pair k z ∈ E ∧ ∃ i ∈ ω, pair i z ∈ F ∧
    ∀ j ∈ i, ∀ y ∈ P, pair j y ∈ F → pair k y ∉ E

theorem device (m : ModelsZF D) (hx : X ∈ D) (hf : F ∈ D) (w : Program D X)
    (e : Onto omegaZ (prod w.state X) F) : _root_.Nonempty (Device D w) := by
  have c : Definable (α := Fin 4) (fun _ v => Selects (v 0) (v 1) (v 2) (v 3)) := by
    intro β g k z; unfold Selects; firstOrder
  have t := m.product w.states hx
  have s := m.product (positions_in m hx) w.states
  have p : InModel D ![omegaZ,prod w.state X,w.rule,F] := by
    intro i; fin_cases i
    exact m.omega_mem
    exact t
    exact w.instructions
    exact hf
  have r := internal_pairs m (m.product s t) (@c) p
  have one (l : List (Letter X)) (a : Letter w.state) :
      ∃ z : Letter w.state × Letter X, Cut.First D omegaZ (prod w.state X) w.rule F
        (posZ l) a.val (pair z.1.val z.2.val) := by
    obtain ⟨z,hz⟩ := w.total l a
    obtain ⟨y,b,k⟩ := Cut.first_exists m w.instructions e ⟨z,mem_sep.mp hz⟩
    obtain ⟨u,i,v,j,rfl⟩ := mem_prod.mp b
    exact ⟨(⟨_,i⟩,⟨_,j⟩),k⟩
  -- This unpacks the least numbered token. The graph has already
  -- been separated in D and equality to that exact graph is proved below.
  choose pick ok using one
  have tok (l : List (Letter X)) (a : Letter w.state) :=
    pair_mem_prod.mpr ⟨(pick l a).1.property,(pick l a).2.property⟩
  refine ⟨⟨_,r,pick,?_,?_⟩⟩
  · intro l a
    obtain ⟨_,_,rfl,h,_⟩ := ok l a
    unfold Program.ask request
    exact mem_sep.mpr ⟨tok l a,h⟩
  intro l a x y
  have key := pair_mem_prod.mpr ⟨position m hx l,a.property⟩
  constructor
  · rintro ⟨_,d,_,_,rfl,rfl,h⟩
    obtain ⟨g,k⟩ := pair_filterPairs.mp h
    exact pair_inj.mp (Cut.first_unique (isFunc_iff.mp e.1).2.1 (tok l a)
      (pair_mem_prod.mp g).2 (ok l a) ⟨_,d,rfl,k⟩)
  · rintro ⟨rfl,rfl⟩
    obtain ⟨_,_,rfl,h⟩ := ok l a
    exact ⟨_,m.trans _ s key,_,m.trans _ t (tok l a),rfl,rfl,
      pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨key,tok l a⟩,h⟩⟩

theorem narrow (hb : B ∈ D) (sub : B ⊆ w.state)
    (start : w.start.val ∈ B) (av : Tape.Available w B X) (win : w.Wins seat A) :
    ∃ t : Program D X, t.state = B ∧ t.Wins seat A := by
  let t : Program D X := ⟨B,⟨_,start⟩,w.rule,hb,w.instructions,fun l r => by
    obtain ⟨z,h,k⟩ := av l r.val r.property
    exact ⟨_,mem_sep.mpr ⟨h,k⟩⟩⟩
  refine ⟨t,rfl,?_⟩
  intro x hx r hr o
  let r' : Play (Letter w.state) := fun n => incl sub (r n)
  apply win _ hx r' hr
  refine ⟨Subtype.ext (congrArg (fun z : Letter t.state => z.val) o.1),?_⟩
  intro n
  constructor
  · intro e
    have k := (o.2 n).1 e
    unfold Program.ask request at k ⊢
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨sub (r (n+1)).property,(x n).property⟩,(mem_sep.mp k).2⟩
  · exact fun e => congrArg (incl sub) ((o.2 n).2 e)
end Ordinary

end
end UniversalDet.TA
