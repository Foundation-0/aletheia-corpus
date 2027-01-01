import Comparison.Clubs
import Foundations.Identify
import Foundations.AfterSolovay

/-! Berkeley 3.2 in the precise exterior world. The canonical
alphabet, the countable subsets, the two list quantifiers, and the
club order are all identified explicitly. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}

open Successor
namespace Exterior


open Foundations
variable {η : Ord}

def OutsideOrder (W I C U V : Z) :=
  OnClub W C ((CountableIn W C).sep (earlier I U V))

theorem club_test (d : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (w : ModelsZFC W) (cnt : (W : Set Z).Countable) (high : Abundant W)
    (sub : D ⊆ W) (plays : OldPlays D W) (hi : I ∈ D) (o : I.IsOrdinal)
    (u : IsMeasure D I U) (v : IsMeasure D I V) :
    Ketonen D I U V ↔ OutsideOrder W I (powers D I) U V := by
  have hx : powers D I ∈ D := d.power _ hi
  have k : comparisonSet D I U V ∈ powers D (CountableIn D (powers D I)) :=
    mem_powers.mpr ⟨comparison_internal d hi u.internal v.internal,sep_subset⟩
  rw [ketonen_iff d dc ta hi o u v,same_filter d dc ta w cnt high sub plays hx k,
    OutsideOrder,same_countable d sub plays hx]
  rfl

theorem exterior_measure (plays : OldPlays D W) (u : IsMeasure D I U) :
    Ultra W I (powers D I) U where
  onAlgebra := u.onAlgebra
  unit := u.unit
  proper := u.proper
  upward := u.upward
  inter := u.inter
  decides := u.decides
  complete := by
    intro x hx all
    exact u.complete x (plays U u.internal (fun n => ⟨_,all n⟩) hx) all

theorem canonical_algebra (w : ModelsZFC W) (cnt : (W : Set Z).Countable)
    (large : UnboundedExtendibles W) (c : ComparisonInput W Foundations.Berkeley.N)
    (hi : η.toZFSet ∈ W) :
    Foundations.Berkeley.sets W η.toZFSet = powers (Foundations.Berkeley.N W).carrier η.toZFSet := by
  obtain ⟨δ,_,d⟩ := large _ hi
  obtain ⟨_,h⟩ := c δ d
  have a := Foundations.Berkeley.algebra w cnt (unbounded_supercompacts w.1 large)
    (supercompact_of_extendible w.1 d) h η
  exact ZFSet.ext fun x => (a x).trans mem_powers.symm

structure Agreement (D W I C : Z) : Prop where
  alphabet : C = powers D I
  shared : CountableIn W C = CountableIn D C
  family : ∀ U, (U ∈ W ∧ Ultra W I C U) ↔ IsMeasure D I U
  order : ∀ U V, IsMeasure D I U → IsMeasure D I V →
    (Ketonen D I U V ↔ OutsideOrder W I C U V)

theorem agreement (d : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (w : ModelsZFC W) (cnt : (W : Set Z).Countable) (high : Abundant W)
    (sub : D ⊆ W) (plays : OldPlays D W) (hs : Measures W D)
    (hi : η.toZFSet ∈ D) (hc : C = powers D η.toZFSet) : Agreement D W η.toZFSet C := by
  subst C
  have hx : powers D η.toZFSet ∈ D := d.power _ hi
  refine ⟨rfl,same_countable d sub plays hx,?_,
    fun _ _ => club_test d dc ta w cnt high sub plays hi (isOrdinal_toZFSet η)⟩
  intro U
  exact ⟨fun k => ⟨k.2.down sub,hs.absorb η hi _ hx (fun _ => mem_powers) U k.1 k.2⟩,
    fun u => ⟨sub u.internal,exterior_measure plays u⟩⟩

theorem countable (h : Construction.Witness D W) : (D : Set Z).Countable ∧ (W : Set Z).Countable := by
  obtain ⟨_,G,_,_,cnt,_,_,e⟩ := h.presentation
  exact ⟨cnt,e.symm ▸ extension_countable cnt G⟩

def AllTests (W : Z) :=
  ∀ η : Ord, η.toZFSet ∈ W →
    Agreement (Foundations.Berkeley.N W).carrier W η.toZFSet (Foundations.Berkeley.sets W η.toZFSet)

theorem all_tests (g : Construction.Global (Foundations.Berkeley.N W).carrier K W)
    (lit : Successor.Literature Foundations.Berkeley.N Foundations.Berkeley.language)
    (meas : Measure.Literature Foundations.Berkeley.N) : AllTests W := by
  have h := g.witness
  obtain ⟨w,l,_⟩ := h.world
  have cnt := (countable h).2
  obtain ⟨b,c,_⟩ := lit W w cnt l
  exact fun η hi => agreement h.ground h.choice g.weak w cnt (abundant w.1 l b) h.sub h.plays
    (meas W w cnt l) (h.ordinals η hi) (canonical_algebra w cnt l c hi)
end Exterior

end
end UniversalDet.TA
