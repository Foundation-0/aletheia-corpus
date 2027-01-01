import Expanded.Fibers
import Expanded.Named.Parameter
import Expanded.Named.Positive
import Expanded.Existence.Algebra

/-! The exterior has many actual failures of ordinal UA. All new
applications below use the one restoration with the specified G. -/
namespace UniversalDet.Expanded
noncomputable section
open ZFSet Forcing Iteration Search.Code TA Boundary MitchellChoice
open Measure MitchellChoice.Descent Cutoffs Integration
variable {D K W G I U V T α : Z} {Ω : Cardinal.{0}} {κ : Ord}

def Pair (D W I : Z) :=
  ∃ U V, OrdNormal W I U ∧ OrdNormal W I V ∧ U ≠ V ∧
    U ∩ powers D I = V ∩ powers D I ∧
    (∃ α ∈ W, AtRank W I U α ∧ AtRank W I V α) ∧
    ¬ Mitchell W I U V ∧ ¬ Mitchell W I V U ∧ ¬ Square W I I U V ∧
    ∃ X ∈ powers W I, X ∈ U ∧ X ∉ V ∧ X ∉ D

theorem distinct (w : ModelsZF W) (o : I.IsOrdinal)
    (u : OrdNormal W I U) (mate : Mate D W I U) : Pair D W I := by
  obtain ⟨V,v,ne,e,r,x,y⟩ := mate
  exact ⟨U,V,u,v,ne,e,r,x,y,fun s => (Strict.direction w o u v ne s).elim x y,
    Canonical.separate u.toIsMeasure v.toIsMeasure ne e⟩

theorem many (j : Joint Ω D K W) (a : Actual D W G) (h : Measurable W κ) :
    Common a κ ∧ Pair D W κ.toZFSet ∧ Measurable D κ ∧
      ∀ A ∈ W, ¬ Named.Applies (insert A D) W κ.toZFSet A := by
  have x := common j a h.2.1 h.1 (Normalize.regular j.zfc h)
  refine ⟨x,?_,Normalize.inner j h,fun _ k => Named.parameter_failure_measurable j h k⟩
  obtain ⟨U,u⟩ := Normalize.normal j.zfc h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,f⟩ := x.2
  exact distinct j.zfc.1 (isOrdinal_toZFSet _) u (f.2 U u).2.1

def Failures (D W : Z) := ∀ α : Ord, α.toZFSet ∈ W → ∃ κ > α,
  ExtendibleIn W κ ∧ Measurable W κ ∧ Measurable D κ ∧ Pair D W κ.toZFSet

theorem failures (j : Joint Ω D K W) (a : Actual D W G) : Failures D W := by
  intro α hα
  obtain ⟨κ,l,k,U,u⟩ := Existence.unbounded j.zfc.1 j.exteriorLarge α hα
  have h := Normalize.measurable j.zfc.1 k.2.1 u
  have t := many j a h
  exact ⟨κ,l,k,h,t.2.2.1,t.2.1⟩

theorem failure (j : Joint Ω D K W) (a : Actual D W G) :
    Boundary.OrdinalUA D ∧ TA.UA D ∧ ¬ Boundary.OrdinalUA W ∧ ¬ TA.UA W := by
  have z : (0 : Ord).toZFSet ∈ W := by simpa using j.zfc.1.empty
  obtain ⟨κ,_,_,h,_,U,V,u,v,_,_,_,_,_,no,_⟩ := failures j a 0 z
  have bad : ¬ Boundary.OrdinalUA W :=
    fun ua => no (ua _ h.2.1.1 (isOrdinal_toZFSet κ) U V u.toIsMeasure v.toIsMeasure)
  exact ⟨j.comparisons.2.1,j.comparisons.1,bad,fun t => bad ((ordinal_iff j.zfc.1).mp t)⟩

theorem any_normal (j : Joint Ω D K W) (a : Actual D W G) (c : CardinalIn W κ)
    (u : OrdNormal W κ.toZFSet U) :
    Measurable W κ ∧ Measurable D κ ∧ Trace D κ.toZFSet (U ∩ powers D κ.toZFSet) ∧
      ∃ A ∈ W, IsFunc κ.toZFSet (powers W κ.toZFSet) A ∧
        ∃ α ∈ W, AtRank W κ.toZFSet U α ∧
          Fiber D W κ.toZFSet A (U ∩ powers D κ.toZFSet) α := by
  have h := Normalize.measurable j.zfc.1 c u
  obtain ⟨x,_,d,_⟩ := many j a h
  obtain ⟨_,_,_,_,A,hA,f,_,_,_,t⟩ := x.2
  obtain ⟨α,b,_,r⟩ := existence j.zfc c.1 (isOrdinal_toZFSet _) u
  have p := t.1 _ _ ⟨U,u,rfl,r⟩
  exact ⟨h,d,p.1,A,hA,f,α,b,r,p⟩

end
end UniversalDet.Expanded
