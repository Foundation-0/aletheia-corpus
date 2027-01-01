import Expanded.Failure
import Cutoffs.Measurable

/-! The three comparison problems at the very same ordinal.
No agreement of cardinals between W and D at any higher ordinal. -/
namespace UniversalDet.Expanded
noncomputable section
open ZFSet Forcing Iteration Search.Code Search.Code.Small TA Boundary MitchellChoice
open Measure MitchellChoice.Descent Cutoffs Integration Limit.Packing
variable {D K W G I T α : Z} {Ω : Cardinal.{0}} {κ τ : Ord}

def CanonicalAt (D X : Z) :=
  FineMeasure D X (quasi D X) ∧ ∀ U, FineMeasure D X U → U = quasi D X

def Larger (D : Z) (κ τ : Ord) :=
  let X := κ.toZFSet
  let Y := τ.toZFSet
  CanonicalAt D X ∧ CanonicalAt D Y ∧
    Boundary.Projects D (CountableIn D X) (CountableIn D Y) (quasi D X) (quasi D Y) (fun t => t ∩ X) ∧
    Excluded D κ τ

def CutAt (D : Z) (κ : Ord) :=
  Measurable D κ ∧ (∀ τ : Ord, CardinalIn D τ → κ < τ → Larger D κ τ) ∧
    ∃ τ : Ord, Next D κ τ ∧ CardinalIn D τ ∧ κ < τ ∧ Larger D κ τ

theorem larger (j : Joint Ω D K W) (h : Measurable W κ) : CutAt D κ := by
  have d := Normalize.inner j h
  have k := d.2.1.1
  have can : ∀ X ∈ D, CanonicalAt D X :=
    fun _ x => ⟨quasi_ultra j.zf j.dc j.ta x, fun _ u => fine_eq_quasi j.zf j.dc j.ta x u⟩
  have l : ∀ τ : Ord, CardinalIn D τ → κ < τ → Larger D κ τ :=
    fun _ c t => ⟨can _ k,can _ c.1,projects j.zf j.dc j.ta k c.1 (sub t.le),
      Cutoffs.measurable j.zf j.dc j.ta d c t⟩
  obtain ⟨τ,n⟩ := next_exists j.zf k
  have c := n.initial j.zf k
  have t := n.above j.zf k
  exact ⟨d,l,τ,n,c,t,l τ c t⟩

def Three (D W I A T α : Z) (κ : Ord) :=
  I = κ.toZFSet ∧ Trace D I T ∧
    (∀ U, IsMeasure D I U → Square D I I T U) ∧
    CutAt D κ ∧ Fiber D W I A T α

theorem three (j : Joint Ω D K W) (a : Actual D W G) (h : Measurable W κ) :
    let I := κ.toZFSet
    ∃ i ≤ κ, ∃ M g, ∃ A ∈ W, IsFunc I (powers W I) A ∧ Tests a κ i M g A ∧
      Named.OneSequence W I A ∧ AllFamilies D M W I A ∧ Full D W I A ∧
      ∀ T α, Realized D W I T α → Three D W I A T α κ := by
  obtain ⟨i,l,M,g,A,hA,seq,t,n,b,f⟩ := (many j a h).1.2
  refine ⟨i,l,M,g,A,hA,seq,t,n,b,f,?_⟩
  intro T α r
  have p := f.1 T α r
  have k := (Normalize.inner j h).2.1.1
  exact ⟨rfl,p.1,fun U u => j.comparisons.2.1 _ k (isOrdinal_toZFSet _) _ U
    p.1.2.1.toIsMeasure u,larger j h,p⟩

/-- Recover the previous two conclusions using the very same A. -/
theorem legacy (j : Joint Ω D K W) (a : Actual D W G) : MitchellChoice.Results D W := by
  intro κ c big
  constructor
  · intro reg
    obtain ⟨_,_,_,M,_,A,hA,seq,t,_,b,_⟩ := common j a c big reg
    have s := t.1.1
    refine ⟨M,s.below,fun _ h => s.inside (t.1.2.2.2.2.1 h),A,hA,seq,?_⟩
    intro B hb ne named u
    exact b.1.1 B ne (Named.defined j.zfc.1 hb named)
      ((Named.family_iff j.zfc.1 c big.le reg hb).mpr u)
  intro U u
  obtain ⟨ord,_,_,_,_,A,hA,seq,_,_,_,f⟩ := common j a c big (normal_regular j.zfc.1 u)
  exact ⟨⟨ord,A,hA,seq,fun _ v => (f.2 _ v).1⟩,(f.2 U u).2.1⟩

end
end UniversalDet.Expanded
