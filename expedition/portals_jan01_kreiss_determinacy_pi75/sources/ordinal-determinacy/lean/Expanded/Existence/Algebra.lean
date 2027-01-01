import Expanded.Existence.Canonical
import Expanded.Existence.Result
import MLMain

/-! The final qualification in §21.1. Equal traces of distinct exterior
measures force an actual exterior subset missing from D. -/
namespace UniversalDet.Expanded.Canonical
noncomputable section
open ZFSet TA Measure Integration MitchellChoice
variable {Ω : Cardinal.{0}} {κ : Ord} {D K W I U V : Z}

theorem separate (u : IsMeasure W I U) (v : IsMeasure W I V)
    (ne : U ≠ V) (eq : U ∩ powers D I = V ∩ powers D I) :
    ∃ A ∈ powers W I, A ∈ U ∧ A ∉ V ∧ A ∉ D := by
  have pick : ∃ A ∈ U, A ∉ V := by
    by_contra! sub
    apply ne
    ext A
    exact ⟨sub A,fun h => (u.decides A (v.onAlgebra h)).resolve_right
      (fun k => v.excludes h (sub _ k))⟩
  obtain ⟨A,a,b⟩ := pick
  refine ⟨A,u.onAlgebra a,a,b,fun h => ?_⟩
  have old : A ∈ U ∩ powers D I := mem_inter.mpr ⟨a,mem_powers.mpr ⟨h,(u.parts a).2⟩⟩
  exact b (mem_inter.mp (eq ▸ old : A ∈ V ∩ powers D I)).1

def Smaller (D W I : Z) : Prop :=
  Foundations.Berkeley.sets W I = powers D I ∧ powers D I ⊆ powers W I ∧
  powers D I ≠ powers W I ∧ ∃ A ∈ powers W I, A ∉ D

theorem smaller (r : Joint Ω D K W) (u : IsMeasure W κ.toZFSet U)
    (v : IsMeasure W κ.toZFSet V) (ne : U ≠ V)
    (eq : U ∩ powers D κ.toZFSet = V ∩ powers D κ.toZFSet) :
    Smaller D W κ.toZFSet := by
  obtain ⟨A,h,_,_,new⟩ := separate u v ne eq
  refine ⟨(wellorder r κ (u.parts u.unit).1).1,?_,?_,A,h,new⟩
  · intro B k
    exact mem_powers.mpr ⟨r.inner.sub (mem_powers.mp k).1,(mem_powers.mp k).2⟩
  · intro e
    exact new (mem_powers.mp (e.symm ▸ h : A ∈ powers D κ.toZFSet)).1

def Gap (D W : Z) : Prop :=
  (∀ κ : Ord, CardinalIn W κ → Ordinal.omega0 < κ →
    ∀ U, OrdNormal W κ.toZFSet U → Smaller D W κ.toZFSet) ∧
  ∀ α : Ord, α.toZFSet ∈ W → ∃ κ > α, ExtendibleIn W κ ∧ Smaller D W κ.toZFSet

theorem gap (r : Joint Ω D K W) (a : MitchellChoice.Results D W) : Gap D W := by
  have each (κ : Ord) (c : CardinalIn W κ) (big : Ordinal.omega0 < κ)
      (U : Z) (u : OrdNormal W κ.toZFSet U) : Smaller D W κ.toZFSet := by
    obtain ⟨V,v,ne,e,_⟩ := ((a κ c big).2 U u).2
    exact smaller r u.toIsMeasure v.toIsMeasure ne e
  refine ⟨each,?_⟩
  intro α h
  obtain ⟨κ,t,k,U,u⟩ := Existence.unbounded r.zfc.1 r.exteriorLarge α h
  exact ⟨κ,t,k,each κ k.2.1 k.1 U u⟩

theorem with_gap (r : Joint Ω D K W) (b : Limit.Basis D) : Scope D W ∧ Gap D W :=
  ⟨on_pair r,gap r (MitchellChoice.results r b)⟩

end
end UniversalDet.Expanded.Canonical
