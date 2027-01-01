import Expanded.Named.Result
import Expanded.Named.Normalization
namespace UniversalDet.Expanded.Named
noncomputable section
open ZFSet Forcing Iteration TA Search.Code MitchellChoice
variable {D K M W I C U B A : Z} {Ω : Cardinal.{0}} {κ : Ord}

/-- The entire collection of uniform ultrafilters is definable from I alone. -/
theorem all_defined (m : ModelsZF W) (hi : I ∈ W) (hD : I ∈ D) :
    ∃ B, Defines D W B ∧ ∀ U, U ∈ B ↔ Uniform W I U := by
  let P := fun W I U => ∃ C ∈ W, Power W I C ∧ Test W I C U
  have e : Expressible (fun Y (v : Option (Fin 1) → Z) => P Y (v (some 0)) (v none)) := by
    unfold P Power
    apply Expressible.bound
    apply Expressible.conj
    · firstOrder
    apply test_code
  let B := (powers W (powers W I)).sep (P W I)
  have h : B ∈ W := e.sep m (m.power _ (m.power _ hi)) (fun _ => I) (fun _ => hi)
  have iff (U) (u : U ∈ W) : P W I U ↔ Uniform W I U := by
    constructor
    · rintro ⟨C,c,p,t⟩
      obtain rfl := (power_iff m c).mp p
      exact (test_iff u).mp t
    exact fun t => ⟨_,m.power _ hi,(power_iff m (m.power _ hi)).mpr rfl,(test_iff u).mpr t⟩
  have spec (U) : U ∈ B ↔ Uniform W I U :=
    ⟨fun a => (iff U (m.trans _ h a)).mp (mem_sep.mp a).2,fun a =>
      mem_sep.mpr ⟨mem_powers.mpr ⟨a.1,a.2.1.onAlgebra⟩,(iff U a.1).mpr a⟩⟩
  refine ⟨_,defined m h ?_,spec⟩
  obtain ⟨φ,c⟩ := e
  refine ⟨1,φ,fun _ => I,fun _ => hD,?_⟩
  intro U u
  exact (spec U).trans ((iff U u).symm.trans
    (c W m.trans (fun _ => False) _ (InModel.cons (v := fun _ : Fin 1 => I) (fun _ => hi) u)).symm)

/-- Allowing A itself as a parameter is impossible as soon as there is a
uniform ultrafilter. The argument does not assume the unexpanded pattern law. -/
theorem parameter_failure (m : ModelsZF W) (hi : I ∈ W) (hD : I ∈ D) (sub : I ⊆ D)
    (ha : A ∈ W) (u : Uniform W I U) : ¬ Applies (insert A D) W I A := by
  intro p
  have a : Applies D W I A := applies_mono (fun _ h => mem_insert_of_mem _ h) p
  obtain ⟨B,d,t⟩ := all_defined m hi hD
  have ne : I.Nonempty := by
    by_contra h
    have z : I = ∅ := by
      ext i
      exact ⟨fun q => (h ⟨i,q⟩).elim,fun q => (notMem_empty _ q).elim⟩
    exact u.2.1.proper (z ▸ u.2.1.unit)
  obtain ⟨i,q⟩ := ne
  obtain ⟨C,k,l,_,all,no⟩ := obstruction m hi sub ha a _ ⟨_,(t _).mpr u⟩ d
    (fun _ b => (t _).mp b) i q
  exact no (p C k l all).1

/-- Every W-measurable supplies a concrete obstruction, for every potential
list of tests in W. In particular allowing the list as a parameter would
invalidate the simultaneous assertion at this cardinal. -/
theorem parameter_failure_measurable (r : Integration.Joint Ω D K W)
    (h : Cutoffs.Measurable W κ) (ha : A ∈ W) :
    ¬ Applies (insert A D) W κ.toZFSet A := by
  obtain ⟨_,u⟩ := Normalize.normal r.zfc h
  have c := h.2.1
  have d := (Normalize.cardinal r c).1
  exact parameter_failure r.zfc.1 c.1 d (fun _ t => r.zf.trans _ d t) ha
    (uniform_of_tails r.zfc.1 c (normal_regular r.zfc.1 u) u.internal
      (ordinary u.toIsMeasure.toUltra) u.tails)

end
end UniversalDet.Expanded.Named
