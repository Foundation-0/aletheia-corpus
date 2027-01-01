import Expanded.Named.Evaluation
import Expanded.Named.Parameter
import Expanded.Named.Tuple

/-! Independent signature checks for named families, normalization and
the literal evaluation map, with definitional expansions of key clauses. -/
namespace UniversalDet.Expanded
noncomputable section
open ZFSet Forcing Iteration TA Search.Code MitchellChoice Named Measure
variable {Ω : Cardinal.{0}} {D W M K B A U I : Z} {κ η : Ord}

example (m : ModelsZF W) (c : CardinalIn W κ) (large : Ordinal.omega0 ≤ κ)
    (reg : RegularBound W κ) :
    (U ∈ W ∧ FiniteUltra W κ.toZFSet U ∧ ∀ X ∈ U,
      ∃ f ∈ W, Onto κ.toZFSet X f ∧ Bounds.Injects κ.toZFSet X f) ↔
    U ∈ W ∧ FiniteUltra W κ.toZFSet U ∧
      ∀ i ∈ κ.toZFSet, κ.toZFSet.sep (fun x => i ∈ x) ∈ U :=
  uniform_iff m c large reg

example (m : ModelsZF W) (c : CardinalIn W κ) (large : Ordinal.omega0 ≤ κ)
    (reg : RegularBound W κ) (h : B ∈ W) :
    (∀ U ∈ B, Uniform W κ.toZFSet U) ↔
      ∀ U ∈ B, FiniteUltra W κ.toZFSet U ∧ Tails κ.toZFSet U :=
  family_iff m c large reg h

example (m : ModelsZF W) (hb : B ∈ W) :
    NamedFamily D W B ↔ B ∈ W ∧ ∃ (n : ℕ) (φ : Form (Option (Fin n))) (v : Fin n → Z),
      (∀ j, v j ∈ D) ∧ ∀ x ∈ W, Holds W φ (bindVar x v) ↔ x = B :=
  named_iff m hb

example (m : ModelsZF W) (c : CardinalIn W κ)
    (large : Ordinal.omega0 < κ) (reg : RegularBound W κ)
    (s : D ⊆ M) (o : ∀ i ∈ W, i.IsOrdinal → i ∈ D) (a : A ∈ W)
    (p : ∀ B ∈ W, B.Nonempty → NamedFamily M W B →
      TailFamily W κ.toZFSet B → Patterns W κ.toZFSet A B) :
    let I := κ.toZFSet
    Applies M W I A ∧ Applies D W I A ∧
    (∀ C, C.Nonempty → OD W C → (∀ V ∈ C, Uniform W I V) → Patterns W I A C) ∧
    (∀ V, Uniform W I V → ¬ Defines M W V ∧ ¬ Defines D W V ∧ ¬ OD W V) ∧
    (∀ C, C.Nonempty → Defines D W C → (∀ V ∈ C, Uniform W I V) → ∀ i ∈ I,
      ∃ S, S.Nonempty ∧ Defines (insert A D) W S ∧
        (∀ V, V ∈ S ↔ V ∈ C ∧ ∃ Y ∈ V, pair i Y ∈ A) ∧
        (∀ V ∈ S, Uniform W I V) ∧ ¬ AllVerdicts W I A S) :=
  consequences m c large reg s o a p

example (m : ModelsZF W) (hi : I ∈ W) (n : I.Nonempty) (a : Applies D W I A)
    (u : Uniform W I U) : ¬ Defines D W U :=
  no_uniform m hi n a u

example (m : ModelsZF W) (hi : I ∈ W) (d : I ∈ D) (s : I ⊆ D)
    (a : A ∈ W) (u : Uniform W I U) :
    ¬ ∀ C, C.Nonempty → Defines (insert A D) W C → (∀ V ∈ C, Uniform W I V) →
      Patterns W I A C :=
  parameter_failure m hi d s a u

example (r : Integration.Joint Ω D K W) (h : Cutoffs.Measurable W κ) (a : A ∈ W) :
    ¬ Applies (insert A D) W κ.toZFSet A :=
  parameter_failure_measurable r h a

example (r : Integration.Joint Ω D K W) :
    Defines D W B ↔ ∃ b : Ord, b.toZFSet ∈ W ∧ B ∈ rankIn W b ∧
      ∃ (n : ℕ) (p : Form (Option (Fin n))) (v : Fin n → Z),
        (∀ i, v i ∈ D) ∧ (∀ i, v i ∈ rankIn W b) ∧
        ∀ Y ∈ rankIn W b, Holds (rankIn W b) p (bindVar Y v) ↔ Y = B :=
  rank_iff r

example (r : Integration.Joint Ω D K W) : OverRank D W B ↔ Internal W B :=
  rank_iff_internal r

example (r : Integration.Joint Ω D K W) : Defines D W B ↔ Internal W B :=
  internal_unrestricted r

example {n : ℕ} {p : Form (Option (Fin n))} {v : Fin n → Z}
    (w : Construction.Witness D W) (hb : B ∈ W) (hv : InModel W v)
    (u : ∀ y ∈ W, Holds W p (bindVar y v) ↔ y = B) :
    ∃ b : Ord, b.toZFSet ∈ W ∧ B ∈ rankIn W b ∧ (∀ i, v i ∈ rankIn W b) ∧
      ∀ y ∈ rankIn W b, Holds (rankIn W b) p (bindVar y v) ↔ y = B :=
  reflect_tuple w hb hv u

example {n : ℕ} {p : Form (Option (Fin n))} {v : Fin n → Z}
    (m : ModelsZF W) (b : η.toZFSet ∈ W) (hb : B ∈ rankIn W η)
    (hv : InModel (rankIn W η) v)
    (u : ∀ y ∈ rankIn W η, Holds (rankIn W η) p (bindVar y v) ↔ y = B) :
    ∀ y ∈ W, Holds W (fromRank p) (bindVar y (bindVar η.toZFSet v)) ↔ y = B :=
  lift_tuple m b hb hv u

example {ι : Type} (i : ι) : Expressible (fun W v => Internal W (v i)) :=
  internal_code i

example {ι : Type} (i : ι) : Expressible (fun W v => ∃ A ∈ W, OneSequence W (v i) A) :=
  pattern_code i

example (r : Integration.Joint Ω D K W) (hi : I ∈ W) :
    PatternLaw W I ↔ ∃ A ∈ W, IsFunc I (powers W I) A ∧
      ∀ C, C.Nonempty → Defines D W C → (∀ U ∈ C, Uniform W I U) → Patterns W I A C :=
  pattern_iff r hi

example (m : ModelsZF W) (hi : I ∈ W) (ha : A ∈ W)
    (a : IsFunc I (powers W I) A) (hb : B ∈ W) (p : Patterns W I A B) :
    let E := graphOn B (fun U => I.sep fun i => ∃ Y ∈ U, pair i Y ∈ A)
    E ∈ W ∧ (IsFunc B (powers W I) E ∧ ∀ x ∈ powers W I, ∃ V ∈ B, pair V x ∈ E) ∧
    (∀ V ∈ B, ∀ x ∈ powers W I, pair V x ∈ E ↔
      ∀ i ∈ I, i ∈ x ↔ ∃ X ∈ V, pair i X ∈ A) ∧
    (∀ V ∈ B, ∀ i ∈ I, ∀ X, pair i X ∈ A → (i ∈ answers I A V ↔ X ∈ V)) ∧
    ∃ b ∈ W, IsFunc (powers W I) B b ∧ Bounds.Injects (powers W I) B b ∧
      ∀ x V, pair x V ∈ b → pair V x ∈ E :=
  sectioned m hi ha a hb p

example (m : ModelsZF W) (hi : I ∈ W) (ha : A ∈ W)
    (a : IsFunc I (powers W I) A) (hb : B ∈ W) :
    Sectioned W I A B ↔ Patterns W I A B :=
  sectioned_iff m hi ha a hb

example (m : ModelsZF W) (hi : I ∈ W) (ha : A ∈ W) (a : IsFunc I (powers W I) A) :
    Applies M W I A ↔ ∀ C, C.Nonempty → Defines M W C →
      (∀ V ∈ C, Uniform W I V) → Sectioned W I A C :=
  applies_iff m hi ha a

example (m : ModelsZF W) (u : IsMeasure W I U)
    (h : Intrinsic.Witness W I U I (graphOn I id)) : OrdNormal W I U :=
  Normalize.normal_of_witness m u h

example (m : ModelsZF W) (d : DC W) (h : Cutoffs.Measurable W κ) :
    ∃ U, OrdNormal W κ.toZFSet U :=
  Normalize.normal_dc m d h

example (m : ModelsZFC W) :
    (Ordinal.omega0 < κ ∧ CardinalIn W κ ∧ ∃ U, Cutoffs.FilterOn W κ.toZFSet U ∧
      (∀ x ∈ κ.toZFSet, ({x} : Z) ∉ U) ∧
      (∀ J ∈ κ.toZFSet, ∀ F ∈ W, IsFunc J U F →
        ∃ S ∈ U, ∀ j ∈ J, ∀ X, pair j X ∈ F → S ⊆ X)) ↔
    Ordinal.omega0 < κ ∧ CardinalIn W κ ∧ ∃ V, OrdNormal W κ.toZFSet V :=
  Normalize.measurable_iff m

example (m : ModelsZFC W) (h : Cutoffs.Measurable W κ) : ∃ U, OrdNormal W κ.toZFSet U :=
  Normalize.normal m h

example (m : ModelsZFC W) (h : Cutoffs.Measurable W κ) : RegularBound W κ :=
  Normalize.regular m h

example (r : Integration.Joint Ω D K W) (h : Cutoffs.Measurable W κ) :
    Cutoffs.Measurable D κ :=
  Normalize.inner r h

end
end UniversalDet.Expanded
