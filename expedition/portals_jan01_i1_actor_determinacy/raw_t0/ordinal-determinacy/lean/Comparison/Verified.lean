import Comparison.Model
import Comparison.Determinacy
import Comparison.Upper
import Comparison.CardinalNormal

/-! Public statements of the internal theorems. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}


theorem ketonen_subsets :
    Ketonen D I U V ↔
    ∃ F ∈ D, IsFunc I (measures D I) F ∧ ∀ A ∈ D, A ⊆ I →
      (A ∈ U ↔ I.sep (fun i => ∃ T, pair i T ∈ F ∧ A ∩ i ∈ T) ∈ V) := by
  have e {F A} (fn : IsFunc I (measures D I) F) :
      test I (measures D I) F A = I.sep (fun i => ∃ T, pair i T ∈ F ∧ A ∩ i ∈ T) := by
    ext i
    refine ⟨fun a => ?_,fun a => ?_⟩
    · have h := (mem_sep.mp a).1
      obtain ⟨T,_,k⟩ := (isFunc_iff.mp fn).2.2 _ h
      exact mem_sep.mpr ⟨h,T,k,(test_iff fn k).mp a⟩
    · obtain ⟨_,T,k,b⟩ := mem_sep.mp a
      exact (test_iff fn k).mpr b
  constructor
  · rintro ⟨F,hf,fn,r⟩
    refine ⟨F,hf,fn,fun A a s => ?_⟩
    rw [← e fn]
    exact r _ (mem_powers.mpr ⟨a,s⟩)
  · rintro ⟨F,hf,fn,r⟩
    refine ⟨F,hf,fn,fun A a => ?_⟩
    rw [e fn]
    exact r _ (mem_powers.mp a).1 (mem_powers.mp a).2

theorem internal_order (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (o : I.IsOrdinal) :
    ∃ R ∈ D, R ⊆ prod (measures D I) (measures D I) ∧
      ∀ U V, pair V U ∈ R ↔ IsMeasure D I U ∧ IsMeasure D I V ∧ Ketonen D I U V := by
  have c := scale m dc ta hi o
  have ss : descent D I (quasi D (powers D I)) ⊆ prod (measures D I) (measures D I) := by
    unfold descent filterPairs
    exact sep_subset
  refine ⟨_,c.descent_in,ss,?_⟩
  intro U V
  constructor
  · intro k
    obtain ⟨v,u⟩ := pair_mem_prod.mp (ss k)
    exact ⟨measures_iff.mp u,measures_iff.mp v,from_minimum m dc ta hi o
      (measures_iff.mp u) (measures_iff.mp v) ((c.edge u v).mp k)⟩
  · rintro ⟨u,v,k⟩
    exact (c.edge (measures_iff.mpr u) (measures_iff.mpr v)).mpr (to_minimum m dc hi o u v k)

theorem verified (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) :
    (∀ I ∈ D, I.IsOrdinal → WellOrdered (IsMeasure D I) (Ketonen D I)) ∧
    (∀ I ∈ D, I.IsOrdinal → Square.Comparisons D I) ∧ UA D ∧
    (∀ κ : Ord, CardinalIn D κ → WellOrdered (OrdNormal D κ.toZFSet) (Mitchell D κ.toZFSet)) ∧
    (∀ X ∈ D, ∃! U : Z, FineMeasure D X U) ∧ Consequences D :=
  ⟨fun _ => ketonen_order m dc ta,fun _ => Square.direct m dc ta,direct_UA m dc ta,
    mitchell_cardinals m dc ta,fun _ => unique_fine m dc ta,abstract_result m dc ta⟩

end
end UniversalDet.TA
