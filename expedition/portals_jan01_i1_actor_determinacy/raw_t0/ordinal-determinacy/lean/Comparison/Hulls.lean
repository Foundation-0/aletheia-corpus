import Comparison.Generators
import Comparison.LeastPoint

/-! Two levels. The elementary hull M of W sees all the initial
parameters. Its projection is extended in the previously fixed
structure, with every subset decision on M and full ordinal control. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion OrdinalDefinition
namespace Language
variable {R S P n' k' j x y p q r l G K : Z} {α : Type} {n k : ℕ}


theorem elementary_stage {P : Z → Z → Prop} (m : ModelsZF D) (dc : DC D)
    (hx : X ∈ D) (p : Prepare D P) :
    ∃ W ∈ D, W.IsTransitive ∧ X ⊆ W ∧ ∃ K ∈ CountableIn D W,
      (∃ M ∈ CountableIn D W, K ⊆ M ∧ Hull M W) ∧
      ∀ M ∈ CountableIn D W, K ⊆ M → Hull M W → P W M := by
  obtain ⟨W,hw,tr,s,K,hk,t⟩ := Prepare.realize m hx p
  obtain ⟨M,hm,k,e⟩ := countable_elementary m dc hw (empty_small m) hk
  exact ⟨_,hw,tr,s,K,hk,⟨_,hm,k,e.hull tr⟩,fun _ h a b => t _ h a b.closed⟩

theorem context (m : ModelsZF D) (dc : DC D) (hi : I ∈ D) (o : I.IsOrdinal) :
    Prepare D (fun Y H => Hull H Y → Context D I Y H) := by
  have p := Prepare.both m dc (Prepare.named m hi)
    (Prepare.both m dc (Prepare.named m (m.power _ hi))
      (Prepare.named m (measures_internal m hi)))
  apply p.refine_of
  rintro Y hy _ H _ _ ⟨h,a,b⟩ k
  exact ⟨m,o,m.trans _ hy,k,h,a,b⟩

theorem controlled_extension (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (o : I.IsOrdinal) (u : IsMeasure D I U)
    (hx : X ∈ D) (s : I ⊆ X) (hl : L ∈ CountableIn D (Tables D X))
    (hk : K ∈ CountableIn D X) :
    ∃ W ∈ D, W.IsTransitive ∧ X ⊆ W ∧ ∃ C ∈ CountableIn D W,
      (∃ M ∈ CountableIn D W, C ⊆ M ∧ Hull M W) ∧
      ∀ M ∈ CountableIn D W, C ⊆ M → Hull M W →
        X ∈ M ∧ L ∈ M ∧ K ∈ M ∧ U ∈ M ∧ Context D I W M ∧
        ∃ B b, Realized D I X L K U M B b ∧ Realizes I M U b := by
  have names := Prepare.both m dc (Prepare.named m hx)
    (Prepare.both m dc (Prepare.named m (countable_parts hl).1)
    (Prepare.both m dc (Prepare.named m (countable_parts hk).1) (Prepare.named m u.internal)))
  have p := Prepare.both m dc names (Prepare.both m dc (context m dc hi o)
    (realize m dc ta hi o u hx s hl hk))
  obtain ⟨W,hw,t,a,C,hc,ne,f⟩ := elementary_stage m dc hx p
  refine ⟨_,hw,t,a,C,hc,ne,?_⟩
  intro M hm k h
  obtain ⟨⟨x,l,v,b⟩,g,B,z,r⟩ := f M hm k h
  exact ⟨x,l,v,b,g h,B,z,r,(g h).realizes u r.index r.hit⟩
end Language

end
end UniversalDet.TA
