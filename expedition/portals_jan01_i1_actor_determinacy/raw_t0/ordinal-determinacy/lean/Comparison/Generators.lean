import Comparison.Elementary
import Comparison.Unique

/-! The elementary-substructure definition of quasi-clubs. Arbitrary
finite-arity symbols are given by sets of tuple codes. Functions can
be named by their graphs. K lists the constants. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion OrdinalDefinition
namespace Language
variable {R S P n' k' j x y p q r l G K : Z} {α : Type} {n k : ℕ}


def QuasiClub (D X A : Z) :=
  A ∈ powers D (CountableIn D X) ∧
    ∃ Y ∈ D, X ⊆ Y ∧ ∃ L ∈ CountableIn D (Tables D Y), ∃ K ∈ CountableIn D Y,
      ∀ B ∈ CountableIn D Y, K ⊆ B → ElementaryIn Y L B → B ∩ X ∈ A

theorem quasi_eq (m : ModelsZF D) (dc : DC D) (hx : X ∈ D) :
    A ∈ quasi D X ↔ QuasiClub D X A := by
  constructor
  · intro h
    obtain ⟨a,Y,hy,tr,s,K,hk,p⟩ := quasi_iff.mp h
    exact ⟨a,Y,hy,s,_,empty_small m,K,hk,fun B b k e => p _ b k (e.hull tr).closed⟩
  · rintro ⟨a,Y,hy,s,L,hl,K,hk,p⟩
    apply Prepare.large m hx a
    apply (Prepare.both m dc (prepare_elementary m dc hy hl) (Prepare.seed hy hk)).refine_of
    rintro _ _ _ H hh _ ⟨e,k⟩
    rw [← trace_restrict s H]
    exact p _ (trace_small m hy hh) (fun _ u => mem_inter.mpr ⟨k u,(countable_parts hk).2 u⟩) e

theorem uniqueness (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) (hx : X ∈ D) :
    FineMeasure D X (quasi D X) ∧ (∀ A, A ∈ quasi D X ↔ QuasiClub D X A) ∧
    ∀ U, FineMeasure D X U → U = quasi D X :=
  ⟨quasi_ultra m dc ta hx,fun _ => quasi_eq m dc hx,fun _ u => fine_eq_quasi m dc ta hx u⟩

theorem prepare_hull (m : ModelsZF D) (dc : DC D) (hx : X ∈ D) (tr : X.IsTransitive) :
    Prepare D (fun _ H => Hull (H ∩ X) X) := by
  apply (prepare_elementary m dc hx (empty_small m)).refine_of
  exact fun _ _ _ _ _ _ e => e.hull tr

theorem countable_elementary (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (hl : L ∈ CountableIn D (Tables D X)) (hk : K ∈ CountableIn D X) :
    ∃ H ∈ CountableIn D X, K ⊆ H ∧ ElementaryIn X L H := by
  obtain ⟨_,_,_,hh,u,e⟩ := Prepare.some_hull m dc
    (Prepare.both m dc (Prepare.seed hx hk) (prepare_elementary m dc hx hl))
  exact ⟨_,trace_small m hx hh,fun _ t => mem_inter.mpr ⟨u t,(countable_parts hk).2 t⟩,e⟩

/-- The fixed domain is chosen before taking the larger hull.
The smaller elementary hull is constructed by projecting a closed set. -/
theorem project {P : Z → Z → Prop} (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (o : I.IsOrdinal) (u : IsMeasure D I U)
    (hx : X ∈ D) (s : I ⊆ X) (p : Prepare D P) :
    Prepare D (fun _ H => ∃ Y ∈ D, Y.IsTransitive ∧ X ⊆ Y ∧
      ∃ B b, Control.Extension D I Y U H B b ∧ P Y B) := by
  obtain ⟨Y,hy,tr,t,K,hk,v⟩ := Prepare.realize m hx p
  obtain ⟨i,a⟩ := u.domain
  have sub : I ⊆ Y := fun _ e => t (s e)
  have c : Tuples.Arena D I Y U := ⟨m,dc,hi,hy,⟨_,sub a⟩,u⟩
  apply (Prepare.both m dc (Prepare.seed hy hk) (Control.extension c ta o sub)).refine_of
  rintro _ _ _ _ _ _ ⟨k,B,b,e⟩
  have inc : K ⊆ B := fun _ l => e.contains (mem_inter.mpr ⟨k l,(countable_parts hk).2 l⟩)
  exact ⟨Y,hy,tr,t,B,b,e,v _ e.countable inc e.closed⟩

structure Realized (D I X L K U H B b : Z) : Prop where
  countable : B ∈ CountableIn D X
  elementary : ElementaryIn X L B
  constants : K ⊆ B
  contains : H ∩ X ⊆ B
  seed : b ∈ B
  index : b ∈ I
  hit : Tuples.Covers U H b
  control : Controlled I H B b

theorem realize (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (o : I.IsOrdinal) (u : IsMeasure D I U)
    (hx : X ∈ D) (s : I ⊆ X) (hl : L ∈ CountableIn D (Tables D X))
    (hk : K ∈ CountableIn D X) :
    Prepare D (fun _ H => ∃ B b, Realized D I X L K U H B b) := by
  apply (project m dc ta hi o u hx s (Prepare.both m dc
    (prepare_elementary m dc hx hl) (Prepare.seed hx hk))).refine_of
  rintro _ _ _ H _ _ ⟨Y,_,_,t,B,b,e,h,p⟩
  refine ⟨_,b,trace_small m hx e.countable,h,
    fun _ a => mem_inter.mpr ⟨p a,(countable_parts hk).2 a⟩,?_,
    mem_inter.mpr ⟨e.seed,s e.point⟩,e.point,e.hits,?_⟩
  · intro x k
    obtain ⟨a,v⟩ := mem_inter.mp k
    exact mem_inter.mpr ⟨e.contains (mem_inter.mpr ⟨a,t v⟩),v⟩
  · exact fun _ k => e.controlled _ (mem_inter.mp k).1

end Language

end
end UniversalDet.TA
