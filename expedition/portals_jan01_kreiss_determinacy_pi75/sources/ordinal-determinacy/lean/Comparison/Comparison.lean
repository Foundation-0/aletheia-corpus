import Comparison.Stages

/-! Global comparison, including the direction of the minimum test
and the actual ordinal-indexed sequence for all internal subsets. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}


theorem compare (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (o : I.IsOrdinal) (u : IsMeasure D I U) (v : IsMeasure D I V) (ne : U ≠ V) :
    Ketonen D I U V ∨ Ketonen D I V U := by
  obtain ⟨_,_,_,_,s,p⟩ := joint m dc ta hi o u v
  obtain ⟨W,_,_,_,_,_,⟨M,hm,k,h⟩,all⟩ := Language.elementary_stage m dc hi p
  obtain ⟨g,_,_,⟨hu,A,a,r⟩,hv,B,b,t⟩ := all M hm k h
  have c := g h
  obtain ⟨ru,x⟩ := s.convert c.toContext u r
  obtain ⟨rv,y⟩ := s.convert c.toContext v t
  exact c.dichotomy hu hv u v ne s.code ru x rv y

theorem from_minimum (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (o : I.IsOrdinal) (u : IsMeasure D I U) (v : IsMeasure D I V)
    (before : Before D I (quasi D (powers D I)) U V) : Ketonen D I U V := by
  obtain ⟨_,_,_,_,s,p⟩ := joint m dc ta hi o u v
  obtain ⟨W,_,_,_,_,_,⟨M,hm,k,h⟩,all⟩ := Language.elementary_stage m dc hi
    (Prepare.both m dc p (Prepare.of_large m before))
  obtain ⟨⟨g,_,_,⟨hu,_,_,_⟩,hv,B,b,t⟩,r⟩ := all M hm k h
  have c := g h
  obtain ⟨rv,y⟩ := s.convert c.toContext v t
  exact c.forward hu hv u v s.code rv y (mem_sep.mp r).2

theorem to_minimum (m : ModelsZF D) (dc : DC D) (hi : I ∈ D)
    (o : I.IsOrdinal) (u : IsMeasure D I U) (v : IsMeasure D I V)
    (k : Ketonen D I U V) : Before D I (quasi D (powers D I)) U V := by
  obtain ⟨F,hf,r⟩ := k
  have hx := m.power _ hi
  obtain ⟨W,hw,tr,s,K,hk,_,all⟩ := Language.elementary_stage m dc hx
    (Prepare.both m dc (Language.context m dc hi o) (Prepare.named m hf))
  apply (Language.quasi_eq m dc hx).mpr
  refine ⟨mem_powers.mpr ⟨comparison_internal m hi u.internal v.internal,sep_subset⟩,
    W,hw,s,_,empty_small m,K,hk,?_⟩
  intro M hm t e
  have h := e.hull tr
  obtain ⟨g,l⟩ := all M hm t h
  exact (g h).reverse hm u v l ⟨hf,r⟩

theorem ketonen_iff (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (o : I.IsOrdinal) (u : IsMeasure D I U) (v : IsMeasure D I V) :
    Ketonen D I U V ↔ comparisonSet D I U V ∈ quasi D (powers D I) :=
  ⟨to_minimum m dc hi o u v,from_minimum m dc ta hi o u v⟩

theorem coding (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (o : I.IsOrdinal) :
    ∃ G ∈ D, ∃ d ∈ D, Index (measures D I) G d ∧
      ∀ {U V i j : Z}, pair U i ∈ d → pair V j ∈ d → (Ketonen D I U V ↔ i ∈ j) := by
  obtain ⟨_,hg,_,hd,c,p⟩ := measure_index m dc ta hi o
  refine ⟨_,hg,_,hd,c,?_⟩
  intro U V i j a b
  exact (ketonen_iff m dc ta hi o (measures_iff.mp (pair_mem_prod.mp (c.fn.1 a)).1)
    (measures_iff.mp (pair_mem_prod.mp (c.fn.1 b)).1)).trans (p a b)

def LinearOn (P : Z → Prop) (R : Z → Z → Prop) :=
  (∀ U, P U → ¬ R U U) ∧ (∀ U V T, P U → P V → P T → R U V → R V T → R U T) ∧
    ∀ U V, P U → P V → U ≠ V → R U V ∨ R V U

def WellOrdered (P : Z → Prop) (R : Z → Z → Prop) :=
  LinearOn P R ∧ ∀ S : Z → Prop, (∀ U, S U → P U) → (∃ U, S U) →
    ∃ U, S U ∧ ∀ V, S V → V = U ∨ R U V

theorem ketonen_order (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (o : I.IsOrdinal) :
    WellOrdered (IsMeasure D I) (Ketonen D I) := by
  obtain ⟨G,_,d,_,c,p⟩ := coding m dc ta hi o
  have atU {U} (u : IsMeasure D I U) := (isFunc_iff.mp c.fn).2.2 _ (measures_iff.mpr u)
  refine ⟨⟨?_,?_,fun _ _ => compare m dc ta hi o⟩,?_⟩
  · intro U u
    obtain ⟨i,_,h⟩ := atU u
    exact fun e => mem_irrefl _ ((p h h).mp e)
  · intro U V T u v t a b
    obtain ⟨i,_,h⟩ := atU u
    obtain ⟨j,_,l⟩ := atU v
    obtain ⟨k,x,r⟩ := atU t
    exact (p h r).mpr ((c.ord.mem x).mem_trans ((p h l).mp a) ((p l r).mp b))
  · rintro S sub ⟨U,hu⟩
    obtain ⟨i,_,h⟩ := atU (sub _ hu)
    obtain ⟨k,⟨A,ha,t⟩,min⟩ := ZFSet.mem_wf.has_min {j | ∃ A, S A ∧ pair A j ∈ d} ⟨i,_,hu,h⟩
    refine ⟨_,ha,?_⟩
    intro V hv
    obtain ⟨j,l,r⟩ := atU (sub _ hv)
    rcases (c.ord.mem l).mem_trichotomous (c.ord.mem (pair_mem_prod.mp (c.fn.1 t)).2) with lt|eq|lt
    · exact (min _ ⟨_,hv,r⟩ lt).elim
    · exact Or.inl (c.inj r (eq.symm ▸ t))
    · exact Or.inr ((p t r).mpr lt)

theorem linearity (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) :
    ∀ I ∈ D, I.IsOrdinal → LinearOn (IsMeasure D I) (Ketonen D I) :=
  fun _ hi o => (ketonen_order m dc ta hi o).1


end
end UniversalDet.TA
