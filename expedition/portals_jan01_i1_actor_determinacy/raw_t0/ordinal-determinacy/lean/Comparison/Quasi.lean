import Comparison.Simultaneous

/-! Fineness, countable intersections and diagonal intersections.
The indexing set of a diagonal is X itself. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing
variable {Q : Z}

def diagonal (D X Q F : Z) :=
  (CountableIn D X).sep fun s => ∀ x ∈ s, ∃ A ∈ Q, pair x A ∈ F ∧ s ∈ A

def Normal (D X Q : Z) := ∀ F ∈ D, IsFunc X Q F → diagonal D X Q F ∈ Q

structure FineMeasure (D X Q : Z) : Prop where
  measure : IsMeasure D (CountableIn D X) Q
  fine : Fine D X Q
  normal : Normal D X Q

theorem diagonal_mem (m : ModelsZF D) (hx : X ∈ D) (hq : Q ∈ D) (hf : F ∈ D) :
    diagonal D X Q F ∈ D := by
  have p : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∀ x ∈ v none, ∃ A ∈ v (some 0), pair x A ∈ v (some 1) ∧ v none ∈ A) := by firstOrder
  exact p.sep m (countable_in m hx) ![Q,F] (by intro i; fin_cases i; exact hq; exact hf)

theorem quasi_normal (m : ModelsZF D) (hx : X ∈ D) : Normal D X (quasi D X) := by
  intro F hf fn
  obtain ⟨W,hw,t,s,e,K,hk,p⟩ := simultaneous m hx hf
  refine quasi_iff.mpr ⟨mem_powers.mpr ⟨diagonal_mem m hx (quasi_mem m hx) hf,sep_subset⟩,
    W,hw,t,s,_,adjoin_countable m hw hk e,?_⟩
  intro H hh inc c
  apply mem_sep.mpr
  refine ⟨trace_small m hx hh,?_⟩
  intro x a
  obtain ⟨b,k,r⟩ := (isFunc_iff.mp fn).2.2 _ (mem_inter.mp a).2
  have bh := c.value t (countable_parts hh).2 (inc (mem_insert _ _))
    (mem_inter.mp a).1 (isFunc_iff.mp fn).2.1 r
  exact ⟨_,k,r,p _ hh (fun _ h => inc (mem_insert_of_mem _ h)) c _ bh k⟩

theorem cone_mem (m : ModelsZF D) (hx : X ∈ D) (ha : a ∈ X) : cone D X a ∈ D :=
  (Expressible.member (α := Option (Fin 1)) (some 0) none).sep m (countable_in m hx)
    (fun _ => a) (fun _ => m.trans _ hx ha)

theorem quasi_fine (m : ModelsZF D) (hx : X ∈ D) : Fine D X (quasi D X) := by
  intro a ha
  obtain ⟨W,hw,t,k,_⟩ := m.bound hx hx
  refine quasi_iff.mpr ⟨mem_powers.mpr ⟨cone_mem m hx ha,sep_subset⟩,W,hw,t,t _ k,_,
    adjoin_countable m hw (empty_small m) (t _ k ha),?_⟩
  intro H hh inc _
  exact mem_sep.mpr ⟨trace_small m hx hh,mem_inter.mpr ⟨inc (mem_insert _ _),ha⟩⟩

theorem quasi_tests (m : ModelsZF D) (dc : DC D) (hx : X ∈ D) :
    Meets (CountableIn D X) (traces D (CountableIn D X)) (quasi D X) := by
  intro s hs
  obtain ⟨W,hw,tr,_,e,K,hk,p⟩ := simultaneous m hx (countable_parts hs).1
  have sw : s ∈ CountableIn D W := by
    obtain ⟨hW,t⟩ := small_iff.mp hs
    exact small_iff.mpr ⟨hW,fun _ a => tr _ e a,t.2⟩
  obtain ⟨H,hh,inc,c⟩ := close m dc hw (combine_small m dc hw hk sw)
  exact ⟨_,trace_small m hx hh,fun _ ha k =>
    p _ hh (fun _ h => inc (mem_union.mpr (.inl h))) c _ (inc (mem_union.mpr (.inr ha))) k⟩

theorem quasi_complete (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (p : ℕ → Z) (hp : seqZ p ∈ D) (all : ∀ n, p n ∈ quasi D X) :
    meet (CountableIn D X) p ∈ quasi D X := by
  have hc := countable_in m hx
  have hq := quasi_mem m hx
  have old := meet_mem m hc hq hp all
  obtain ⟨W,hw,t,s,e,K,hk,k⟩ := simultaneous m hx hq
  have ran := range_small m hw hp (fun n => t _ e (all n))
  refine quasi_iff.mpr ⟨mem_powers.mpr ⟨old,sep_subset⟩,
    W,hw,t,s,_,combine_small m dc hw hk ran,?_⟩
  intro H hh inc c
  exact mem_sep.mpr ⟨trace_small m hx hh,fun n =>
    k H hh (fun _ h => inc (mem_union.mpr (.inl h))) c _
      (inc (mem_union.mpr (.inr (mem_range.mpr ⟨n,rfl⟩)))) (all n)⟩

theorem quasi_of_total (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (h : Total D (CountableIn D X) (quasi D X)) : FineMeasure D X (quasi D X) :=
  ⟨from_tests m (countable_in m hx) (quasi_mem m hx) sep_subset h (quasi_tests m dc hx),
    quasi_fine m hx,quasi_normal m hx⟩

end
end UniversalDet.TA
