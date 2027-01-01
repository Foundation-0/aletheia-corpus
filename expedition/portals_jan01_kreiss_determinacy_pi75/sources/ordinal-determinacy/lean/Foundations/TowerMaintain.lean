import Foundations.TowerEnumerate

/-! Maintaining the trace of a sample in a prescribed club by stable
binary requirements. The club itself need not be in W. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}

def ExtendPoint : Rule3 (Fin 3) := fun _ v b x z =>
  b ∈ v 0 → z ∈ v 1 ∧ (x ∈ v 2 → x ∈ z) ∧ ∀ t ∈ b, t ∈ z

theorem extend_code : Described3 ExtendPoint := by
  intro β v b x z
  unfold ExtendPoint
  firstOrder

theorem Stage.maintain (s : Stage M K W) (hu : U ∈ W) (c : ClosedUnbounded M U C) :
    Sustains M K W (fun a => a ∩ U ∈ C) := by
  have m := s.model
  have u := s.old hu
  have e : InModel M ![CountableIn M U,C,U] := by
    intro i; fin_cases i; exact countable_in m.1 u; exact c.member; exact u
  have q := s.answers extend_code e (by
    intro b hb x _
    by_cases l : b ∈ CountableIn M U
    · have p : ∃ z ∈ C, (x ∈ U → x ∈ z) ∧ b ⊆ z := by
        by_cases r : x ∈ U
        · obtain ⟨z,hz,k⟩ := c.cofinal _ (adjoin_countable m.1 u l r)
          exact ⟨_,hz,fun _ => k (mem_insert _ _),fun _ h => k (mem_insert_of_mem _ h)⟩
        obtain ⟨z,hz,k⟩ := c.cofinal _ l
        exact ⟨_,hz,fun t => (r t).elim,k⟩
      obtain ⟨z,hz,t,k⟩ := p
      obtain ⟨zm,r⟩ := countable_parts (c.domain hz)
      exact ⟨_,s.subsets _ hu _ zm r,fun _ => ⟨hz,t,fun _ h => k h⟩⟩
    exact ⟨_,hb,fun t => (l t).elim⟩)
  refine (((s.includes s.large.empty).and s (s.covers hu)).and s q).mono ?_
  rintro a ha ⟨⟨em,sub⟩,l⟩
  apply Fixed.Reaches.trace m u rfl c ha
  · refine ⟨em,fun _ h k _ t => sub _ h k t,?_⟩
    intro b hb k x hx r
    obtain ⟨z,hz,f⟩ := l _ hb _ hx
    obtain ⟨w,g,h⟩ := f k
    exact ⟨_,hz,c.domain w,g r,h⟩
  intro b hb k
  obtain ⟨z,hz,f⟩ := l _ hb _ em
  obtain ⟨w,_,h⟩ := f k
  exact ⟨_,hz,c.domain w,h,w⟩

end
end UniversalDet.Foundations.Tower
