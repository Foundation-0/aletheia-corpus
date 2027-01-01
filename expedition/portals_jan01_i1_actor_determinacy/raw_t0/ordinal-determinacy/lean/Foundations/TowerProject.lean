import Foundations.TowerDemands

/-! Projection and diagonal intersections of ground clubs without
using any tower image or assuming that ordinary towers exist. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}

theorem sample_club {i z : Z} (m : ModelsZFC M) (hy : Y ∈ M) (h : ClubList M Y F)
    (hz : z ∈ CountableIn M U) (zero : (∅ : Z) ∈ z)
    (k : Responds (CountableIn M U) (requests M U Y (CountableIn M Y) F) z)
    (hi : i ∈ z) (e : pair i C ∈ F) : z ∩ Y ∈ C := by
  let V := CountableIn M Y
  have ok : Fixed.Suitable Y V ∅ z := by
    refine ⟨zero,?_,?_⟩
    · intro a ha av x hx
      obtain ⟨b,_,q,s⟩ := k a ha i hi
      exact s ((demand_of_request q av).1 _ hx)
    intro a ha av x hx t
    obtain ⟨b,_,q,s⟩ := k a ha x hx
    obtain ⟨c,hc,g⟩ := (demand_of_request q av).2.1 t
    exact ⟨_,s hc,g⟩
  apply Fixed.Reaches.trace m hy rfl (h.club e) hz ok
  intro a ha av
  obtain ⟨b,_,q,s⟩ := k a ha i hi
  obtain ⟨c,hc,r,l⟩ := (demand_of_request q av).2.2 _ (h.club e).member e
  exact ⟨_,s hc,(h.club e).domain r,l,r⟩

theorem ClubList.project (h : ClubList M Y F) (m : ModelsZFC M) (hx : X ∈ M) (hy : Y ∈ M)
    (hd : D ∈ CountableIn M I) :
    ∃ B, ClosedUnbounded M X B ∧ ∀ a ∈ B, ∃ z ∈ M,
      a = z ∩ X ∧ D ⊆ z ∧ (∅ : Z) ∈ z ∧ ∀ i ∈ z, ∀ C, pair i C ∈ F → z ∩ Y ∈ C := by
  let V := CountableIn M Y
  let U := ((X ∪ Y) ∪ V) ∪ D
  have hv := countable_in m.1 hy
  have hu : U ∈ M := m.1.un (m.1.un (m.1.un hx hy) hv) (countable_parts hd).1
  have l : X ⊆ U := fun _ r => mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr (.inl r)))))
  have r : Y ⊆ U := fun _ t => mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr (.inr t)))))
  have v : V ⊆ U := fun _ t => mem_union.mpr (.inl (mem_union.mpr (.inr t)))
  have d : D ∈ CountableIn M U := count_of_lists m.1 (countable_parts hd).1
    (fun _ t => mem_union.mpr (.inr t)) (lists_of_count m.1 hd)
  have e := adjoin_countable m.1 hu d (v (Fixed.empty_count m.1))
  obtain ⟨B,cl,t⟩ := projected m hx hu l e (requests_mem m.1 hu hy hv h.member)
    (h.total m.1 hu hy r v)
  refine ⟨_,cl,?_⟩
  intro a ha
  obtain ⟨z,hz,s,k,eq⟩ := t _ ha
  have em := s (mem_insert _ _)
  exact ⟨_,(countable_parts hz).1,eq,fun _ w => s (mem_insert_of_mem _ w),em,
    fun _ hi _ g => sample_club m hy h hz em k hi g⟩

theorem ClubList.diagonal (h : ClubList M X F) (m : ModelsZFC M) (hx : X ∈ M) :
    ∃ B, ClosedUnbounded M X B ∧ ∀ a ∈ B, ∀ i ∈ a, ∀ C, pair i C ∈ F → a ∈ C := by
  obtain ⟨B,c,p⟩ := h.project m hx hx (Fixed.empty_count (U := X) m.1)
  refine ⟨_,c,?_⟩
  intro a ha i hi C e
  obtain ⟨z,_,rfl,_,_,k⟩ := p _ ha
  exact k _ (mem_inter.mp hi).1 _ e

theorem single (m : ModelsZF M) (hx : X ∈ M) : ({X} : Z) ∈ M := by
  simpa only [pair_eq_singleton] using m.pair _ hx _ hx

theorem club_project (m : ModelsZFC M) (hx : X ∈ M) (hy : Y ∈ M) (s : X ⊆ Y)
    (cl : ClosedUnbounded M Y C) :
    ∃ B, ClosedUnbounded M X B ∧ ∀ a ∈ B, ∃ b ∈ C, a = b ∩ X := by
  let F := ({pair ∅ C} : Z)
  have h : ClubList M Y F := by
    have t {i c : Z} (k : pair i c ∈ F) := (pair_inj.mp (mem_singleton.mp k)).2
    exact ⟨single m.1 (m.1.ordered m.1.empty cl.member),fun {_ _ _} k l => (t k).trans (t l).symm,
      fun {_ _} k => (t k).symm ▸ cl⟩
  obtain ⟨B,c,p⟩ := h.project m hx hy (Fixed.empty_count (U := X) m.1)
  refine ⟨_,c,?_⟩
  intro a ha
  obtain ⟨z,_,rfl,_,e,k⟩ := p _ ha
  exact ⟨_,k _ e _ (mem_singleton.mpr rfl),(trace_trace s).symm⟩

theorem Positive.lift (h : Positive M X A) (m : ModelsZFC M) (hx : X ∈ M) (hy : Y ∈ M)
    (s : X ⊆ Y) : Positive M Y (Projection.pull (CountableIn M Y) X A) := by
  refine ⟨Projection.pull_mem m.1 (countable_in m.1 hy) hx h.member,
    by unfold Projection.pull; exact sep_subset,?_⟩
  intro C c
  obtain ⟨B,l,k⟩ := club_project m hx hy s c
  obtain ⟨a,w,r⟩ := h.meets _ l
  obtain ⟨b,t,rfl⟩ := k _ w
  exact ⟨_,t,mem_sep.mpr ⟨c.domain t,_,r,trace⟩⟩

end
end UniversalDet.Foundations.Tower
