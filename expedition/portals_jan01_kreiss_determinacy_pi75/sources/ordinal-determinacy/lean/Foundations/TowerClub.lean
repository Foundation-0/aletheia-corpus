import Foundations.TowerProject

/-! Normality calculations for the internal club filter, including
restriction to smaller supports and intersection with a stationary set. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}

theorem common_club (m : ModelsZFC M) (hx : X ∈ M) (hy : Y ∈ M)
    (hd : D ∈ CountableIn M I) (k : ∀ C ∈ D, ClosedUnbounded M Y C) :
    ∃ B, ClosedUnbounded M X B ∧ ∀ a ∈ B, ∃ z ∈ M, a = z ∩ X ∧ ∀ C ∈ D, z ∩ Y ∈ C := by
  let F := filterPairs (prod D D) fun x y => x = y
  have d := (countable_parts hd).1
  have hf : F ∈ M := m.1.filter (m.1.product d d) _ (fun _ : Fin 1 => D)
    (fun _ => d) (.eq (some none) none) (fun _ _ _ _ _ _ => Iff.rfl)
  have h : ClubList M Y F := ⟨hf,fun {_ _ _} a b =>
    (pair_filterPairs.mp a).2.symm.trans (pair_filterPairs.mp b).2,
    fun {_ _} e => k _ (pair_mem_prod.mp (pair_filterPairs.mp e).1).2⟩
  obtain ⟨B,c,q⟩ := h.project m hx hy hd
  refine ⟨_,c,?_⟩
  intro a ha
  obtain ⟨z,hz,r,s,_,w⟩ := q _ ha
  exact ⟨_,hz,r,fun _ l => w _ (s l) _ (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l,l⟩,rfl⟩)⟩

theorem club_lift (m : ModelsZFC M) (hx : X ∈ M) (hy : Y ∈ M) (s : X ⊆ Y)
    (c : ClosedUnbounded M X C) :
    ∃ B, ClosedUnbounded M Y B ∧ ∀ a ∈ B, a ∩ X ∈ C := by
  have e : C ∈ ({C} : Z) := mem_singleton.mpr rfl
  have l := adjoin_countable m.1 (single m.1 c.member) (Fixed.empty_count m.1) e
  obtain ⟨B,t,p⟩ := common_club m hy hx l (by
    intro A h
    have eq : A = C := by simpa using h
    exact eq.symm ▸ c)
  refine ⟨_,t,?_⟩
  intro a ha
  obtain ⟨z,_,rfl,k⟩ := p _ ha
  rw [trace_trace s]
  exact k _ (mem_insert _ _)

theorem club_both (m : ModelsZFC M) (hx : X ∈ M)
    (c : ClosedUnbounded M X C) (d : ClosedUnbounded M X D) :
    ∃ B, ClosedUnbounded M X B ∧ B ⊆ C ∧ B ⊆ D := by
  have e := m.1.pair _ c.member _ d.member
  have l := adjoin_countable m.1 e (adjoin_countable m.1 e (Fixed.empty_count m.1)
    (show D ∈ ({C,D} : Z) by simp)) (show C ∈ ({C,D} : Z) by simp)
  obtain ⟨B,t,p⟩ := common_club m hx hx l (by
    intro A h
    have eq : A = C ∨ A = D := by simpa using h
    rcases eq with rfl|rfl
    · exact c
    exact d)
  have q (a) (ha : a ∈ B) : a ∈ C ∧ a ∈ D := by
    obtain ⟨z,_,rfl,k⟩ := p _ ha
    exact ⟨k _ (by simp),k _ (by simp)⟩
  exact ⟨_,t,fun _ h => (q _ h).1,fun _ h => (q _ h).2⟩

theorem Positive.thin (h : Positive M X A) (m : ModelsZFC M) (hx : X ∈ M)
    (c : ClosedUnbounded M X C) : Positive M X (A ∩ C) := by
  refine ⟨m.1.intersection h.member c.member,fun _ e => h.domain (mem_inter.mp e).1,?_⟩
  intro D d
  obtain ⟨B,q,l,r⟩ := club_both m hx c d
  obtain ⟨a,w,k⟩ := h.meets _ q
  exact ⟨_,r w,mem_inter.mpr ⟨k,l w⟩⟩

theorem Positive.down (h : Positive M Y B) (m : ModelsZFC M) (hx : X ∈ M) (hy : Y ∈ M)
    (s : X ⊆ Y) (ha : A ∈ M) (k : A ⊆ CountableIn M X) (l : ∀ b ∈ B, b ∩ X ∈ A) :
    Positive M X A := by
  refine ⟨ha,k,?_⟩
  intro C c
  obtain ⟨D,d,w⟩ := club_lift m hx hy s c
  obtain ⟨a,t,r⟩ := h.meets _ d
  exact ⟨_,w _ t,l _ r⟩

theorem miss (ha : A ∈ M) (s : A ⊆ CountableIn M X) (n : ¬ Positive M X A) :
    ∃ C, ClosedUnbounded M X C ∧ ∀ a ∈ C, a ∉ A := by
  by_contra! k
  exact n ⟨ha,s,k⟩

theorem Positive.split (h : Positive M X A) (m : ModelsZFC M) (hx : X ∈ M)
    (hb : B ∈ M) (hc : C ∈ M) (b : B ⊆ CountableIn M X) (c : C ⊆ CountableIn M X)
    (t : ∀ a ∈ A, a ∈ B ∨ a ∈ C) : Positive M X B ∨ Positive M X C := by
  by_cases l : Positive M X B
  · exact .inl l
  obtain ⟨D,d,k⟩ := miss hb b l
  refine .inr ⟨hc,c,?_⟩
  intro E e
  obtain ⟨a,w,r⟩ := (h.thin m hx d).meets _ e
  exact ⟨_,w,(t _ (mem_inter.mp r).1).resolve_left (k _ (mem_inter.mp r).2)⟩

end
end UniversalDet.Foundations.Tower
