import ExteriorHigh.Hull
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}

open Companion Match

theorem history_sub (x : Play (Letter X)) (n : ℕ) :
    posZ (prefixAt x n) ⊆ playZ x := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := (Match.history_mem _ _ _).mp hz
  exact (seqZ_apply _ _ _).mpr rfl

theorem strategy_iff (m : ModelsZF M) (hx : X ∈ M) :
    IsFunc (Positions M X) X T ↔ ∃ s : Strategy (Letter X), strategyZ s = T := by
  constructor
  · intro h
    have ex (l : List (Letter X)) : ∃ a : Letter X, pair (posZ l) a.val ∈ T := by
      obtain ⟨a,ha,_⟩ := h.2 _ (position m hx l)
      exact ⟨⟨a,(pair_mem_prod.mp (h.1 ha)).2⟩,ha⟩
    let s := fun l => (ex l).choose
    refine ⟨s,?_⟩
    ext z
    constructor
    · intro k
      obtain ⟨l,rfl⟩ := mem_range.mp k
      exact (ex l).choose_spec
    intro k
    obtain ⟨p,hp,y,_,rfl⟩ := mem_prod.mp (h.1 k)
    obtain ⟨l,rfl⟩ := as_list hp
    exact (strategyZ_at s l y).mpr ((h.2 _ hp).unique (ex l).choose_spec k)
  rintro ⟨s,rfl⟩
  constructor
  · intro z k
    obtain ⟨l,rfl⟩ := mem_range.mp k
    exact pair_mem_prod.mpr ⟨position m hx l,(s l).property⟩
  intro p hp
  obtain ⟨l,rfl⟩ := as_list hp
  exact ⟨(s l).val,(strategyZ_at s l _).mpr rfl, fun _ h => ((strategyZ_at s l _).mp h).symm⟩

def Obeys (M O z b X s x : Z) :=
  ∀ n ∈ O, ∃ c ∈ M, alt z n c ∧ ∀ i ∈ n, (b = z ↔ i ∈ c) →
    ∃ p ∈ M, IsFunc i X p ∧ (∀ r ∈ p, r ∈ x) ∧
      ∃ y ∈ X, pair i y ∈ x ∧ pair p y ∈ s

theorem obeys_iff (m : ModelsZF M) (hx : X ∈ M)
    (s : Strategy (Letter X)) (x : Play (Letter X)) {i : Seat} {b : Z}
    (hb : b = natZ 0 ↔ i = .first) :
    Obeys M omegaZ (natZ 0) b X (strategyZ s) (playZ x) ↔ Follows i s x := by
  have tag {k n : ℕ} {c : Z} (a : alt (natZ 0) (natZ n) c) (l : k < n) :
      (b = natZ 0 ↔ natZ k ∈ c) ↔ turn k = i := by
    rw [hb,alt_iff a k l]
    cases i <;> by_cases q : k % 2 = 0 <;> simp [turn,q]
  constructor
  · intro h k t
    obtain ⟨c,_,ac,f⟩ := h _ (natZ_in_omega (k+1))
    have l := Nat.lt_succ_self k
    obtain ⟨p,_,h,sub,y,_,hy,hs⟩ := f _ (natZ_lt.mpr l) ((tag ac l).mpr t)
    have ep := agree h (Match.history x k) (isFunc_iff.mp (play_isFunc x)).2.1
      (fun _ r => sub _ r) (history_sub x k)
    subst p
    exact Subtype.ext (((seqZ_apply _ _ _).mp hy).trans ((strategyZ_at s _ _).mp hs).symm)
  intro h n hn
  obtain ⟨k,rfl⟩ := omegaZ_cases hn
  refine ⟨_,ticks_mem m k,ticks_alt k,?_⟩
  intro j hj e
  obtain ⟨l,hl,rfl⟩ := natZ_cases hj
  exact ⟨_,posZ_internal m hx _,Match.history x l,fun _ h => history_sub x l h,_,
    (x l).property,(seqZ_apply _ _ _).mpr rfl,(strategyZ_at s _ _).mpr
      (congrArg Subtype.val (h l ((tag (ticks_alt k) hl).mp e)).symm)⟩

end
end UniversalDet.ExteriorHigh
