import Erdos1183.TreeClean

/-! A common path realizes the exposure record for each time with
probability at least the reciprocal number of active long traces. -/

namespace Erdos1183.Tree.Nest

open Finset Block
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {c t u v i j k m : ℕ} {x : α} {X : Finset α}

def GoodCell (α : Type*) [PartialOrder α] [Fintype α] (c t : ℕ) : Prop :=
  ∃ v, v/(16*c) = t/(16*c) ∧ StrongGood α v c

omit [DecidableEq α] in
theorem GoodCell.transfer (h : GoodCell α c t) (he : t/(16*c) = u/(16*c)) : GoodCell α c u := by
  obtain ⟨v,hv,hg⟩ := h
  exact ⟨v,hv.trans he,hg⟩

omit [DecidableEq α] in
theorem GoodCell.margin (h : GoodCell α c t) (hc : 0 < c) (hs : 2*c ≤ span x)
    (hf : first x ≤ t + 32*c) (hl : t ≤ last x + 32*c) :
    first x + 32*c ≤ t ∧ t + 32*c ≤ last x := by
  obtain ⟨v,he,hg⟩ := h
  have h1 := cell_diam (by omega : 0 < 16*c) he
  have h2 := hg x hs
  omega

noncomputable def exposure (α : Type*) [PartialOrder α] [Fintype α] (c t : ℕ) :=
  busy α (2*c) t

omit [DecidableEq α] in
@[simp] theorem mem_exposure :
    x ∈ exposure α c t ↔ 2*c ≤ span x ∧ first x ≤ t ∧ t ≤ last x := by
  simp [exposure,busy,long]

omit [DecidableEq α] in
theorem exposure_busy (α : Type*) [PartialOrder α] [Fintype α] (t : ℕ)
    (h : m ≤ 2*c) : exposure α c t ⊆ busy α m t := by
  intro x hx
  obtain ⟨hs,hf,hl⟩ := mem_exposure.mp hx
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.trans hs⟩,hf,hl⟩

omit [DecidableEq α] in
theorem GoodCell.same (h : GoodCell α c t) (hc : 0 < c) (he : t/(16*c) = u/(16*c)) :
    exposure α c t = exposure α c u := by
  have h1 := cell_diam (by omega : 0 < 16*c) he
  ext x
  rw [mem_exposure,mem_exposure]
  constructor
  · rintro ⟨hs,hf,hl⟩
    have := h.margin hc hs (by omega) (by omega)
    omega
  · rintro ⟨hs,hf,hl⟩
    have := h.margin hc hs (by omega) (by omega)
    omega

theorem GoodCell.factor (h : GoodCell α c t) (hc : 0 < c) :
    Factor (required α t) (possible α t) (exposure α c t) := by
  refine ⟨required_ideal _ _,possible_ideal _ _,required_possible α le_rfl,
          fun x hx => mem_optional.mpr (mem_exposure.mp hx).2,?_⟩
  intro x y hx hy
  obtain ⟨hs,hf,hl⟩ := mem_exposure.mp hx
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  obtain ⟨hf',hl'⟩ := mem_optional.mp hy
  have h1 := h.margin hc hs (by omega) (by omega)
  have h2 : span y < 2*c :=
    lt_of_not_ge fun h => hn (mem_exposure.mpr ⟨h,hf',hl'⟩)
  unfold span at h2
  constructor
  · intro he
    have := last_strict.monotone he
    omega
  · intro he
    have := first_strict.monotone he
    omega

variable {Ω : Type*} {s : Finset Ω} {p : Ω → ℕ → Finset α} {w : Ω}

theorem GoodCell.constant (h : GoodCell α c t) (hc : 0 < c)
    (he : t/(16*c) = u/(16*c)) (ht : t ≤ u) (hu : u ≤ Fintype.card α)
    (hp : PathLaw (required α) (possible α) (Fintype.card α) s p) (hw : w ∈ s) :
    p w t ∩ exposure α c t = p w u ∩ exposure α c u := by
  have hf := (h.transfer he).factor hc
  rw [← h.same hc he] at hf ⊢
  exact hp.same_factor ht hu (h.factor hc) hf hw

def Matched (C : ℕ → ℕ) (k t : ℕ) (Y X : Finset α) : Prop :=
  ∀ i < k, GoodCell α (C i) t → Y ∩ exposure α (C i) t = X ∩ exposure α (C i) t

variable {C : ℕ → ℕ}

theorem factor_match {A : Finset α} (ht : t ≤ Fintype.card α) (hX : IsIdeal X)
    (hf : Factor (required α t) (possible α t) A)
    (hp : PathLaw (required α) (possible α) (Fintype.card α) s p) :
    (𝔼 w ∈ s, if p w t ∩ A = X ∩ A then (1 : ℝ) else 0) = mass A := by
  have he := hp.on_factor ht hf (fun Z => if Z = X ∩ A then (1 : ℝ) else 0)
  rw [expect_eq_sum_div_card (s := traces A)] at he
  simpa [mass,trace_of_ideal A hX] using he



theorem match_probability (ht : t ≤ Fintype.card α) (hX : IsIdeal X)
    (hp : PathLaw (required α) (possible α) (Fintype.card α) s p)
    (hc : ∀ i < k, 0 < C i) (hm : ∀ i < k, m ≤ 2*C i) :
    mass (busy α m t) ≤ 𝔼 w ∈ s, if Matched C k t (p w t) X then (1 : ℝ) else 0 := by
  let I := (range k).filter fun i => GoodCell α (C i) t
  by_cases hi : I.Nonempty
  · obtain ⟨i,hi,hmin⟩ := I.exists_min_image C hi
    obtain ⟨hi,hg⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hi
    have hf := hg.factor (hc i hi')
    refine le_trans (mass_anti (exposure_busy α t (hm i hi'))) ?_
    rw [← factor_match ht hX hf hp]
    apply expect_le_expect
    intro w _
    split
    · rename_i he
      have hu : Matched C k t (p w t) X := by
        intro j hj hg'
        have h1 := hmin j (mem_filter.mpr ⟨mem_range.mpr hj,hg'⟩)
        have hsub : exposure α (C j) t ⊆ exposure α (C i) t :=
          exposure_busy α t (Nat.mul_le_mul_left 2 h1)
        have he' := congrArg (· ∩ exposure α (C j) t) he
        simpa only [inter_assoc,inter_eq_right.mpr hsub] using he'
      rw [ite_eq_left hu]
    · split <;> simp
  · refine le_trans (mass_le_one _) ?_
    rw [← expect_const hp.nonempty (1 : ℝ)]
    apply expect_le_expect
    intro w _
    have hu : Matched C k t (p w t) X := fun i hi' hg =>
      False.elim (hi ⟨i,mem_filter.mpr ⟨mem_range.mpr hi',hg⟩⟩)
    rw [ite_eq_left hu,expect_const hp.nonempty]

noncomputable def matchedSet (F : Finset ℕ) (C : ℕ → ℕ) (k : ℕ)
    (X P : ℕ → Finset α) : Finset ℕ :=
  F.filter fun t => Matched C k t (P t) (X t)

theorem count_matched {F : Finset ℕ} {M : ℕ} {X : ℕ → Finset α}
    (hp : PathLaw (required α) (possible α) (Fintype.card α) s p)
    (hc : ∀ i < k, 0 < C i) (hm : ∀ i < k, m ≤ 2*C i)
    (ht : ∀ t ∈ F, t ≤ Fintype.card α) (hX : ∀ t ∈ F, IsIdeal (X t))
    (hM : ∀ t ∈ F, (traces (busy α m t)).card ≤ M) :
    (F.card : ℝ) ≤ M * 𝔼 w ∈ s, ((matchedSet F C k X (p w)).card : ℝ) := by
  let f (w : Ω) (t : ℕ) : ℝ := if Matched C k t (p w t) (X t) then 1 else 0
  have he (w : Ω) : ((matchedSet F C k X (p w)).card : ℝ) = ∑ t ∈ F, f w t := by
    simp [matchedSet,f]
  simp_rw [he]
  rw [expect_sum_comm,mul_sum]
  calc
    _ = ∑ _t ∈ F, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro t ht'
      have h1 := match_probability (ht t ht') (hX t ht') hp hc hm
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M))
      rw [mass,one_div,← div_eq_mul_inv]
      exact (one_le_div (trace_pos _)).mpr (Nat.cast_le.mpr (hM t ht'))

end Erdos1183.Tree.Nest


