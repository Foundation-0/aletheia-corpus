module
public import Mathlib

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.MonomialCount

variable {σ : Type} {w : σ → ℝ}

theorem mul_le_weight (hw : ∀ v, 0 < w v) (a : σ →₀ ℕ) (v : σ) : (a v : ℝ) * w v ≤ Finsupp.weight w a := by
  by_cases hv : v ∈ a.support
  · rw [Finsupp.weight_apply, Finsupp.sum]
    simpa only [nsmul_eq_mul] using
      Finset.single_le_sum (f := fun u => a u • w u) (fun u _ => nsmul_nonneg (hw u).le _) hv
  · rw [Finsupp.notMem_support_iff.mp hv, Nat.cast_zero, zero_mul, Finsupp.weight_apply]
    exact Finset.sum_nonneg fun u _ => nsmul_nonneg (hw u).le _

theorem weight_nonneg (hw : ∀ v, 0 < w v) (a : σ →₀ ℕ) : 0 ≤ Finsupp.weight w a := by
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun u _ => nsmul_nonneg (hw u).le _

theorem finite_le [Finite σ] (hw : ∀ v, 0 < w v) (T : ℝ) : {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite := by
  classical
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v => ⌈T / w v⌉₊ : σ →₀ ℕ)).subset fun a ha v => ?_
  have h : (a v : ℝ) ≤ T / w v := (le_div_iff₀ (hw v)).mpr ((mul_le_weight hw a v).trans ha)
  have : (a v : ℝ) ≤ (⌈T / w v⌉₊ : ℕ) := h.trans (Nat.le_ceil _)
  simpa using this

variable (w) in
def pts (s : Finset σ) (P : ℝ → Prop) : Set (σ →₀ ℕ) := {a | a.support ⊆ s ∧ P (Finsupp.weight w a)}

theorem pts_finite [Finite σ] (hw : ∀ v, 0 < w v) (s : Finset σ) {P : ℝ → Prop} {T : ℝ} (hP : ∀ x, P x → x ≤ T) :
    (pts w s P).Finite :=
  (finite_le hw T).subset fun _ ha => hP _ ha.2

theorem pts_univ [Fintype σ] (P : ℝ → Prop) : pts w Finset.univ P = {a | P (Finsupp.weight w a)} := by
  ext a; simp [pts]

theorem pts_empty {P : ℝ → Prop} (h : P 0) : pts w ∅ P = {0} := by
  ext a
  constructor
  · intro ha
    simpa using ha.1
  · rintro rfl
    exact ⟨by simp, by simpa using h⟩

theorem pts_insert [DecidableEq σ] (s : Finset σ) (v : σ) (P : ℝ → Prop) :
    pts w (insert v s) P = pts w s P ∪ (· + Finsupp.single v 1) '' pts w (insert v s) fun x => P (x + w v) := by
  have hwt : ∀ b : σ →₀ ℕ, Finsupp.weight w (b + Finsupp.single v 1) = Finsupp.weight w b + w v := fun b => by
    rw [map_add, Finsupp.weight_single, one_smul]
  ext a
  constructor
  · rintro ⟨hs, hP⟩
    by_cases hv : a v = 0
    · refine Or.inl ⟨fun u hu => (Finset.mem_insert.mp (hs hu)).resolve_left ?_, hP⟩
      rintro rfl
      exact Finsupp.mem_support_iff.mp hu hv
    · have e := Finsupp.sub_add_single_one_cancel hv
      refine Or.inr ⟨a - Finsupp.single v 1, ⟨Finsupp.support_tsub.trans hs, ?_⟩, e⟩
      show P _
      rwa [← hwt, e]
  · rintro (⟨hs, hP⟩ | ⟨b, ⟨hs, hP⟩, rfl⟩)
    · exact ⟨hs.trans (Finset.subset_insert _ _), hP⟩
    · refine ⟨Finsupp.support_add.trans (Finset.union_subset hs ?_), by rw [hwt]; exact hP⟩
      exact Finsupp.support_single_subset.trans (by simp)

theorem ncard_pts_insert [Finite σ] [DecidableEq σ] (hw : ∀ v, 0 < w v) {s : Finset σ} {v : σ} (hv : v ∉ s)
    {P : ℝ → Prop} {T : ℝ} (hP : ∀ x, P x → x ≤ T) :
    (pts w (insert v s) P).ncard = (pts w s P).ncard + (pts w (insert v s) fun x => P (x + w v)).ncard := by
  have h₂ : (pts w (insert v s) fun x => P (x + w v)).Finite :=
    pts_finite hw _ (T := T - w v) fun x hx => le_sub_iff_add_le.mpr (hP _ hx)
  rw [pts_insert s v P, Set.ncard_union_eq _ (pts_finite hw s hP) (h₂.image _),
    Set.ncard_image_of_injective _ (add_left_injective _)]
  rw [Set.disjoint_left]
  rintro _ ha ⟨b, -, rfl⟩
  exact hv (ha.1 (by simp))

theorem step_induction {c : ℝ} (hc : 0 < c) {Q : ℝ → Prop} (h : ∀ T, (0 ≤ T - c → Q (T - c)) → Q T) (T : ℝ) :
    Q T := by
  have key : ∀ m : ℕ, ∀ T : ℝ, T < m * c → Q T := by
    intro m
    induction m with
    | zero => exact fun T hT => h T fun h0 => absurd hT (by rw [Nat.cast_zero, zero_mul]; linarith)
    | succ m ih => exact fun T hT => h T fun _ => ih _ (by rw [Nat.cast_succ] at hT; linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (T / c)
  exact key m T ((div_lt_iff₀ hc).mp hm)

variable [Finite σ]

theorem pow_le_count (hw : ∀ v, 0 < w v) (s : Finset σ) : ∀ T : ℝ, 0 < T →
    T ^ s.card ≤ (s.card.factorial * ∏ v ∈ s, w v) * (pts w s (· < T)).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T hT; simp [pts_empty (w := w) (P := (· < T)) hT]
  | insert v s hv ih =>
    have hv0 := hw v
    have hP : 0 < ∏ u ∈ s, w u := Finset.prod_pos fun u _ => hw u
    rw [Finset.card_insert_of_notMem hv, Finset.prod_insert hv, Nat.factorial_succ]
    refine step_induction hv0 fun T hrec hT => ?_
    rw [ncard_pts_insert hw hv (T := T) fun _ hx => hx.le]
    simp only [← lt_sub_iff_add_lt]
    have h₁ := mul_le_mul_of_nonneg_left (ih T hT) (show (0 : ℝ) ≤ (s.card + 1) * w v by positivity)
    have h₂ : T ^ (s.card + 1) - (s.card + 1) * w v * T ^ s.card ≤
        (((s.card + 1) * s.card.factorial : ℕ) * (w v * ∏ u ∈ s, w u)) * (pts w (insert v s) (· < T - w v)).ncard := by
      rcases lt_or_ge 0 (T - w v) with h | h
      · refine le_trans ?_ (hrec h.le h)
        have := pow_add_mul_le_add_pow hT.le (b := -w v) (by linarith) (s.card + 1)
        rw [← sub_eq_add_neg, Nat.add_sub_cancel, Nat.cast_succ] at this
        linarith
      · refine le_trans ?_ (by positivity)
        have : T ≤ (s.card + 1) * w v := by nlinarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ _)]
        rw [pow_succ', sub_nonpos]
        exact mul_le_mul_of_nonneg_right this (by positivity)
    push_cast at h₂ ⊢
    linarith

theorem count_le_pow (hw : ∀ v, 0 < w v) (s : Finset σ) : ∀ T : ℝ, 0 ≤ T →
    (s.card.factorial * ∏ v ∈ s, w v) * (pts w s (· ≤ T)).ncard ≤ (T + ∑ v ∈ s, w v) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T hT; simp [pts_empty (w := w) (P := (· ≤ T)) hT]
  | insert v s hv ih =>
    have hv0 := hw v
    have hS : 0 ≤ ∑ u ∈ s, w u := Finset.sum_nonneg fun u _ => (hw u).le
    rw [Finset.card_insert_of_notMem hv, Finset.prod_insert hv, Finset.sum_insert hv, Nat.factorial_succ]
    refine step_induction hv0 fun T hrec hT => ?_
    rw [ncard_pts_insert hw hv (T := T) fun _ hx => hx]
    simp only [← le_sub_iff_add_le]
    have h₁ := mul_le_mul_of_nonneg_left (ih T hT) (show (0 : ℝ) ≤ (s.card + 1) * w v by positivity)
    have h₂ : (((s.card + 1) * s.card.factorial : ℕ) * (w v * ∏ u ∈ s, w u)) *
        (pts w (insert v s) (· ≤ T - w v)).ncard ≤ (T + ∑ u ∈ s, w u) ^ (s.card + 1) := by
      rcases le_or_gt 0 (T - w v) with h | h
      · exact (hrec h h).trans_eq (by congr 1; ring)
      · have : pts w (insert v s) (· ≤ T - w v) = ∅ :=
          Set.eq_empty_of_forall_notMem fun a ha => absurd ((weight_nonneg hw a).trans ha.2) h.not_ge
        rw [this, Set.ncard_empty, Nat.cast_zero, mul_zero]
        positivity
    have h₃ := pow_add_mul_le_add_pow (add_nonneg hT hS) (b := w v) (by positivity) (s.card + 1)
    rw [Nat.add_sub_cancel, add_assoc, add_comm _ (w v)] at h₃
    push_cast at h₂ h₃ ⊢
    linarith

end AbcFoundations.WittJets.WittPolynomials.MonomialCount
