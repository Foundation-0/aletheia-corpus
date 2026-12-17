/- Reading edition
Bounds log-sizes of coordinate projections of scheme power slices by balanced-word counts
plus log cardinalities or row entropies, and records dyadic scale identities such as
square equal to 2/2^j.
-/

module

public import P.Auxiliary.S.SchemeStabilizerSymmetriesPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.MatrixConstruction2

section sumFamily
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ}

theorem log_support_card_nonneg (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ logFiberCard T v :=
  Real.log_natCast_nonneg _

theorem log_support_card_le_of_cover (h0 : T ≠ 0) {v : Bool ⊕ E} {α : Type} (S : Finset α) (f : α → X v)
    (h : ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c : ℝ} (hc : #S ≤ Real.exp c) :
    logFiberCard T v ≤ c := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine (Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x v, ?_⟩))).2
    ((Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)).trans hc)
  · exact mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  · obtain ⟨-, y, hy, rfl⟩ := mem_filter.1 (mem_coe.1 ha)
    exact h y hy

end sumFamily

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : PathScheme BinaryIndex ρ κ} {τ : SchemeVertex E → κ ⊕ ρ → ℕ}

theorem card_words_eq_exp_mul_log (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card (Fin n → A) : ℝ) = Real.exp (n * Real.log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp [Fintype.card_fun]

theorem nonempty_of_scheme_slice_ne_zero (hn : 0 < n) (h : typeModel s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (CMFieldProperties2 I j) := by
  obtain ⟨r, i, ω, -⟩ := exists_admissible_of_slice_ne_zero h
  exact ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩

theorem column_log_support_card_le (hn : 0 < n) (h : typeModel s I E j n τ ≠ 0) :
    logFiberCard (typeModel s I E j n τ) (.inl false) ≤ n * logBalancedWordCount I j + n * Real.log (Fintype.card κ) := by
  obtain ⟨-, hκ, hW⟩ := nonempty_of_scheme_slice_ne_zero hn h
  refine log_support_card_le_of_cover h (univ : Finset ((Fin n → CMFieldProperties2 I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).component2 ⊥)) (fun x hx => ?_) (le_of_eq ?_)
  · obtain ⟨r, i, ω, -, rfl⟩ := exists_admissible_of_apply_ne_zero hx
    exact ⟨(ω, i), mem_univ _, rfl⟩
  · rw [logBalancedWordCount, card_univ, Fintype.card_prod, Nat.cast_mul, card_words_eq_exp_mul_log, card_words_eq_exp_mul_log,
      Real.exp_add]

private theorem row_log_support_le_of_cover (hn : 0 < n) (h : typeModel s I E j n τ ≠ 0)
    (W : Finset (Fin n → ρ)) (hW : ∀ r, left_independent_input_proof (fun a => a) r = trueRowMultiplicity τ → r ∈ W) {c : ℝ}
    (hc : #W ≤ Real.exp c) :
    logFiberCard (typeModel s I E j n τ) (.inl true) ≤ n * logBalancedWordCount I j + c := by
  obtain ⟨-, -, hω⟩ := nonempty_of_scheme_slice_ne_zero hn h
  refine log_support_card_le_of_cover h ((univ : Finset (Fin n → CMFieldProperties2 I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).component2 ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, hr, rfl⟩ := exists_admissible_of_apply_ne_zero hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r hr.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, card_words_eq_exp_mul_log, Real.exp_add]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem row_log_support_le_entropy (hn : 0 < n) (h : typeModel s I E j n τ ≠ 0) :
    logFiberCard (typeModel s I E j n τ) (.inl true) ≤
      n * logBalancedWordCount I j + n * ∑ r, Real.negMulLog (trueRowMultiplicity τ r / n) :=
  row_log_support_le_of_cover hn h {u | left_independent_input_proof (fun a => a) u = trueRowMultiplicity τ}
    (fun r hr => mem_filter.2 ⟨mem_univ r, hr⟩)
    (card_type_class_le_exp_entropy hn _ _ fun u hu => (mem_filter.1 hu).2)

theorem row_log_support_le_log_card (hn : 0 < n) (h : typeModel s I E j n τ ≠ 0) :
    logFiberCard (typeModel s I E j n τ) (.inl true) ≤ n * logBalancedWordCount I j + n * Real.log (Fintype.card ρ) := by
  obtain ⟨hρ, -, -⟩ := nonempty_of_scheme_slice_ne_zero hn h
  exact row_log_support_le_of_cover hn h univ (fun r _ => mem_univ r)
    (le_of_eq (by rw [card_univ, card_words_eq_exp_mul_log]))

theorem balanced_log_count_le_row_support (h : typeModel s I E j n τ ≠ 0) :
    n * logBalancedWordCount I j ≤ logFiberCard (typeModel s I E j n τ) (.inl true) := by
  classical
  obtain ⟨r, i, -, hr⟩ := exists_admissible_of_slice_ne_zero h
  rw [logFiberCard, filter_congr_decidable]
  refine Eq.trans_le ?_ (log_natCast_mono (card_le_card_of_injOn (s := univ)
    (fun ω => schemeAssignmentTuple s E r i ω (.inl true))
    (fun ω _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, _, hr.slice_apply_ne_zero ω, rfl⟩))
    fun ω _ ω' _ e => (row_assignment_eq_imp e).2))
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, logBalancedWordCount]

theorem path_log_support_card_le (hn : 0 < n) (h : typeModel s I E j n τ ≠ 0) (e : E) :
    logFiberCard (typeModel s I E j n τ) (.inr e) ≤
      n * Real.log (Fintype.card κ) + ∑ c, colCount τ c * logClassWordCount (s.x c e) I j := by
  obtain ⟨-, hκ, hω⟩ := nonempty_of_scheme_slice_ne_zero hn h
  simp only [mul_comm (colCount τ _ : ℝ)]
  refine log_support_card_le_of_cover h (({i | left_independent_input_proof (fun a => a) i = colCount τ} : Finset (Fin n → κ)).sigma
    fun i => Fintype.piFinset fun k => univ.image (CMFieldProperties2.component2 (s.x (i k) e)))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, hr, rfl⟩ := exists_admissible_of_apply_ne_zero hx
    exact ⟨⟨i, _⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hr.mapVector⟩,
      Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ (ω k))⟩, rfl⟩
  rw [card_sigma, Nat.cast_sum, Real.exp_add]
  refine (sum_le_card_nsmul _ _ (Real.exp (∑ c, logClassWordCount (s.x c e) I j * colCount τ c))
    fun i hi => le_of_eq ?_).trans ?_
  · rw [Fintype.card_piFinset, Nat.cast_prod, ← (mem_filter.1 hi).2, ← sum_eq_sum_mul_count,
      Real.exp_sum]
    exact prod_congr rfl fun k _ =>
      (Real.exp_log (Nat.cast_pos.2 (univ_nonempty.image _).card_pos)).symm
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.2 (card_le_univ _)).trans (card_words_eq_exp_mul_log κ n).le) (Real.exp_pos _).le

theorem dyadic_scale_sq (j : ℕ) : dyadicScale j ^ 2 = 2 / 2 ^ j :=
  Real.sq_sqrt (by positivity)

theorem variance_sq_le_two (j : ℕ) : dyadicScale j ^ 2 ≤ 2 :=
  (dyadic_scale_sq j).trans_le (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))

theorem variance_le_two (j : ℕ) : dyadicScale j ≤ 2 := by
  nlinarith [variance_sq_le_two j, dyadic_scale_pos j]

theorem log_balanced_count_mul_variance_sq_le (I : Finset BinaryIndex) (j : ℕ) :
    logBalancedWordCount I j * dyadicScale j ^ 2 ≤ 2 * Real.log (Fintype.card (BinaryAssignment I)) := by
  have := log_natCast_mono (Fintype.card_le_of_injective
    (Subtype.val : CMFieldProperties2 I j → Fin (2 ^ j) → BinaryAssignment I) Subtype.val_injective)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  push_cast at this
  rw [dyadic_scale_sq, mul_div_left_comm, logBalancedWordCount]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  exact this.trans_eq (mul_comm _ _)

end AuxiliaryTheory.PlanarValuation.MatrixConstruction2
