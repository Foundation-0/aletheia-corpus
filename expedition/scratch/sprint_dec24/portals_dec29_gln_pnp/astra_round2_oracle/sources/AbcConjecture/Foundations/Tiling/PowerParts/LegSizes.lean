module

public import AbcConjecture.Foundations.Tiling.PowerParts.ChainTile

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.PowerParts

section legs
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}

theorem legLog_nonneg (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ legLog T v := Real.log_natCast_nonneg _

theorem legLog_le (h0 : T ≠ 0) {v : Bool ⊕ E} {α : Type} (S : Finset α) (f : α → X v)
    (h : ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c : ℝ} (hc : #S ≤ Real.exp c) : legLog T v ≤ c := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  rw [legLog, Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x₀ v, by simpa using ⟨x₀, hx₀, rfl⟩⟩))]
  refine le_trans (Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)) hc
  obtain ⟨x, hx, rfl⟩ := (mem_filter.1 ha).2
  exact h x hx

theorem le_legLog {v : Bool ⊕ E} {α : Type} [Fintype α] (f : α → X v) (hf : Function.Injective f)
    (h : ∀ a, ∃ x, T x ≠ 0 ∧ x v = f a) : Real.log (Fintype.card α) ≤ legLog T v :=
  log_nat_mono (card_le_card_of_injOn f (fun a _ => by simpa using h a) hf.injOn)

end legs

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset Bit} {E : Finset ℝ} {j n : ℕ}
  {s : Sys Bit ρ κ} {τ : TileParty E → κ ⊕ ρ → ℕ}

theorem card_words_eq (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card (Fin n → A) : ℝ) = Real.exp (n * Real.log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp

theorem nonempty_of_ne_zero (hn : 0 < n) (h : tilePart s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (Words I j) :=
  let ⟨r, i, ω, _⟩ := exists_occurs h
  ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩

theorem legLog_o_le (hn : 0 < n) (h : tilePart s I E j n τ ≠ 0) :
    legLog (tilePart s I E j n τ) (.inl false) ≤ n * Lam I j + n * Real.log (Fintype.card κ) := by
  obtain ⟨-, _, _⟩ := nonempty_of_ne_zero hn h
  refine legLog_le h (univ : Finset ((Fin n → Words I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).lab ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, -, rfl⟩ := exists_entry hx
    exact ⟨(ω, i), mem_univ _, rfl⟩
  · rw [card_univ, Fintype.card_prod, Nat.cast_mul, card_words_eq, card_words_eq, Real.exp_add, Lam]

private theorem legLog_t_le_of (hn : 0 < n) (h : tilePart s I E j n τ ≠ 0) (W : Finset (Fin n → ρ))
    (hW : ∀ r, cnt (fun a => a) r = rowCount τ → r ∈ W) {c : ℝ} (hc : #W ≤ Real.exp c) :
    legLog (tilePart s I E j n τ) (.inl true) ≤ n * Lam I j + c := by
  obtain ⟨-, -, _⟩ := nonempty_of_ne_zero hn h
  refine legLog_le h ((univ : Finset (Fin n → Words I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).lab ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := exists_entry hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r ho.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, card_words_eq, Real.exp_add, Lam]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem legLog_t_le_ent (hn : 0 < n) (h : tilePart s I E j n τ ≠ 0) :
    legLog (tilePart s I E j n τ) (.inl true) ≤ n * Lam I j + n * ∑ r, Real.negMulLog (rowCount τ r / n) := by
  classical
  exact legLog_t_le_of hn h {r | cnt (fun a => a) r = rowCount τ} (by simp)
    (card_le_exp hn _ _ fun _ hr => (mem_filter.1 hr).2)

theorem legLog_t_le_log (hn : 0 < n) (h : tilePart s I E j n τ ≠ 0) :
    legLog (tilePart s I E j n τ) (.inl true) ≤ n * Lam I j + n * Real.log (Fintype.card ρ) := by
  classical
  obtain ⟨_, -, -⟩ := nonempty_of_ne_zero hn h
  exact legLog_t_le_of hn h univ (by simp) (card_words_eq ρ n).le

theorem le_legLog_t (h : tilePart s I E j n τ ≠ 0) : n * Lam I j ≤ legLog (tilePart s I E j n τ) (.inl true) := by
  obtain ⟨r, i, -, ho⟩ := exists_occurs h
  have := le_legLog (T := tilePart s I E j n τ) (fun ω : Fin n → Words I j => entry s E r i ω (.inl true))
    (fun _ _ e => (entry_t_inj e).2) fun ω => ⟨_, ho.tilePart_ne_zero ω, rfl⟩
  simpa [Lam] using this

theorem legLog_lat_le (hn : 0 < n) (h : tilePart s I E j n τ ≠ 0) (e : E) :
    legLog (tilePart s I E j n τ) (.inr e) ≤
      n * Real.log (Fintype.card κ) + ∑ c, colCount τ c * logLabelCount (s.x c e) I j := by
  classical
  obtain ⟨-, _, _⟩ := nonempty_of_ne_zero hn h
  let lab : κ → Finset (Labels I j) := fun c => univ.image (Words.lab (s.x c e))
  let W : Finset (Fin n → κ) := {i | cnt (fun a => a) i = colCount τ}
  refine legLog_le h (W.sigma fun i => Fintype.piFinset fun k => lab (i k))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := exists_entry hx
    refine ⟨⟨i, fun k => (ω k).lab (s.x (i k) e)⟩, mem_sigma.2 ⟨by simpa [W] using ho.col, ?_⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ _)
  · have hlab (c : κ) : (#(lab c) : ℝ) = Real.exp (logLabelCount (s.x c e) I j) :=
      (Real.exp_log (Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _)))).symm
    have hterm : ∀ i ∈ W, (#(Fintype.piFinset fun k => lab (i k)) : ℝ) =
        Real.exp (∑ c, colCount τ c * logLabelCount (s.x c e) I j) := fun i hi => by
      rw [Fintype.card_piFinset, Nat.cast_prod, prod_congr rfl fun k _ => hlab (i k), ← Real.exp_sum,
        sum_eq_sum_cnt (fun a => a) i fun c => logLabelCount (s.x c e) I j, (mem_filter.1 hi).2]
      simp only [mul_comm]
    rw [card_sigma, Nat.cast_sum, sum_congr rfl hterm, sum_const, nsmul_eq_mul, Real.exp_add, ← card_words_eq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (Real.exp_pos _).le

theorem wd_sq (j : ℕ) : wd j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem wd_sq_le (j : ℕ) : wd j ^ 2 ≤ 2 := by
  rw [wd_sq]
  exact div_le_self zero_le_two (one_le_pow₀ one_le_two)

theorem wd_le (j : ℕ) : wd j ≤ 2 := by nlinarith [wd_sq_le j, wd_pos j]

theorem Lam_mul_wd_sq (I : Finset Bit) (j : ℕ) : Lam I j * wd j ^ 2 ≤ 2 * Real.log (Fintype.card (Cube I)) := by
  have h : Lam I j ≤ 2 ^ j * Real.log (Fintype.card (Cube I)) := by
    have := log_nat_mono (Fintype.card_le_of_injective (fun ω : Words I j => ω.1) Subtype.val_injective)
    rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_two] at this
  rw [wd_sq]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp

end AbcFoundations.Tiling.PowerParts
