module

public import AbcConjecture.Foundations.Tiling.WeightedValues
import AbcConjecture.Foundations.Tiling.WeightedValues.DegenerationBoundKey

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.TileContexts
variable {V M : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M] [DecidableEq M]

set_option linter.unusedSectionVars false

theorem ite_iff {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b := if_congr h rfl rfl

theorem of_ite_ne {p : Prop} {_ : Decidable p} {a : ℚ} (h : ite p a 0 ≠ 0) : p := (ite_ne_right_iff.1 h).1

def marked (b : ∀ v, X v → Bool) (o : V) (S : Finset V) (m₀ : M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  T (fun v => (z v).1) * if b o (z o).1 then unitOn S fun v => (z v).2 else if ∀ v, (z v).2 = m₀ then 1 else 0

private def marks {A : Type} {n : ℕ} (b : A → Bool) (a : Fin n → A) : Finset (Fin n) := {i | b (a i)}

private theorem card_marks {A : Type} [Fintype A] {n : ℕ} (b : A → Bool) (a : Fin n → A) :
    #(marks b a) = cnt b a true := by
  unfold marks cnt
  congr

private theorem exists_code (m₀ : M) (n n₁ : ℕ) :
    ∃ (enc : Finset (Fin n) → (Fin n → M) → Fin n₁ → M) (dec : Finset (Fin n) → (Fin n₁ → M) → Fin n → M),
      ∀ P, #P = n₁ → (∀ μ μ', enc P μ = enc P μ' ↔ ∀ i ∈ P, μ i = μ' i) ∧
        (∀ ν ν', (∀ i ∈ P, dec P ν i = dec P ν' i) ↔ ν = ν') ∧ ∀ ν, ∀ i ∉ P, dec P ν i = m₀ := by
  refine ⟨fun P μ k => if h : #P = n₁ then μ ((P.equivFinOfCardEq h).symm k) else m₀,
    fun P ν i => if h : #P = n₁ ∧ i ∈ P then ν (P.equivFinOfCardEq h.1 ⟨i, h.2⟩) else m₀,
    fun P hP => ⟨fun μ μ' => ?_, fun ν ν' => ⟨fun h => funext fun k => ?_, ?_⟩, fun ν i hi => by simp [hi]⟩⟩
  · simp only [hP, dite_true, funext_iff]
    exact ⟨fun h i hi => by simpa using h (P.equivFinOfCardEq hP ⟨i, hi⟩), fun h k => h _ (Subtype.prop _)⟩
  · simpa [hP] using h _ ((P.equivFinOfCardEq hP).symm k).2
  · rintro rfl _ _
    rfl

variable {b : ∀ v, X v → Bool} {o : V} {S : Finset V} {m₀ : M} {T : (∀ v, X v) → ℚ} {n : ℕ}

private theorem power_marked_apply (z : ∀ v, Fin n → X v × M) :
    pw n (marked b o S m₀ T) z = pw n T (fun v i => (z v i).1) *
      if (∀ u ∈ S, ∀ v ∈ S, ∀ i ∈ marks (b o) fun i => (z o i).1, (z u i).2 = (z v i).2) ∧
        ∀ v, ∀ i ∉ marks (b o) fun i => (z o i).1, (z v i).2 = m₀ then 1 else 0 := by
  simp only [pw, marked, prod_mul_distrib]
  congr 1
  split_ifs with h
  · refine prod_eq_one fun i _ => ?_
    by_cases hi : b o (z o i).1 = true
    · rw [ite_eq_left hi, unitOn, ite_eq_left fun u hu v hv => h.1 u hu v hv i (by simp [marks, hi])]
    · rw [ite_eq_right hi, ite_eq_left fun v => h.2 v i (by simp [marks, hi])]
  · by_contra hne
    have h1 := fun i => prod_ne_zero_iff.1 hne i (mem_univ i)
    refine h ⟨fun u hu v hv i hi => ?_, fun v i hi => ?_⟩
    · have h2 := h1 i
      rw [ite_eq_left (by simpa [marks] using hi), unitOn] at h2
      exact of_ite_ne h2 u hu v hv
    · have h2 := h1 i
      rw [ite_eq_right (by simpa [marks] using hi)] at h2
      exact of_ite_ne h2 v

private theorem marks_eq (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o)) {x : ∀ v, Fin n → X v}
    (hx : pw n T x ≠ 0) (v : V) : marks (b v) (x v) = marks (b o) (x o) :=
  filter_congr fun i _ => by rw [hb _ (prod_ne_zero_iff.1 hx i (mem_univ i)) v]

private theorem sum_extra (wt : ∀ v, X v → ℝ) (c : ℝ) (x : ∀ v, Fin n → X v) :
    ∑ v, ∑ i, (wt v (x v i) + if v = o ∧ b v (x v i) then c else 0) =
      ∑ v, ∑ i, wt v (x v i) + #(marks (b o) (x o)) * c := by
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single o (fun v _ hv => by simp [hv]) (by simp)]
  simp [marks, ← sum_filter]

theorem marked_ne_zero (h0 : T ≠ 0) : marked b o S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by simpa [marked, unitOn] using hx⟩

private theorem log_card_words (n₁ : ℕ) :
    Real.log (Fintype.card (Fin n₁ → M)) = n₁ * Real.log (Fintype.card M) := by simp

private theorem weightedValue_marked_le (φ : IntegralFunctional V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.letterWeightedValue (marked b o S m₀ T) (fun v a => wt v a.1) ≤
      φ.letterWeightedValue T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have : Nonempty M := ⟨m₀⟩
  refine φ.letterWeightedValue_le_of_forall_parts (marked_ne_zero h0) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := type_of_part_ne_zero hz
  set τ : ∀ v, X v → ℕ := fun v => cnt Prod.fst (z v)
  set n₁ := #(marks (b o) fun i => (z o i).1) with hn₁
  obtain ⟨enc, _, hcode⟩ := exists_code m₀ n n₁
  have hpart (x : ∀ v, Fin n → X v × M) (hx : ∀ v, cnt (fun a => a) (x v) = σ v) :
      part (fun _ a => a) T n τ (fun v i => (x v i).1) = pw n T fun v i => (x v i).1 :=
    part_of_type _ _ fun v => cnt_eq_of_cnt_id Prod.fst ((hx v).trans (hσ v).symm)
  have hτ : part (fun _ a => a) T n τ (fun v i => (z v i).1) ≠ 0 := by
    have h1 := power_ne_zero_of_part_ne_zero hz
    rw [power_marked_apply] at h1
    exact hpart z hσ ▸ left_ne_zero_of_mul h1
  have hτ' : part (fun _ a => a) T n τ ≠ 0 := Function.ne_iff.2 ⟨_, hτ⟩
  have hres : IsIntegerRestriction (part (fun _ a => a) (marked b o S m₀ T) n σ)
      (kr (part (fun _ a => a) T n τ) (unitOn (A := Fin n₁ → M) S)) := by
    refine zres_of_projection_substitution (fun v a => (fun i => (a i).1, enc (marks (b v) fun i => (a i).1) fun i => (a i).2))
      (fun v a => cnt (fun a => a) a = σ v ∧ ∀ i ∉ marks (b v) fun i => (a i).1, (a i).2 = m₀)
      (fun x hx => ?_) fun x hx => ?_
    · rw [part_of_type _ _ fun v => (hx v).1, power_marked_apply, kr, hpart x fun v => (hx v).1]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun hne => ?_)
      have hm := marks_eq hb hne
      have hcard : #(marks (b o) fun i => (x o i).1) = n₁ := by
        rw [hn₁, card_marks, card_marks]
        exact congrFun (cnt_eq_of_cnt_id (fun a : X o × M => b o a.1) ((hx o).1.trans (hσ o).symm)) true
      simp only [unitOn, hm, (hcode _ hcard).1]
      exact ite_iff (and_iff_left fun v => hm v ▸ (hx v).2)
    · by_contra hne
      have h1 := power_ne_zero_of_part_ne_zero hne
      rw [power_marked_apply] at h1
      exact hx fun v => ⟨type_of_part_ne_zero hne v, marks_eq hb (left_ne_zero_of_mul h1) v ▸
        (ite_ne_right_iff.1 (right_ne_zero_of_mul h1)).1.2 v⟩
  have h1 := φ.mono hres hp
  have h2 := φ.val_part_add_typeWt_le_weightedValue (fun _ a => a)
    (fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) T n τ hτ'
  rw [φ.unit S hτ', log_card_words] at h1
  rw [typeWt_eq _ (type_of_part_ne_zero hτ), sum_extra] at h2
  rw [typeWt_eq _ hσ]
  linarith

private theorem le_weightedValue_marked (φ : IntegralFunctional V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    (φ.letterWeightedValue T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) ≤
      φ.letterWeightedValue (marked b o S m₀ T) fun v a => wt v a.1 := by
  have : Nonempty M := ⟨m₀⟩
  refine φ.letterWeightedValue_le_of_forall_parts h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hτ := type_of_part_ne_zero hz
  set n₁ := #(marks (b o) (z o)) with hn₁
  obtain ⟨_, dec, hcode⟩ := exists_code m₀ n n₁
  have h1 := φ.unit (M := Fin n₁ → M) S hp
  have h2 := φ.val_add_le_weightedValue_of_projection (T := marked b o S m₀ T) (wt := fun v a => wt v a.1) (w := typeWt wt τ)
    (R := kr (part (fun _ a => a) T n τ) (unitOn (A := Fin n₁ → M) S))
    (fun v a i => (a.1 i, dec (marks (b v) a.1) a.2 i)) (fun v a => cnt (fun a => a) a.1 = τ v)
    (fun x hx => ?_) (fun x hx => by rw [kr, part_of_not_type _ T hx, zero_mul])
    (fun x hx => (typeWt_eq wt hx).le) (kronecker_ne_zero₂ hp (unitOn_ne_zero S))
  · rw [log_card_words] at h1
    rw [typeWt_eq _ hτ, sum_extra, ← typeWt_eq wt hτ]
    linarith
  · rw [kr, part_of_type _ T hx, power_marked_apply]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun hne => ?_)
    have hm := marks_eq hb hne
    have hcard : #(marks (b o) (x o).1) = n₁ := by
      refine Eq.trans ?_ hn₁.symm
      rw [card_marks, card_marks, cnt_eq_of_cnt_id (b o) ((hx o).trans (hτ o).symm)]
    simp only [unitOn, hm, (hcode _ hcard).2.1]
    exact ite_iff (and_iff_left fun v => (hcode _ hcard).2.2 _).symm

theorem weightedValue_marked_eq (φ : IntegralFunctional V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.letterWeightedValue (marked b o S m₀ T) (fun v a => wt v a.1) =
      φ.letterWeightedValue T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0 :=
  le_antisymm (weightedValue_marked_le φ h0 hb wt) (le_weightedValue_marked φ h0 hb wt)

end AbcFoundations.Tiling.TileContexts
