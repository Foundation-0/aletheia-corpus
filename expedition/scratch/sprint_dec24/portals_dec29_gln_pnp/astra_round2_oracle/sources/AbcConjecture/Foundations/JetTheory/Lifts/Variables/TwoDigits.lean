module

public import AbcConjecture.Foundations.JetTheory.Lifts.Variables.ResidueShifts

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Vars

variable {Δ : Type} {q r m k : ℕ} [NeZero q] [NeZero r] [NeZero m] [NeZero k]

theorem prob_wrap_le₂ {X : NameSampleSpace → ZMod q} {V : NameSampleSpace → ℤ} (hX : Unif X) (hi : Indep X V) {b : ℝ} (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    pr (fun ω => (((X ω + V ω).val : ℕ) : ℤ) ≠ (X ω).val + V ω) ≤ b / q := by
  simpa only [ZMod.card] using prob_le_div_card_of_card_le hX hi (fun v x => (((x + v).val : ℕ) : ℤ) ≠ x.val + v) fun ω => by
    convert (card_val_add_ne_le q (V ω)).trans (hb ω)

theorem prob_val_add_eq_expect_Ico {X : NameSampleSpace → ZMod q} {Z : NameSampleSpace → Δ} (hX : Unif X) (hi : Indep X Z) (c : ℤ) (P : Δ → ℤ → Prop) :
    pr (fun ω => P (Z ω) ((X ω).val + c)) = 𝔼 a ∈ Finset.Ico c (c + q), pr fun ω => P (Z ω) a :=
  (prob_eq_expect_of_unif hX hi fun z x => P z (x.val + c)).trans (expect_val q c fun a => pr fun ω => P (Z ω) a)

theorem prob_radix_eq_expect {E : NameSampleSpace → ZMod m} {K : NameSampleSpace → ZMod k} {Z : NameSampleSpace → Δ} (hE : Unif (pair E K)) (hi : Indep (pair E K) Z)
    (c : ℤ) (P : Δ → ℤ → Prop) : pr (fun ω => P (Z ω) ((E ω).val + m * (K ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + m * k), pr fun ω => P (Z ω) a :=
  (prob_eq_expect_of_unif hE hi fun z x => P z (x.1.val + m * x.2.val + c)).trans
    (expect_radix m k c fun a => pr fun ω => P (Z ω) a)

theorem exists_digits (hk : q / m = k) {X : NameSampleSpace → ZMod q} {Z : NameSampleSpace → Δ} (hX : Unif X) (hi : Indep X Z) :
    ∃ (E : NameSampleSpace → ZMod m) (K : NameSampleSpace → ZMod k), Unif (pair E K) ∧ Indep (pair E K) Z ∧
      pr (fun ω => ((X ω).val : ℤ) ≠ (E ω).val + m * (K ω).val) ≤ m / q := by
  obtain ⟨W, hW, hWi⟩ := exists_indep (ZMod m × ZMod k) hi.2.1
  have hle : m * k ≤ q := hk ▸ Nat.mul_div_le q m
  have hlt : q < m * k + m := hk ▸ Nat.lt_mul_div_succ q (NeZero.pos m)
  have hpos : 0 < m * k := Nat.mul_pos (NeZero.pos m) (NeZero.pos k)
  obtain ⟨g, hg, hτ⟩ := conj_near_keep (V := fun ω => ((X ω).val : ℤ))
    (V' := fun ω => ((W ω).1.val + m * (W ω).2.val : ℤ)) hi.2.1 (hX.1.comp fun x => (x.val : ℤ))
    (hW.1.comp fun x => (x.1.val + m * x.2.val : ℤ)) (τ := m / q) fun A => by
      have h₁ := prob_val_add_eq_expect_Ico hX hi 0 fun z a => (z, a) ∈ A
      have h₂ := prob_radix_eq_expect (E := fun ω => (W ω).1) (K := fun ω => (W ω).2) hW hWi 0 fun z a => (z, a) ∈ A
      simp only [add_zero, zero_add] at h₁ h₂
      rw [h₁, h₂, ← Nat.cast_mul]
      refine (le_abs_self _).trans ((abs_expect_sub_le (Finset.Ico_subset_Ico le_rfl (by omega))
        (Finset.nonempty_Ico.2 (by omega)) (fun _ => prob_nonneg₄ _) fun _ => prob_le_one₂ _).trans ?_)
      simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]
      gcongr
      rw [sub_le_iff_le_add']
      exact_mod_cast hlt.le
  refine ⟨fun ω => (variableMap₂ g W ω).1, fun ω => (variableMap₂ g W ω).2, hW.variableMap₃ g, hg ▸ hWi.variableMap₄ g, ?_⟩
  exact (prob_congr₅ fun _ => ne_comm).trans_le hτ

theorem exists_res (hm : m ≤ q) {X : NameSampleSpace → ZMod q} {Z : NameSampleSpace → Δ} (hX : Unif X) (hi : Indep X Z) :
    ∃ E : NameSampleSpace → ZMod m, Unif E ∧ Indep E Z ∧ pr (fun ω => E ω ≠ (X ω).val) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hEi, hτ⟩ := exists_digits (m := m) rfl hX hi
  refine ⟨E, (unif_pair_iff.1 hE).1, indep_left hEi fun _ _ e => congrArg Prod.fst e,
    prob_not_le_of_imp hτ fun ω e => ?_⟩
  simpa using (congrArg (Int.cast : ℤ → ZMod m) e).symm

theorem exists_dbl_model {Q : ℕ} [NeZero Q] (hk : q / Q = k) {X : NameSampleSpace → ZMod q} {Y : NameSampleSpace → ZMod r}
    (h : Unif (pair X Y)) : ∃ (E : NameSampleSpace → ZMod Q) (Y' : NameSampleSpace → ZMod r) (K : NameSampleSpace → ZMod k),
      Unif (pair E Y') ∧ Unif K ∧ Indep K (pair E Y') ∧
      pr (fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val) ≤ Q / q + k / r ∧
      pr (fun ω => ((Y' ω).val : ℤ) ≠ (Y ω).val + (K ω).val) ≤ k / r := by
  obtain ⟨hX, hY, hi⟩ := unif_pair_iff.1 h
  obtain ⟨E, K, hEK, hEKi, hτ⟩ := exists_digits hk hX hi
  obtain ⟨hE, hK, hiEK⟩ := unif_pair_iff.1 hEK
  obtain ⟨hY', hiY'⟩ := hEKi.symm.shear hY fun c => Equiv.addRight ((c.2.val : ℤ) : ZMod r)
  have hw := prob_wrap_le₂ (V := fun ω => ((K ω).val : ℤ)) (b := k) hY
    (indep_right hEKi.symm fun _ _ e => congrArg (fun c : ZMod Q × ZMod k => (c.2.val : ℤ)) e) fun ω => by
      rw [Int.cast_natCast, Nat.abs_cast]
      exact_mod_cast (ZMod.val_lt _).le
  refine ⟨E, fun ω => Y ω + (((K ω).val : ℤ) : ZMod r), K,
    unif_pair_iff.2 ⟨hE, hY', (indep_right hiY' fun _ _ e => congrArg Prod.fst e).symm⟩, hK,
    indep_right (hiY'.assoc hiEK).1.symm fun _ _ e => congrArg Prod.swap e,
    (prob_le_add₃ fun ω h₁ h₂ => ?_).trans (add_le_add hτ hw), hw⟩
  rw [not_not] at h₁ h₂ ⊢
  rw [h₁, h₂]
  ring

section Dbl
variable {A B Q : ℕ} [NeZero Q] {X : NameSampleSpace → ZMod (2 * A + 1)} {Y : NameSampleSpace → ZMod (2 * B + 1)}

open Classical in
theorem dbl_law (hk : (2 * A + 1) / Q = k) (h : Unif (pair X Y)) {M : ℕ} (h₁ : Q * B ≤ M) (h₂ : M ≤ Q * B + Q)
    (S : Set ℤ) : |pr (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) -
      𝔼 a ∈ Finset.Icc (-M : ℤ) M, if a ∈ S then (1 : ℝ) else 0| ≤
      Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ) + (2 * A + 3 * Q + 1) / (M + 1) := by
  obtain ⟨E, Y', -, hE, -, -, hτ, -⟩ := exists_dbl_model hk h
  have near := (abs_prob_sub_le_prob_ne _ _ fun a : ℤ => a + -(A + Q * B) ∈ S).trans hτ
  have law := prob_radix_eq_expect hE (indep_const hE.1) (-(A + Q * B)) fun _ a => a ∈ S
  have ind : ∀ a : ℤ, pr (fun _ => a ∈ S) = if a ∈ S then (1 : ℝ) else 0 := fun a => by
    by_cases ha : a ∈ S <;> simp [pr, ha]
  simp only [ind] at law
  rw [law, prob_congr₅ (B := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) fun ω => by ring_nf] at near
  exact (abs_sub_le _ _ _).trans (add_le_add near (abs_expect_box_le (NeZero.pos Q) h₁ h₂
    (fun a => by positivity) fun a => by split_ifs <;> norm_num))

theorem dbl_hat (hk : (2 * A + 1) / Q = k) (hm : m ≤ k) (h : Unif (pair X Y)) :
    ∃ E : NameSampleSpace → ZMod m, Unif E ∧ Indep E (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ)) ∧
      pr (fun ω => E ω ≠ (((Y ω).val - B : ℤ) : ZMod m)) ≤
        m / k + k / (2 * B + 1 : ℕ) + 2 * (Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ)) := by
  obtain ⟨E, Y', K, -, hK, hi, hτ, hw⟩ := exists_dbl_model hk h
  obtain ⟨E₂, hE₂, hi₂, hτ₂⟩ := exists_res hm hK hi
  obtain ⟨hE₃, hi₃⟩ := hi₂.shear hE₂ fun c => Equiv.subLeft (((c.2.val - B : ℤ) : ZMod m))
  obtain ⟨E', hE', hi', hτ'⟩ := exists_indep_near (V := fun ω => (((Y ω).val - B : ℤ) : ZMod m))
    (h.1.comp fun c => (c.1.val - A + Q * (c.2.val - B) : ℤ)) (h.1.comp fun c => ((c.2.val - B : ℤ) : ZMod m)) hE₃
    (indep_right hi₃ (Y := fun ω => ((E ω).val - A + Q * ((Y' ω).val - B) : ℤ))
      fun _ _ e => congrArg (fun c : ZMod Q × ZMod (2 * B + 1) => (c.1.val - A + Q * (c.2.val - B) : ℤ)) e)
  refine ⟨E', hE', hi', hτ'.trans (add_le_add ((prob_le_add₃ fun ω h₁ h₂ => ?_).trans (add_le_add hτ₂ hw)) ?_)⟩
  · rw [not_not] at h₁ h₂ ⊢
    simp only [Equiv.subLeft_apply, h₁, h₂]
    push_cast
    ring
  · refine mul_le_mul_of_nonneg_left (prob_not_le_of_imp hτ fun ω e => ?_) zero_le_two
    simp only [Function.comp]
    linarith

theorem dbl_shift (h : Unif (pair X Y)) (v : ℤ) : ∃ g : Ren,
    pr (fun ω => variableMap₂ g (fun ω => (((X ω).val - A : ℤ), ((Y ω).val - B : ℤ))) ω ≠
      (((X ω).val - A + v * ((Y ω).val - B) : ℤ), ((Y ω).val - B : ℤ))) ≤ |(v : ℝ)| * B / (2 * A + 1 : ℕ) := by
  obtain ⟨hX, hY, hi⟩ := unif_pair_iff.1 h
  obtain ⟨g, hgX, hgY⟩ := exists_shear hX hi fun y => Equiv.addRight ((v * (y.val - B) : ℤ) : ZMod (2 * A + 1))
  have hw := prob_wrap_le₂ (V := fun ω => v * ((Y ω).val - B)) (b := |(v : ℝ)| * B) hX
    (indep_right hi fun _ _ e => by simp only [e]) fun ω => by
      have hlt := ZMod.val_lt (Y ω)
      have hb : |((Y ω).val - B : ℤ)| ≤ B := abs_le.2 ⟨by omega, by omega⟩
      rw [Int.cast_mul, abs_mul]
      gcongr
      exact_mod_cast hb
  refine ⟨g, prob_not_le_of_imp hw fun ω e => ?_⟩
  have eX : X (g.1.symm ω) = X ω + (v * ((Y ω).val - B) : ℤ) := congrFun hgX ω
  have eY : Y (g.1.symm ω) = Y ω := congrFun hgY ω
  simp only [Function.comp, eX, eY, e]
  ring_nf
end Dbl

end AbcFoundations.JetTheory.Vars
