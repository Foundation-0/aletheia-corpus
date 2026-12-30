module

public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime.Stability

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LocalCut
open HCone LocalPeriod

structure Sizes (s : Sc) (m q q' : ℕ) [NeZero m] [NeZero q] [NeZero q'] : Prop where
  two : 2 ≤ q
  two' : 2 ≤ q'
  fit : ∀ X : NameSampleSpace → ZMod q, Unif X → ∃ E : NameSampleSpace → ZMod m, Unif E ∧ pr (fun ω => E ω ≠ rs m (iv X) ω) ≤ 2 * s.J⁻¹ ^ 5
  existsUniformApproxResidueSnd : ∀ Y : NameSampleSpace → ZMod q', Unif Y → ∃ E : NameSampleSpace → ZMod m, Unif E ∧ pr (fun ω => E ω ≠ rs m (iv Y) ω) ≤ 2 * s.J⁻¹ ^ 5
  wrap : (6 * q' : ℝ) / q ≤ s.J⁻¹ ^ 5
  share : 8 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4

theorem funOf_iv' {q : ℕ} (X : NameSampleSpace → ZMod q) : FunOf (iv X) X := by fun_of

section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
abbrev ShiftedBoxVariable (v : ℕ) : NameSampleSpace → ZMod q := variableMap₂ (B.g v) B.X
omit [NeZero q] [NeZero q'] in
theorem funOf_shiftedBoxVariable {Δ : Type} {Z : NameSampleSpace → Δ} (hX : FunOf B.X Z) (hY : FunOf B.Y Z) (v : ℕ) : FunOf (ShiftedBoxVariable B v) Z :=
  fun ω ω' e => by simp only [ShiftedBoxVariable, B.gX, sh, iv, hX ω ω' e, hY ω ω' e]
omit [NeZero q] [NeZero q'] in
theorem funOf_X (v : ℕ) : FunOf (pair B.X B.Y) (pair B.Y (ShiftedBoxVariable B v)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  simp only [ShiftedBoxVariable, B.gX, sh, iv, e₁, add_left_inj] at e₂
  exact Prod.ext e₂ e₁
omit [NeZero q] [NeZero q'] in
theorem fix_g {X : Type} [MulAction Ren X] {z : X} (hz : Fix (pair B.X B.Y) z) (v : ℕ) :
    Fix (pair B.X B.Y) (B.g v • z) := (hz.smul (B.g v)).mono
  (funOf_pair (funOf_shiftedBoxVariable B (funOf_fst _ _) (funOf_snd _ _) v) 
    (funOf_trans (fun ω ω' e => (congrFun (B.shiftCoordSnd v) ω).trans (e.trans (congrFun (B.shiftCoordSnd v) ω').symm)) (funOf_snd _ _)))
omit [NeZero q] [NeZero q'] in
theorem renameVar_Xv {g : Ren} {X₀ : NameSampleSpace → ZMod q} (hX : variableMap₂ g B.X = fun ω => B.X ω + X₀ ω) (hY : variableMap₂ g B.Y = B.Y)
    (v : ℕ) : variableMap₂ g (ShiftedBoxVariable B v) = fun ω => ShiftedBoxVariable B v ω + X₀ ω := funext fun ω => by
  have e₁ : B.X (g.1.symm ω) = B.X ω + X₀ ω := congrFun hX ω
  have e₂ : B.Y (g.1.symm ω) = B.Y ω := congrFun hY ω
  rw [ShiftedBoxVariable, B.gX]
  simp only [variableMap₂, Function.comp_apply, sh, iv, e₁, e₂]
  ring

variable (h : Sizes s m q q')
include h
theorem Sizes.uniform_pair_shiftedBoxVariable (v : ℕ) : Unif (pair (ShiftedBoxVariable B v) B.Y) := by
  have := (B.unif h.two h.two').variableMap₃ (B.g v)
  rwa [show variableMap₂ (B.g v) (pair B.X B.Y) = pair (ShiftedBoxVariable B v) (variableMap₂ (B.g v) B.Y) from rfl, B.shiftCoordSnd] at this
theorem Sizes.share_nonneg : 0 ≤ s.J⁻¹ ^ 5 := le_trans (by positivity) h.wrap
theorem Sizes.prob_shiftedBoxVariable_wrap_le {v : ℕ} (hv : v ≤ 6) :
    pr (fun ω => iv (ShiftedBoxVariable B v) ω ≠ iv B.X ω + v * iv B.Y ω) ≤ s.J⁻¹ ^ 5 := by
  obtain ⟨uX, -, i⟩ := unif_pair_iff.1 (B.unif h.two h.two')
  rw [ShiftedBoxVariable, B.gX]
  refine (AbcFoundations.JetTheory.prob_wrap_le uX (indep_right i (by fun_of)) (m := 6 * q') fun ω => ?_).trans h.wrap
  rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
  exact mul_le_mul (by exact_mod_cast hv) (abs_intVal_le _ ω) (abs_nonneg _) (by norm_num)
theorem Sizes.prob_ln_ne_residue_le {E₁ E₂ : NameSampleSpace → ZMod m} {a b : ℝ} (h₁ : pr (fun ω => E₁ ω ≠ rs m (iv B.X) ω) ≤ a)
    (h₂ : pr (fun ω => E₂ ω ≠ rs m (iv B.Y) ω) ≤ b) {v : ℕ} (hv : v ≤ 6) :
    pr (fun ω => ln E₁ E₂ v ω ≠ rs m (iv (ShiftedBoxVariable B v)) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  prob_le_add (prob_or_le₂ h₁ h₂) (h.prob_shiftedBoxVariable_wrap_le B hv) fun ω e e' => by
    simp only [not_or, not_not, rs] at e e' ⊢
    simp [ln, e.1, e.2, e']
theorem Sizes.prob_linearForm_neg_six_ne_residue_le {E E₂ : NameSampleSpace → ZMod m} {a b : ℝ} (h₁ : pr (fun ω => E ω ≠ rs m (iv (ShiftedBoxVariable B 6)) ω) ≤ a)
    (h₂ : pr (fun ω => E₂ ω ≠ rs m (iv B.Y) ω) ≤ b) :
    pr (fun ω => ln E E₂ (-6) ω ≠ rs m (iv B.X) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  prob_le_add (prob_or_le₂ h₁ h₂) (h.prob_shiftedBoxVariable_wrap_le B le_rfl) fun ω e e' => by
    simp only [not_or, not_not, rs] at e e' ⊢
    simp [ln, e.1, e.2, e']
theorem Sizes.hat_X {E : NameSampleSpace → ZMod m} {v : ℕ} (hE : Hat s E (iv (ShiftedBoxVariable B v))) : Hat s (variableMap₂ (B.g v)⁻¹ E) (iv B.X) := by
  have := hE.variableMap₆ ((unif_pair_iff.1 (h.uniform_pair_shiftedBoxVariable B v)).1.1.funOf (funOf_iv' _)) (B.g v)⁻¹
  rwa [show variableMap₂ (B.g v)⁻¹ (iv (ShiftedBoxVariable B v)) = iv (variableMap₂ (B.g v)⁻¹ (ShiftedBoxVariable B v)) from rfl, renameVar_inv_renameVar] at this
theorem Sizes.loc_Y : Loc (iv B.Y) := (B.unif h.two h.two').1.funOf (by fun_of)
theorem Sizes.hat_Y {E : NameSampleSpace → ZMod m} (hE : Hat s E (iv B.Y)) (v : ℕ) : Hat s (variableMap₂ (B.g v)⁻¹ E) (iv B.Y) := by
  have := hE.variableMap₆ (h.loc_Y B) (B.g v)⁻¹
  rwa [show variableMap₂ (B.g v)⁻¹ (iv B.Y) = iv (variableMap₂ (B.g v)⁻¹ B.Y) from rfl,
    show variableMap₂ (B.g v)⁻¹ B.Y = B.Y from (congrArg _ (B.shiftCoordSnd v).symm).trans (renameVar_inv_renameVar _ _)] at this
end Box

theorem threeNodes_le_six (v : Fin 3) : n3 v ≤ 6 := by revert v; decide
theorem prob_hat_ne_le {s : Sc} {m : ℕ} [NeZero m] {E E' : NameSampleSpace → ZMod m} {V : NameSampleSpace → ℤ} (h : Hat s E V) (h' : Hat s E' V) :
    pr (fun ω => E ω ≠ E' ω) ≤ 2 * s.J⁻¹ ^ 4 :=
  two_mul (s.J⁻¹ ^ 4) ▸ prob_le_add h.2 h'.2 fun _ e e' => not_not.2 ((not_not.1 e).trans (not_not.1 e').symm)
theorem hat_of_fix {s : Sc} {m : ℕ} [NeZero m] {E : NameSampleSpace → ZMod m} {V : NameSampleSpace → ℤ} (h : Hat s E V) {Δ : Type}
    {Z : NameSampleSpace → Δ} (hZ : Loc Z) (hV : FunOf V Z) {g : Ren} (hg : variableMap₂ g Z = Z) : Hat s (variableMap₂ g E) V :=
  renameVar_eq_of_funOf hg hV ▸ h.variableMap₆ (hZ.funOf hV) g

theorem ev_prime {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in adm, ∀ p : PrimeWindow₂ C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [ev_J_ge 7] with s hJ p
  exact_mod_cast (hJ.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem eventually_entropy_bounds (n C₀ : ℕ) : ∀ᶠ s : Sc in adm, ∀ p : PrimeWindow₂ C₀ s.J,
    Ok ((p.1 : ℕ) ^ n) s.lam s.eta (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [ev_pos, ev_fano 1, ev_t (n * (C₀ + 1)), ev_lam 1 2, ev_lam_ge 80, ev_J_ge 2] with
    s ⟨ht, htl, hlJ⟩ fano hn hl h80 hJ p
  have hJ0 : 0 < s.J := by linarith
  have hl0 : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have logp : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  have ent : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * s.t) := by gcongr
      _ ≤ s.t ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨hl0.le, by unfold Sc.eta; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, ent⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith [show Real.log s.J = s.t from rfl]))
      (inv_le_one_of_one_le₀ (by linarith [show Real.log s.J = s.t from rfl]))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := fano _ _ (by positivity) share (ent.trans (by linarith))
    rw [Sc.ti, pow_one, pow_one, ← le_div_iff₀' hl0] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
theorem ev_sizes (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in adm, ∀ (p : PrimeWindow₂ C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    Sizes s ((p.1 : ℕ) ^ n) (s.sz n C₀ k') (s.sz n C₀ k) := by
  filter_upwards [eventually_fit_of_unif n (C₀ := C₀) (by omega), ev_Del n (C₀ := C₀) (by omega), ev_J_ge 18] with
    s fit ⟨_, _, base⟩ hJ p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.base n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.base n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have le_sz : ∀ i, 1 ≤ i → s.base n C₀ ≤ s.sz n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.two_le_sz _ _ _, s.two_le_sz _ _ _, fun X hX => (fit _ X (le_sz k' (by omega)) hX).2 p,
    fun Y hY => (fit _ Y (le_sz k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.sz n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.sz, Sc.sz]
    push_cast
    have pow : (1 : ℝ) ≤ s.base n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.base n C₀ : ℝ) ^ k) * s.J ^ 5 := by gcongr; linarith
      _ = (s.base n C₀ : ℝ) ^ k * (18 * s.J ^ 5) := by ring
      _ ≤ (s.base n C₀ : ℝ) ^ k * s.base n C₀ := by gcongr
      _ ≤ (s.base n C₀ : ℝ) ^ k' := by rw [← pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)

end AbcFoundations.JetTheory.LocalCut
