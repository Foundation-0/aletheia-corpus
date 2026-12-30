module
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.Sizes
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.LocalPeriod.NumericalBounds
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.Periodicity

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LocalPeriod
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : AbcNumberFields.LiftsT.Num s n C₀ p)
  {T : Tower W n s.lam (AbcNumberFields.LiftsT.eta s)} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q']
  (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (NameSampleSpace → ZMod q) → W.M.F} (hS : Sh T j δ yo)
  (hP : Per T s j δ q' yo)
  (fit : ∀ Y : NameSampleSpace → ZMod q', Unif Y →
    ∃ E : NameSampleSpace → ZMod (p ^ n), Unif E ∧ pr (fun ω => E ω ≠ rs _ (iv Y) ω) ≤ 2 * s.J⁻¹ ^ 5)
include h hq hS hP fit
theorem _root_.AbcNumberFields.LiftsT.per_shift {Δ : Type} {X₁ : NameSampleSpace → ZMod q} {A : NameSampleSpace → Δ} {Z : NameSampleSpace → ℤ} (hX : Unif X₁) (hi : Indep X₁ A)
    (hZ : FunOf Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m) (hmq : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : NameSampleSpace → ZMod q) (E : NameSampleSpace → ZMod (p ^ n)), Unif X ∧ Unif E ∧ Indep X (pair E A) ∧ Indep E (pair X₁ A) ∧
      dist (yo (sh X₁ fun ω => p * Z ω) ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • T.G j (sh E Z))
        (yo X ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • T.G j (sh E Z)) ≤ 3 * δ + 1 ∧
      dist (yo X₁ ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • T.G j E) (yo X ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • T.G j E) ≤ δ := by
  obtain ⟨Y, hY, iY⟩ := exists_indep (ZMod q') (hX.1.pair hi.2.1)
  obtain ⟨E₀, hE₀, near₀⟩ := fit Y hY
  obtain ⟨E, hE, iE, nearE⟩ := exists_hat_indep (V := rs (p ^ n) (iv Y)) iY (by fun_of) hE₀
  have hat := nearE.trans near₀
  have iX₁ : Indep X₁ (pair (pair E Y) A) := (iE.assoc hi).2
  obtain ⟨uX, iX⟩ := shift_sh (V := fun ω => -(p * iv Y ω)) hX iX₁ (by fun_of)
  set X := sh X₁ fun ω => -(p * iv Y ω) with hXdef
  have iYA : Indep Y A := indep_right iY (funOf_snd _ _)
  have iEA : Indep E (pair X₁ A) := indep_left iE (funOf_fst _ _)
  obtain ⟨uY₁, -⟩ := shift_sh hY iYA hZ
  obtain ⟨uE₁, -⟩ := shift_sh hE (indep_right iEA (funOf_snd _ _)) hZ
  have wrap := (prob_wrap_le hY (indep_right iYA hZ) hm).trans hmq
  obtain ⟨s5, s4⟩ := h.share 4
  obtain ⟨-, s3⟩ := h.share 3
  have fY₁ : FunOf (sh Y Z) (pair (pair E Y) A) := fun ω ω' e => by
    simp only [pair, Prod.mk.injEq] at e
    simp only [sh, e.1.2, hZ ω ω' e.2]
  have hat₁ : Hat s (sh E Z) (iv (sh Y Z)) := by
    refine ⟨uE₁, (prob_le_add hat wrap fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)⟩
    simp only [rs, not_not] at h₁ h₂ ⊢
    rw [h₂, sh, h₁, Int.cast_add]
  have per₁ := hP X (sh Y Z) (sh E Z) (unif_pair uX uY₁ (indep_right iX fY₁)) hat₁
  have per₀ := hP X Y E (unif_pair uX hY (indep_right iX (by fun_of))) ⟨hE, hat.trans (by linarith)⟩
  have back : (sh X fun ω => p * iv Y ω) = X₁ := funext fun ω => by simp [hXdef, sh]
  rw [back] at per₀
  refine ⟨X, E, uX, hE, indep_right iX (by fun_of), iEA, ?_, per₀⟩
  have u₁ := (shift_sh (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [hZ ω ω' e]).1
  have u₂ := (shift_sh (V := fun ω => p * iv (sh Y Z) ω) uX iX fun ω ω' e => by
    simp only [iv, fY₁ ω ω' e]).1
  have up := near h.two_le_J hq hS.eqv hS.up u₁ u₂ ((prob_mono₃ fun ω hne hw => hne (by
    simp only [sh, hXdef] at hw ⊢
    rw [hw]; push_cast; ring)).trans (wrap.trans (by linarith)))
  have := h.kap_weight h.hi_mem.2
  have := dist_box_right (yo (sh X₁ fun ω => p * Z ω)) (yo (sh X fun ω => p * iv (sh Y Z) ω))
    (hiN (AbcNumberFields.LiftsT.eta s) s.lam • T.G j (sh E Z))
  linarith [dist_triangle (yo (sh X₁ fun ω => p * Z ω) ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • T.G j (sh E Z))
    (yo (sh X fun ω => p * iv (sh Y Z) ω) ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • T.G j (sh E Z))
    (yo X ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • T.G j (sh E Z))]
include hj
theorem _root_.AbcNumberFields.LiftsT.per_one {m : ℝ} (hmq : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : NameSampleSpace → ZMod q} {V : NameSampleSpace → ℤ} (hX : Unif X₁) (hi : Indep X₁ V)
    (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) : dist (yo (sh X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have div : ∀ ω, (p : ℤ) * (V ω / p) = V ω := fun ω =>
    Int.mul_ediv_cancel' ((dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1)
  have small : ∀ ω, |((V ω / p : ℤ) : ℝ)| ≤ m := fun ω => by
    refine le_trans ?_ (hV ω).2
    exact_mod_cast Int.abs_ediv_le_abs _ _
  have fZ : FunOf (fun ω => V ω / p) V := by fun_of
  obtain ⟨X, E, -, uE, -, iE, d₁, d₀⟩ := AbcNumberFields.LiftsT.per_shift h hq hS hP fit hX hi fZ small hmq
  have same : T.G j (sh E fun ω => V ω / p) = T.G j E := by
    refine T.G_mod j hj.le _ _ (shift_sh uE (indep_right iE (funOf_snd _ _)) fZ).1 uE fun ω => ?_
    have : (p : ℤ) ^ j ∣ V ω / p := by
      rw [← mul_dvd_mul_iff_left hp, div, ← pow_succ']
      exact (hV ω).1
    simpa [sh] using (Int.castRingHom (ZMod (p ^ n))).map_dvd this
  simp only [same, div] at d₁
  have isNormalPoint₂ := T.GIsNormalPoint j hj.le
  have cancel := (N_cancel_var iE ((isNormalPoint₂.inN E uE).smul (hiN (AbcNumberFields.LiftsT.eta s) s.lam)) (fix_of_eqv isNormalPoint₂.eqv uE (funOf_refl _) _)
    ((hS.eqv.fix (shift_sh hX hi (funOf_refl V)).1).mono (by fun_of)) ((hS.eqv.fix hX).mono (funOf_fst _ _))).1
  rw [← cancel, box_comm _ (yo (sh X₁ V)), box_comm _ (yo X₁)]
  linarith [dist_triangle_right (yo (sh X₁ V) ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • T.G j E) (yo X₁ ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • T.G j E)
    (yo X ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • T.G j E)]
theorem _root_.AbcNumberFields.LiftsT.per_two (hmq : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : NameSampleSpace → ZMod q} {E' : NameSampleSpace → ZMod (p ^ n)}
    (hu : Unif (pair X₁ E')) : dist (yo (sh X₁ fun ω => -(p * iv E' ω)) ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • T.G j E')
      (yo X₁ ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • T.G j E') ≤ 4 * δ + 1 := by
  obtain ⟨hX, uE', hi⟩ := unif_pair_iff.1 hu
  have fZ : FunOf (fun ω => -iv E' ω) E' := by fun_of
  obtain ⟨X, E, uX, uE, iX, iE, d₁, d₀⟩ := AbcNumberFields.LiftsT.per_shift h hq hS hP fit hX hi fZ
    (m := (p : ℝ) ^ n) (fun ω => by simpa using abs_intVal_le E' ω) hmq
  simp only [mul_neg] at d₁
  set R := hiN (AbcNumberFields.LiftsT.eta s) s.lam
  have isNormalPoint₂ := T.GIsNormalPoint j hj.le
  have iEE' : Indep E E' := indep_right iE (funOf_snd _ _)
  obtain ⟨uD, iD⟩ := shift_sh uE iEE' fZ
  have nG : ∀ {L}, Unif L → InInvariantPolarCone (R • T.G j L) := fun hL => (isNormalPoint₂.inN _ hL).smul R
  have fG : ∀ {L}, Unif L → Fix L (R • T.G j L) := fun hL => fix_of_eqv isNormalPoint₂.eqv hL (funOf_refl _) R
  have flat : R • T.G j (sh E fun ω => -iv E' ω) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ R • T.G j E' := by
    have := T.G_flat j hj.le _ _ (unif_pair uD uE' iD)
    rw [show (fun ω => sh E (fun ω => -iv E' ω) ω + E' ω) = E from funext fun ω => by simp [sh, cast_intVal]] at this
    rw [← smul_box, ← smul_box, this]
  have move : ∀ {X₂ : NameSampleSpace → ZMod q}, Unif X₂ → Indep E (pair X₂ E') →
      (yo X₂ ⊞₂ R • T.G j (sh E fun ω => -iv E' ω)) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') ∧
      (yo X₂ ⊞₂ R • T.G j E) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') := fun {X₂} u₂ i₂ => by
    have fy := (hS.eqv.fix u₂).mono (funOf_fst X₂ E')
    have fb := (fG uE').mono (funOf_snd X₂ E')
    have i₃ := (shift_sh uE i₂ (funOf_trans fZ (funOf_snd _ _))).2
    constructor
    · rw [box_comm (yo X₂), ← (N_cancel_var i₃ (nG uD) (fG uD) fy fb).2, box_swap i₃ (nG uD) (fG uD) fy fb, flat,
        box_swap i₂ (nG uE) (fG uE) fy fb]
    · rw [box_comm (yo X₂), ← (N_cancel_var i₂ (nG uE) (fG uE) fy fb).2]
  have u₁ := (shift_sh (V := fun ω => -(p * iv E' ω)) hX hi (by fun_of)).1
  have i₁ : Indep E (pair (sh X₁ fun ω => -(p * iv E' ω)) E') := indep_right iE (by fun_of)
  have iX' : Indep E (pair X E') := (iX.assoc iEE').2
  have e₁ := (dist_box_right _ _ (R • T.G j E')).trans d₁
  have e₀ := (dist_box_right _ _ (R • T.G j E')).trans d₀
  rw [(move u₁ i₁).1, (move uX iX').1] at e₁
  rw [(move hX iE).2, (move uX iX').2] at e₀
  have fb := (fG uE').mono (funOf_snd X₁ E')
  rw [← (N_cancel_var iE (nG uE) (fG uE) (fix_box ((hS.eqv.fix u₁).mono (by fun_of)) fb)
    (fix_box ((hS.eqv.fix hX).mono (funOf_fst _ _)) fb)).1]
  exact (dist_triangle_right _ _ _).trans ((add_le_add e₁ e₀).trans_eq (by ring))
end AbcFoundations.JetTheory.LocalPeriod
