/- Reading edition
Proves that quartic theta coordinates have no common zero, transform by an explicit factor
under period shifts, and determine the covered point up to proportionality.
-/

import P.Periods.C.CombinedThetaCoordinateIndex
import P.AdditionalResults.S.SchemeSectionEvalAndCoords

namespace PeriodLatticeRealization.ConcreteEstimates.LawExists

open Transcendence.K Torsion5 AbelianVarietyGalois CategoryTheory

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {m g k : ℕ} {c : importedCharts A.X (Fin m)}
  {u : (Fin g → ℂ) →+ CoordinateFamily A (e.comp (algebraMap K AlgNumbers))}

private abbrev toProjectiveCoordCover6 (c : importedCharts A.X (Fin m)) : ProjectiveCoordCover A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private theorem ex_add5 (s t : ℂ) : ex (s + t) = ex s * ex t := by rw [ex, ex, ex, mul_add, Complex.exp_add]

private theorem ex_mul_ex_neg (t : ℂ) : ex t * ex (-t) = 1 := by
  rw [← ex_add5, add_neg_cancel, ex, mul_zero, Complex.exp_zero]

private theorem ex_zero4 : ex 0 = 1 := by rw [ex, mul_zero, Complex.exp_zero]

private theorem ex_four_mul (t : ℂ) : ex (4 * t) = ex t ^ 4 := by
  rw [show (4 : ℂ) * t = t + t + t + t by ring]
  simp only [ex_add5]
  ring

private theorem sym_antisymm (a b : V (Fin g)) : sym a b = -sym b a := by simp [sym, dotProduct_comm]

private theorem sym_neg_neg (a b : V (Fin g)) : sym (-a) (-b) = sym a b := by simp [sym]

theorem form_ne_zero (Z : ThetaCoordinateUniformization c u k) (a : V (Fin g)) : (fun i => Z.form i a) ≠ 0 := by
  obtain ⟨j, -, hj, -⟩ := Z.unitFactor2 a
  intro h
  exact hj.ne_zero (congrFun h j)

theorem cover_eq_of_forms_proportional (Z : ThetaCoordinateUniformization c u k) {a b : V (Fin g)} {κ : ℂ} (h : ∀ i, Z.form i a = κ * Z.form i b) :
    Z.cover a = Z.cover b := by
  have hKappaNe : κ ≠ 0 := by
    rintro rfl
    exact form_ne_zero Z a (funext fun i => by simpa using h i)
  have hb : (toProjectiveCoordCover6 c).FieldInequalityAt (Z.cover b).schemeHom fun i => Z.form i a :=
    (ProjectiveCoordCover.FieldInequalityAt.smul (toProjectiveCoordCover6 c) (Z.unitFactor2 b)).2 ⟨Units.mk0 κ hKappaNe, funext fun i => by
      simp [h i, Units.smul_def]⟩
  exact CoordinateFamily.ext (congrArg (·.left) (ProjectiveCoordCover.FieldInequalityAt.ext (toProjectiveCoordCover6 c) (P := (Z.cover a).hom) (Q := (Z.cover b).hom)
    (Z.unitFactor2 a) hb))

theorem galois_form_proportional_of_labelSymmetry (Z : ThetaCoordinateUniformization c u k) {σ : RingAut ℂ} {a a' : V (Fin g)}
    (h : Z.HasLabelSymmetry σ a a') : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i, σ (Z.form i a) = κ * Z.form i a' := by
  have k₁ := ProjectiveCoordCover.FieldInequalityAt.map (toProjectiveCoordCover6 c) (σ : ℂ →+* ℂ) (Z.unitFactor2 a)
  have k₂ : (toProjectiveCoordCover6 c).FieldInequalityAt (Z.cover a').schemeHom fun i => (σ : ℂ →+* ℂ) (Z.form i a) := by
    unfold ThetaCoordinateUniformization.HasLabelSymmetry at h
    rw [h]
    exact k₁
  obtain ⟨κ, hκ⟩ := (ProjectiveCoordCover.FieldInequalityAt.smul (toProjectiveCoordCover6 c) (Z.unitFactor2 a')).1 k₂
  exact ⟨κ, κ.ne_zero, fun i => by simpa [Units.smul_def] using congrFun hκ i⟩

private theorem form_add_period_eq (Z : ThetaCoordinateUniformization c u k) {l : V (Fin g)} {χ : ℂ} (hχ : ∀ i, translateWitt 1 l (Z.form i) = χ • Z.form i)
    (i : Fin m) (x : V (Fin g)) : Z.form i (x + l) = χ * ex (sym x l) * Z.form i x := by
  have e₁ := congrFun (hχ i) x
  simp only [translateWitt, Complex.ofReal_one, one_mul, Pi.smul_apply, smul_eq_mul] at e₁
  rw [sym_antisymm l x, Complex.ofReal_neg] at e₁
  have e₂ := ex_mul_ex_neg (sym x l : ℂ)
  linear_combination ex (sym x l : ℂ) * e₁ - Z.form i (x + l) * e₂

theorem quartic_add_period (Z : ThetaCoordinateUniformization c u k) {l : V (Fin g)} (hl : Z.cover l = 0) (i : Fin 4 → Fin m) (a : V (Fin g)) :
    Z.fourFormProduct i (a + l) = ex (4 * sym a l) * Z.fourFormProduct i a := by
  obtain ⟨χ, hχ⟩ := Z.periodic l hl
  obtain ⟨χ', hχ'⟩ := Z.periodic (-l) (by rw [map_neg, hl, neg_zero])
  have one : χ * χ' = 1 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (form_ne_zero Z 0)
    have e₁ := form_add_period_eq Z hχ' j l
    have e₂ := form_add_period_eq Z hχ j 0
    rw [add_neg_cancel] at e₁
    rw [zero_add] at e₂
    have s₁ : sym l (-l) = 0 := by
      unfold sym
      rw [Prod.snd_neg, Prod.fst_neg, dotProduct_neg, dotProduct_neg, dotProduct_comm l.2 l.1]
      ring
    have s₂ : sym (0 : V (Fin g)) l = 0 := by simp [sym]
    rw [s₁, Complex.ofReal_zero, ex_zero4] at e₁
    rw [s₂, Complex.ofReal_zero, ex_zero4] at e₂
    have : (χ * χ' - 1) * Z.form j 0 = 0 := by linear_combination -e₁ - χ' * e₂
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hj)
  have fa (x : Fin m) : Z.form x (a + l) = χ * ex (sym a l) * Z.form x a := form_add_period_eq Z hχ x a
  have fb (x : Fin m) : Z.form x (-(a + l)) = χ' * ex (sym a l) * Z.form x (-a) := by
    rw [neg_add, form_add_period_eq Z hχ' x (-a), sym_neg_neg]
  simp only [ThetaCoordinateUniformization.fourFormProduct, fa, fb, ex_four_mul]
  linear_combination (χ * χ' + 1) * ex (sym a l) ^ 4 * (Z.form (i 0) a * Z.form (i 1) (-a) *
    (Z.form (i 2) a * Z.form (i 3) (-a))) * one

theorem exists_quartic_ne_zero (Z : ThetaCoordinateUniformization c u k) (a : V (Fin g)) : ∃ i, Z.fourFormProduct i a ≠ 0 := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 (form_ne_zero Z a)
  obtain ⟨i₁, h₁⟩ := Function.ne_iff.1 (form_ne_zero Z (-a))
  refine ⟨![i₀, i₁, i₀, i₁], ?_⟩
  simp only [ThetaCoordinateUniformization.fourFormProduct, Matrix.cons_val] at *
  simp_all

theorem cover_eq_of_quartics_proportional (Z : ThetaCoordinateUniformization c u k) {a b : V (Fin g)} {μ : ℂ}
    (h : ∀ i, Z.fourFormProduct i a = μ * Z.fourFormProduct i b) : Z.cover a = Z.cover b := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 (form_ne_zero Z b)
  obtain ⟨i₁, h₁⟩ := Function.ne_iff.1 (form_ne_zero Z (-b))
  have hx (x : Fin m) : Z.form x a * (Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a)) =
      μ * (Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b)) * Z.form x b := by
    have := h ![x, i₁, i₀, i₁]
    simp only [ThetaCoordinateUniformization.fourFormProduct, Matrix.cons_val] at this
    linear_combination this
  have β₀ : Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b) ≠ 0 := by simp_all
  have μ₀ : μ ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := exists_quartic_ne_zero Z a
    exact hi (by simpa using h i)
  have α₀ : Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a) ≠ 0 := by
    refine right_ne_zero_of_mul (a := Z.form i₀ a) fun q => ?_
    rw [hx i₀] at q
    simp_all
  refine cover_eq_of_forms_proportional Z (κ := μ * (Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b)) /
    (Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a))) fun x => ?_
  rw [div_mul_eq_mul_div, eq_div_iff α₀]
  exact hx x

end PeriodLatticeRealization.ConcreteEstimates.LawExists
