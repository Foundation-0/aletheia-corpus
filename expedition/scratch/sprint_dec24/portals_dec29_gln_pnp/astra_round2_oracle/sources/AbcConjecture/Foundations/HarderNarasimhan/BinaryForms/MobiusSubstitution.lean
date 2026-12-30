module

public import AbcConjecture.Foundations.HarderNarasimhan.BinaryForms.Basic

@[expose] public section

open Polynomial
noncomputable section
namespace AbcFoundations.JetTheory.BinaryForms

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def sub (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  form D q (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

variable (γ : GL (Fin 2) k)

theorem natDegree_sub_le (D : ℕ) (q : k[X]) : (sub γ D q).natDegree ≤ D :=
  natDegree_form_le D q natDegree_linear_le natDegree_linear_le

theorem form_sub_apply (D : ℕ) (q : k[X]) (x y : A) : form D (sub γ D q) x y =
    form D q (algebraMap k A (γ 0 0) * x + algebraMap k A (γ 0 1) * y)
      (algebraMap k A (γ 1 0) * x + algebraMap k A (γ 1 1) * y) := by
  rw [sub, form_form D q natDegree_linear_le natDegree_linear_le, form_linear, form_linear]

theorem sub_sub (γ' : GL (Fin 2) k) (D : ℕ) (q : k[X]) : sub γ' D (sub γ D q) = sub (γ * γ') D q := by
  rw [sub, form_sub_apply, sub]
  congr 1 <;> simp only [algebraMap_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul] <;> ring

theorem sub_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : sub 1 D q = q := by
  simpa [sub] using form_X_one hq

theorem sub_inv {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : sub γ⁻¹ D (sub γ D q) = q := by
  rw [sub_sub, mul_inv_cancel, sub_one hq]

theorem sub_zero (D : ℕ) : sub γ D 0 = 0 := by
  simp [sub, form]

theorem sub_eq_zero {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : sub γ D q = 0 ↔ q = 0 :=
  ⟨fun h => by rw [← sub_inv γ hq, h, sub_zero], fun h => h ▸ sub_zero γ D⟩

theorem sub_mul {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    sub γ (D + E) (p * q) = sub γ D p * sub γ E q := form_mul hp hq _ _

theorem sub_pow {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : sub γ n (L ^ n) = sub γ 1 L ^ n := form_pow hL n _ _

theorem lineVanishingForm_sub (D : ℕ) (l : OnePoint k) (f g : k[X]) :
    lineVanishingForm l (sub γ D f) (sub γ D g) = sub γ D (lineVanishingForm l f g) := by
  cases l with
  | infty => rfl
  | coe v => simp only [lineVanishingForm, OnePoint.elim_some, sub, form_sub, form_C_mul, algebraMap_eq]

theorem apply_ne_zero_or {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ 0 0 * x + γ 0 1 * y ≠ 0 ∨ γ 1 0 * x + γ 1 1 * y ≠ 0 := by
  by_contra hc
  push Not at hc
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  rcases h with h | h
  · exact mul_ne_zero hd h (by linear_combination γ 1 1 * hc.1 - γ 0 1 * hc.2)
  · exact mul_ne_zero hd h (by linear_combination γ 0 0 * hc.2 - γ 1 0 * hc.1)

theorem px_ne_zero_or_py_ne_zero (s : OnePoint k) : px s ≠ 0 ∨ py s ≠ 0 := by
  cases s <;> simp [px, py]

variable [DecidableEq k]

theorem smul_eq_ratio (s : OnePoint k) :
    γ • s = ratio (γ 1 0 * px s + γ 1 1 * py s) (γ 0 0 * px s + γ 0 1 * py s) := by
  cases s with
  | infty => rw [OnePoint.smul_infty_eq_ite]; simp [ratio, px, py]
  | coe v => rw [OnePoint.smul_some_eq_ite]; simp [ratio, px, py]

theorem smul_ratio {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ • ratio x y = ratio (γ 1 0 * y + γ 1 1 * x) (γ 0 0 * y + γ 0 1 * x) := by
  obtain ⟨c, hc, hy, hx⟩ := exists_eq_mul_ratio h
  rw [smul_eq_ratio, ← ratio_mul hc]
  congr 1
  · linear_combination -γ 1 0 * hy - γ 1 1 * hx
  · linear_combination -γ 0 0 * hy - γ 0 1 * hx

theorem exists_val_sub (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), val D (sub γ D q) s = c ^ D * val D q (γ • s) := by
  obtain ⟨c, hc, hx, hy⟩ := exists_eq_mul_ratio (apply_ne_zero_or γ (px_ne_zero_or_py_ne_zero s)).symm
  rw [← smul_eq_ratio] at hx hy
  refine ⟨c, hc, fun D q => ?_⟩
  rw [val, form_sub_apply, val, ← form_scale, ← hx, ← hy]
  rfl

theorem exists_sub_lin (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ sub γ 1 (lin (γ • b)) = C c * lin b := by
  obtain ⟨c, -, hc⟩ := exists_val_sub γ b
  obtain ⟨e, he⟩ := eq_C_mul_lin (natDegree_sub_le γ 1 (lin (γ • b))) (by rw [hc, val_lin, mul_zero])
  refine ⟨e, ?_, he⟩
  rintro rfl
  rw [C_0, zero_mul, sub_eq_zero γ (natDegree_lin_le _)] at he
  exact lin_ne_zero _ he

theorem ordAt_le_ordAt_sub (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    ordAt (γ • b) D q ≤ ordAt b D (sub γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (le_ordAt_iff hq h₀).mp (le_refl (ordAt (γ • b) D q))
  obtain ⟨c, -, hc⟩ := exists_sub_lin γ b
  generalize ordAt (γ • b) D q = m at hD hqr
  rw [le_ordAt_iff (natDegree_sub_le γ D q) ((sub_eq_zero γ hq).not.mpr h₀)]
  refine ⟨E, C (c ^ m) * sub γ E r, hD, (natDegree_C_mul_le _ _).trans (natDegree_sub_le γ E r), ?_⟩
  rw [hqr, hD, sub_mul γ (natDegree_pow_le_of_linear (natDegree_lin_le _) m) hr, sub_pow γ (natDegree_lin_le _), hc,
    C_pow]
  ring

theorem ordAt_sub (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    ordAt b D (sub γ D q) = ordAt (γ • b) D q := by
  refine le_antisymm ?_ (ordAt_le_ordAt_sub γ b hq h₀)
  have h := ordAt_le_ordAt_sub γ⁻¹ (γ • b) (natDegree_sub_le γ D q) ((sub_eq_zero γ hq).not.mpr h₀)
  rwa [inv_smul_smul, sub_inv γ hq] at h

theorem val_sub_ne_zero_or {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (lineDegree₂ f g) (sub γ (lineDegree₂ f g) f) s ≠ 0 ∨ val (lineDegree₂ f g) (sub γ (lineDegree₂ f g) g) s ≠ 0 := by
  obtain ⟨c, hc, hval⟩ := exists_val_sub γ s
  rw [hval, hval]
  exact (val_ne_zero_or h (γ • s)).imp (mul_ne_zero (pow_ne_zero _ hc)) (mul_ne_zero (pow_ne_zero _ hc))

theorem lineDegree_mobius_subst {f g : k[X]} (h : IsCoprime f g) :
    lineDegree₂ (sub γ (lineDegree₂ f g) f) (sub γ (lineDegree₂ f g) g) = lineDegree₂ f g :=
  lineDegree_eq_of_val_infty_ne_zero (natDegree_sub_le _ _ _) (natDegree_sub_le _ _ _) (val_sub_ne_zero_or γ h _)

theorem isCoprime_sub {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (sub γ (lineDegree₂ f g) f) (sub γ (lineDegree₂ f g) g) := by
  obtain ⟨u, v, huv⟩ := id h
  obtain ⟨c, hc, hlin⟩ := exists_sub_lin γ (γ⁻¹ • OnePoint.infty)
  rw [smul_inv_smul] at hlin
  set s : OnePoint k := γ⁻¹ • OnePoint.infty
  set n := lineDegree₂ u v + lineDegree₂ f g
  have bezout : sub γ (lineDegree₂ u v) u * sub γ (lineDegree₂ f g) f + sub γ (lineDegree₂ u v) v * sub γ (lineDegree₂ f g) g =
      (C c * lin s) ^ n := by
    rw [← sub_mul γ (natDegree_le_lineDegree_left u v) (natDegree_le_lineDegree_left f g),
      ← sub_mul γ (natDegree_le_lineDegree_right u v) (natDegree_le_lineDegree_right f g), ← hlin,
      ← sub_pow γ (natDegree_lin_le _), sub, sub, ← form_add, huv]
    simp [sub, lin, n]
  have cop : ∀ q : k[X], val (lineDegree₂ f g) (sub γ (lineDegree₂ f g) q) s ≠ 0 →
      IsCoprime ((C c * lin s) ^ n) (sub γ (lineDegree₂ f g) q) := fun q hq =>
    ((isCoprime_mul_unit_left_left (isUnit_C.mpr hc.isUnit) _ _).mpr
      (isCoprime_lin (natDegree_sub_le _ _ _) hq)).pow_left
  refine IsRelPrime.isCoprime fun z hf hg => ?_
  have hz : z ∣ (C c * lin s) ^ n := bezout ▸ dvd_add (hf.mul_left _) (hg.mul_left _)
  rcases val_sub_ne_zero_or γ h s with hs | hs
  · exact (cop f hs).isUnit_of_dvd' hz hf
  · exact (cop g hs).isUnit_of_dvd' hz hg

omit [DecidableEq k] in
theorem natDegree_lineVanishingForm_le (l : OnePoint k) (f g : k[X]) : (lineVanishingForm l f g).natDegree ≤ lineDegree₂ f g := by
  cases l with
  | infty => exact natDegree_le_lineDegree_left f g
  | coe v =>
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_le_lineDegree_right f g) ((natDegree_C_mul_le _ _).trans (natDegree_le_lineDegree_left f g)))

theorem contact_sub (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    contact a b l (sub γ (lineDegree₂ f g) f) (sub γ (lineDegree₂ f g) g) = contact a (γ • b) l f g := by
  rw [contact, contact, lineDegree_mobius_subst γ h, lineVanishingForm_sub]
  by_cases h₀ : lineVanishingForm l f g = 0
  · simp [sub_zero, h₀]
  · simp [sub_eq_zero γ (natDegree_lineVanishingForm_le l f g), h₀, ordAt_sub γ b (natDegree_lineVanishingForm_le l f g) h₀]

theorem lineVal_sub {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    lineVal (sub γ (lineDegree₂ f g) f) (sub γ (lineDegree₂ f g) g) s = lineVal f g (γ • s) := by
  obtain ⟨c, hc, hval⟩ := exists_val_sub γ s
  rw [lineVal_eq, lineVal_eq, lineDegree_mobius_subst γ h, hval, hval, ratio_mul (pow_ne_zero _ hc)]

omit [DecidableEq k] in
theorem val_comb (D : ℕ) (a b : k) (f g : k[X]) (s : OnePoint k) :
    val D (C a * g + C b * f) s = a * val D g s + b * val D f s := by
  simp only [val, form_add, form_C_mul, Algebra.algebraMap_self_apply]

omit [DecidableEq k] in
theorem natDegree_comb_le (a b : k) (f g : k[X]) : (C a * g + C b * f).natDegree ≤ lineDegree₂ f g :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (natDegree_le_lineDegree_right f g))
    ((natDegree_C_mul_le _ _).trans (natDegree_le_lineDegree_left f g))

omit [DecidableEq k] in
theorem lineDegree_linear_combination {f g : k[X]} (h : IsCoprime f g) :
    lineDegree₂ (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = lineDegree₂ f g := by
  refine lineDegree_eq_of_val_infty_ne_zero (natDegree_comb_le _ _ f g) (natDegree_comb_le _ _ f g) ?_
  rw [val_comb, val_comb]
  exact (apply_ne_zero_or γ (val_ne_zero_or h _).symm).symm

omit [DecidableEq k] in
theorem isCoprime_fibre {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) := by
  obtain ⟨u, v, huv⟩ := h
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  obtain ⟨e, he⟩ := hd.isUnit.exists_right_inv
  have he' : (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0)) * C e = (1 : k[X]) := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, he, C_1]
  exact ⟨C e * (C (γ 0 0) * u - C (γ 0 1) * v), C e * (C (γ 1 1) * v - C (γ 1 0) * u),
    by linear_combination huv + (u * f + v * g) * he'⟩

theorem exists_lineVanishingForm_fibre (l : OnePoint k) (f g : k[X]) : ∃ c : k, c ≠ 0 ∧
    lineVanishingForm (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = C c * lineVanishingForm l f g := by
  obtain ⟨c, hc, hlin⟩ := exists_sub_lin γ l
  refine ⟨c, hc, ?_⟩
  have h := form_sub_apply γ 1 (lin (γ • l)) g f
  rw [hlin, form_C_mul, algebraMap_eq] at h
  rw [lineVanishingForm_eq_form, lineVanishingForm_eq_form, h]

theorem contact_fibre (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    contact a b (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = contact a b l f g := by
  obtain ⟨c, hc, hl⟩ := exists_lineVanishingForm_fibre γ l f g
  by_cases h₀ : lineVanishingForm l f g = 0 <;> simp [contact, lineDegree_linear_combination γ h, hl, ordAt_C_mul b _ hc, hc, h₀]

theorem lineVal_fibre {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    lineVal (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • lineVal f g s := by
  rw [lineVal_eq, lineVal_eq, lineDegree_linear_combination γ h, val_comb, val_comb, smul_ratio γ (val_ne_zero_or h s)]

end AbcFoundations.JetTheory.BinaryForms
