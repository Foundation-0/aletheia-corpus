module

public import AbcConjecture.Foundations.JetTheory.RankTwo.Defs

@[expose] public section

open Polynomial
noncomputable section
namespace AbcFoundations.JetTheory.BinaryForms

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def form (D : ℕ) (q : k[X]) (x y : A) : A := MvPolynomial.aeval ![x, y] (q.homogenize D)

theorem form_eq_sum (D : ℕ) (q : k[X]) (x y : A) :
    form D q x y = ∑ i ∈ Finset.range (D + 1), algebraMap k A (q.coeff i) * x ^ i * y ^ (D - i) := by
  rw [form, homogenize, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]

theorem form_add (D : ℕ) (p q : k[X]) (x y : A) : form D (p + q) x y = form D p x y + form D q x y := by
  simp [form]

theorem form_sub (D : ℕ) (p q : k[X]) (x y : A) : form D (p - q) x y = form D p x y - form D q x y := by
  simp [form]

theorem form_C_mul (D : ℕ) (c : k) (q : k[X]) (x y : A) :
    form D (C c * q) x y = algebraMap k A c * form D q x y := by
  simp [form]

theorem form_sum {ι : Type} (s : Finset ι) (D : ℕ) (q : ι → k[X]) (x y : A) :
    form D (∑ i ∈ s, q i) x y = ∑ i ∈ s, form D (q i) x y := by
  simp [form, homogenize_finsetSum]

theorem form_one (D : ℕ) (x y : A) : form D (1 : k[X]) x y = y ^ D := by
  simp [form]

theorem form_mul {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) (x y : A) :
    form (D + E) (p * q) x y = form D p x y * form E q x y := by
  simp [form, homogenize_mul p q hp hq]

theorem natDegree_pow_le_of_linear {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : (L ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n hL

theorem form_pow {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    form n (L ^ n) x y = form 1 L x y ^ n := by
  induction n with
  | zero => simp [form_one]
  | succ n ih => rw [pow_succ, form_mul (natDegree_pow_le_of_linear hL n) hL, ih, pow_succ]

theorem form_linear (a b : k) (x y : A) :
    form 1 (C a * X + C b) x y = algebraMap k A a * x + algebraMap k A b * y := by
  simp [form]

theorem form_scale (D : ℕ) (q : k[X]) (c x y : A) : form D q (c * x) (c * y) = c ^ D * form D q x y := by
  rw [form_eq_sum, form_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left]
  ring

theorem form_X_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : form D q X 1 = q :=
  aeval_homogenize_X_one q hq

theorem form_finite {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : form D q v 1 = q.eval v := by
  rw [form, aeval_homogenize_of_eq_one hq _ (by simp)]
  simp

theorem form_infty (D : ℕ) (q : k[X]) : form D q (1 : k) 0 = q.coeff D := by
  rw [form_eq_sum, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro i hi
    have : D - i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
    simp [this]

theorem natDegree_form_le (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) :
    (form D q L L').natDegree ≤ D := by
  rw [form_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_assoc, algebraMap_eq]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have h₁ := natDegree_pow_le_of_linear hL i
  have h₂ := natDegree_pow_le_of_linear hL' (D - i)
  omega

theorem form_form (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) (x y : A) :
    form D (form D q L L') x y = form D q (form 1 L x y) (form 1 L' x y) := by
  rw [form_eq_sum D q L L', form_sum, form_eq_sum D q]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left, mul_assoc, algebraMap_eq, form_C_mul,
    form_mul (natDegree_pow_le_of_linear hL i) (natDegree_pow_le_of_linear hL' j), form_pow hL, form_pow hL',
    mul_assoc]

def px (s : OnePoint k) : k := s.elim 1 id
def py (s : OnePoint k) : k := s.elim 0 fun _ => 1
def val (D : ℕ) (q : k[X]) (s : OnePoint k) : k := form D q (px s) (py s)
def lin (s : OnePoint k) : k[X] := s.elim 1 fun v => X - C v

theorem natDegree_le_lineDegree_left (f g : k[X]) : f.natDegree ≤ lineDegree₂ f g := le_max_left _ _

theorem natDegree_le_lineDegree_right (f g : k[X]) : g.natDegree ≤ lineDegree₂ f g := le_max_right _ _

theorem val_infty (D : ℕ) (q : k[X]) : val D q OnePoint.infty = q.coeff D := form_infty D q

theorem val_coe {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : val D q v = q.eval v := form_finite hq v

theorem natDegree_lin_le (s : OnePoint k) : (lin s).natDegree ≤ 1 := by
  cases s <;> simp [lin]

theorem lin_ne_zero (s : OnePoint k) : lin s ≠ 0 := by
  cases s <;> simp [lin, X_sub_C_ne_zero]

theorem val_lin (s : OnePoint k) : val 1 (lin s) s = 0 := by
  cases s with
  | infty => simp [val_infty, lin, coeff_one]
  | coe v => rw [val_coe (natDegree_lin_le _)]; simp [lin]

theorem eq_C_mul_lin {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : val 1 L s = 0) :
    ∃ c : k, L = C c * lin s := by
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hL
  cases s with
  | infty => exact ⟨b, by simpa [val, form_linear, px, py, lin] using h⟩
  | coe v =>
    have hb : b = -(a * v) := by
      simp only [val, form_linear, px, py, OnePoint.elim_some, id, Algebra.algebraMap_self_apply] at h
      linear_combination h
    exact ⟨a, by simp [hb, lin, sub_eq_add_neg, mul_add]⟩

theorem isCoprime_lin {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : val D q s ≠ 0) :
    IsCoprime (lin s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [val_coe hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)

theorem lineVanishingForm_eq_form (l : OnePoint k) (f g : k[X]) : lineVanishingForm l f g = form 1 (lin l) g f := by
  cases l <;> simp [lineVanishingForm, lin, form]

theorem lineVal_eq (f g : k[X]) (s : OnePoint k) :
    lineVal f g s = ratio (val (lineDegree₂ f g) f s) (val (lineDegree₂ f g) g s) := by
  cases s with
  | infty => simp [lineVal, val_infty]
  | coe v => rw [val_coe (natDegree_le_lineDegree_left f g), val_coe (natDegree_le_lineDegree_right f g)]; rfl

theorem le_ordAt_iff {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    m ≤ ordAt b D q ↔ ∃ (E : ℕ) (r : k[X]), D = m + E ∧ r.natDegree ≤ E ∧ q = lin b ^ m * r := by
  cases b with
  | infty =>
    simp only [ordAt, lin, OnePoint.elim_infty, one_pow, one_mul]
    constructor
    · intro h
      exact ⟨D - m, q, by omega, by omega, rfl⟩
    · rintro ⟨E, r, rfl, hr, rfl⟩
      omega
  | coe v =>
    simp only [ordAt, lin, OnePoint.elim_some]
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr : r ≠ 0 := right_ne_zero_of_mul h₀
      rw [natDegree_mul (left_ne_zero_of_mul h₀) hr, natDegree_pow, natDegree_X_sub_C, mul_one] at hq
      exact ⟨D - m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, rfl⟩
      exact dvd_mul_right _ _

theorem ordAt_C_mul (b : OnePoint k) (D : ℕ) {c : k} (hc : c ≠ 0) (q : k[X]) :
    ordAt b D (C c * q) = ordAt b D q := by
  cases b with
  | infty => simp [ordAt, natDegree_C_mul hc]
  | coe v =>
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · simp [ordAt, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hq)]

theorem val_ne_zero_or {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (lineDegree₂ f g) f s ≠ 0 ∨ val (lineDegree₂ f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [val_infty, val_infty]
    by_contra hc
    push Not at hc
    have key : ∀ {p : k[X]} {D : ℕ}, p.natDegree ≤ D → p.coeff D = 0 → p = 0 ∨ p.natDegree < D :=
      fun {p D} hp h0 => hp.eq_or_lt.imp_left fun e => leadingCoeff_eq_zero.mp (by rw [leadingCoeff, e, h0])
    have hne := h.ne_zero_or_ne_zero
    rcases key (le_max_left _ _) hc.1 with hf | hf <;> rcases key (le_max_right _ _) hc.2 with hg | hg <;>
      simp_all [lineDegree₂]
    omega
  | coe v =>
    rw [val_coe (natDegree_le_lineDegree_left f g), val_coe (natDegree_le_lineDegree_right f g)]
    exact aeval_ne_zero_of_isCoprime h v

theorem lineDegree_eq_of_val_infty_ne_zero {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0) : lineDegree₂ f g = D := by
  rw [val_infty, val_infty] at h
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h
  · exact le_max_of_le_left (le_natDegree_of_ne_zero h)
  · exact le_max_of_le_right (le_natDegree_of_ne_zero h)

theorem ratio_mul {c : k} (hc : c ≠ 0) (x y : k) : ratio (c * x) (c * y) = ratio x y := by
  by_cases hx : x = 0 <;> simp [ratio, hc, hx, mul_div_mul_left _ _ hc]

theorem exists_eq_mul_ratio {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ y = c * px (ratio x y) ∧ x = c * py (ratio x y) := by
  by_cases hx : x = 0
  · exact ⟨y, h.resolve_left (not_not.mpr hx), by simp [ratio, hx, px], by simp [ratio, hx, py]⟩
  · exact ⟨x, hx, by simp [ratio, hx, px, mul_div_cancel₀], by simp [ratio, hx, py]⟩

end AbcFoundations.JetTheory.BinaryForms
