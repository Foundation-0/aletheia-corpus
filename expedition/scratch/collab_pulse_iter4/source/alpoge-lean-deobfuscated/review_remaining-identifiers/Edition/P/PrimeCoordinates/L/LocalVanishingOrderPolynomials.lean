/- Reading edition
Defines local re-centring of polynomials at points of the projective line and vanishing to
a given order, proving algebraic closure properties, an order characterisation and
factorisation through a product of point factors.
-/

module
public import P.PrimeCoordinates.P.PolynomialPairVanishingScores

@[expose] public section

open Polynomial
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedSupport

variable {k : Type} [Field k] {ι : Type}

def localPolynomial (b : OnePoint k) (D : ℕ) (q : k[X]) : k[X] := b.elim (reflect D q) fun c => q.comp (X + C c)
def ratio_scalar_descends (b : OnePoint k) : k[X] := b.elim 1 fun c => X - C c
def localUnitPolynomial (b : OnePoint k) (e : ℕ) : k[X] := b.elim (X ^ e) fun _ => 1
def VanishesToOrder (b : OnePoint k) (D m : ℕ) (q : k[X]) : Prop := X ^ m ∣ localPolynomial b D q

theorem localPolynomial_infty (D : ℕ) (q : k[X]) : localPolynomial OnePoint.infty D q = reflect D q := rfl
theorem localPolynomial_coe (c : k) (D : ℕ) (q : k[X]) : localPolynomial (c : OnePoint k) D q = q.comp (X + C c) := rfl
theorem pointFactor_infty : ratio_scalar_descends (OnePoint.infty : OnePoint k) = 1 := rfl
theorem pointFactor_coe (c : k) : ratio_scalar_descends (c : OnePoint k) = X - C c := rfl

theorem localPolynomial_zero (b : OnePoint k) (D : ℕ) : localPolynomial b D (0 : k[X]) = 0 := by
  induction b using OnePoint.rec <;> simp only [localPolynomial_infty, localPolynomial_coe, reflect_zero, zero_comp]

theorem localPolynomial_sub (b : OnePoint k) (D : ℕ) (p q : k[X]) : localPolynomial b D (p - q) = localPolynomial b D p - localPolynomial b D q := by
  induction b using OnePoint.rec <;> simp only [localPolynomial_infty, localPolynomial_coe, reflect_sub, sub_comp]

theorem localPolynomial_C_mul (b : OnePoint k) (D : ℕ) (a : k) (q : k[X]) : localPolynomial b D (C a * q) = C a * localPolynomial b D q := by
  induction b using OnePoint.rec <;>
    simp only [localPolynomial_infty, localPolynomial_coe, reflect_C_mul, mul_comp, C_comp]

theorem localPolynomial_mul (b : OnePoint k) {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    localPolynomial b (D + E) (p * q) = localPolynomial b D p * localPolynomial b E q := by
  induction b using OnePoint.rec <;> simp only [localPolynomial_infty, localPolynomial_coe, reflect_mul p q hp hq, mul_comp]

theorem localPolynomial_one (b : OnePoint k) : localPolynomial b 0 (1 : k[X]) = 1 := by
  induction b using OnePoint.rec <;> simp only [localPolynomial_infty, localPolynomial_coe, reflect_one, pow_zero, one_comp]

theorem localPolynomial_pow_linear (b : OnePoint k) {p : k[X]} (hp : p.natDegree ≤ 1) (m : ℕ) :
    localPolynomial b m (p ^ m) = localPolynomial b 1 p ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, localPolynomial_one]
  | succ m ih =>
    rw [pow_succ, pow_succ, localPolynomial_mul b (natDegree_pow_le_of_le m hp |>.trans (by rw [mul_one])) hp, ih]

theorem pointFactor_monic (b : OnePoint k) : (ratio_scalar_descends b).Monic := by
  induction b using OnePoint.rec <;> [exact monic_one; exact monic_X_sub_C _]

theorem natDegree_pointFactor_le (b : OnePoint k) : (ratio_scalar_descends b).natDegree ≤ 1 := by
  induction b using OnePoint.rec <;>
    simp only [pointFactor_infty, pointFactor_coe, natDegree_one, natDegree_X_sub_C, zero_le_one, le_refl]

theorem natDegree_pointFactor_pow_le (b : OnePoint k) (m : ℕ) : (ratio_scalar_descends b ^ m).natDegree ≤ m := by
  simpa using natDegree_pow_le_of_le m (natDegree_pointFactor_le b)

theorem localPolynomial_pointFactor (b : OnePoint k) : localPolynomial b 1 (ratio_scalar_descends b) = X := by
  induction b using OnePoint.rec <;>
    simp only [pointFactor_infty, pointFactor_coe, localPolynomial_infty, localPolynomial_coe, reflect_one, pow_one, sub_comp, X_comp, C_comp,
      add_sub_cancel_right]

theorem natDegree_localUnitPolynomial_le (b : OnePoint k) (e : ℕ) : (localUnitPolynomial b e).natDegree ≤ e := by
  induction b using OnePoint.rec <;>
    [exact natDegree_X_pow_le e; exact (natDegree_one (R := k)).trans_le (Nat.zero_le e)]

theorem localPolynomial_localUnit_eq_one (b : OnePoint k) (e : ℕ) : localPolynomial b e (localUnitPolynomial b e) = 1 := by
  induction b using OnePoint.rec with
  | infty =>
    show reflect e (X ^ e) = 1
    rw [reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
  | coe c => exact one_comp

theorem coprime_X_localPointFactor_of_ne {b b' : OnePoint k} (h : b ≠ b') : IsCoprime X (localPolynomial b' 1 (ratio_scalar_descends b)) := by
  induction b using OnePoint.rec with
  | infty =>
    induction b' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe c' => rw [pointFactor_infty, localPolynomial_coe, one_comp]; exact isCoprime_one_right
  | coe c =>
    induction b' using OnePoint.rec with
    | infty =>
      have hX : reflect 1 (X : k[X]) = 1 := by
        rw [← pow_one (X : k[X]), reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
      rw [pointFactor_coe, localPolynomial_infty, reflect_sub, reflect_C, hX]
      exact ⟨C c, 1, by ring⟩
    | coe c' =>
      have hd : c' - c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      rw [pointFactor_coe, localPolynomial_coe, sub_comp, X_comp, C_comp]
      refine ⟨-C (c' - c)⁻¹, C (c' - c)⁻¹, ?_⟩
      have e : -C (c' - c)⁻¹ * X + C (c' - c)⁻¹ * (X + C c' - C c) = C ((c' - c)⁻¹ * (c' - c)) := by
        simp only [C_mul, C_sub]; ring
      rw [e, inv_mul_cancel₀ hd, C_1]

theorem vanishesToOrder_zero_order (b : OnePoint k) (D : ℕ) (q : k[X]) : VanishesToOrder b D 0 q := by
  rw [VanishesToOrder, pow_zero]; exact one_dvd _

theorem vanishesToOrder_zero (b : OnePoint k) (D m : ℕ) : VanishesToOrder b D m (0 : k[X]) := by
  rw [VanishesToOrder, localPolynomial_zero]; exact dvd_zero _

theorem VanishesToOrder.mono {b : OnePoint k} {D m m' : ℕ} {q : k[X]} (h : VanishesToOrder b D m q) (hm : m' ≤ m) :
    VanishesToOrder b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem VanishesToOrder.sub2 {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : VanishesToOrder b D m p) (hq : VanishesToOrder b D m q) :
    VanishesToOrder b D m (p - q) := by
  rw [VanishesToOrder, localPolynomial_sub]; exact dvd_sub hp hq

theorem VanishesToOrder.const_mul3 {b : OnePoint k} {D m : ℕ} {q : k[X]} (a : k) (hq : VanishesToOrder b D m q) : VanishesToOrder b D m (C a * q) := by
  rw [VanishesToOrder, localPolynomial_C_mul]; exact hq.mul_left _

theorem VanishesToOrder.mul {b : OnePoint k} {D E m m' : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : VanishesToOrder b D m p) (hq : VanishesToOrder b E m' q) : VanishesToOrder b (D + E) (m + m') (p * q) := by
  rw [VanishesToOrder, localPolynomial_mul b dp dq, pow_add]; exact mul_dvd_mul hp hq

theorem vanishesToOrder_pointFactor_pow (b : OnePoint k) (m : ℕ) : VanishesToOrder b m m (ratio_scalar_descends b ^ m) := by
  rw [VanishesToOrder, localPolynomial_pow_linear b (natDegree_pointFactor_le b), localPolynomial_pointFactor]

private theorem vanishingOrder_infty_eq (D : ℕ) (q : k[X]) : projectiveVanishingOrder OnePoint.infty D q = D - q.natDegree := rfl
private theorem vanishingOrder_coe_eq_rootMultiplicity (c : k) (D : ℕ) (q : k[X]) : projectiveVanishingOrder (c : OnePoint k) D q = rootMultiplicity c q := rfl
private theorem comp_dvd_comp_of_dvd {p q : k[X]} (r : k[X]) (h : p ∣ q) : p.comp r ∣ q.comp r := by
  obtain ⟨s, rfl⟩ := h; exact ⟨s.comp r, mul_comp p s r⟩

theorem vanishes_iff_le_order_of_ne_zero {b : OnePoint k} {D m : ℕ} {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) :
    VanishesToOrder b D m q ↔ m ≤ projectiveVanishingOrder b D q := by
  induction b using OnePoint.rec with
  | infty =>
    rw [VanishesToOrder, localPolynomial_infty, vanishingOrder_infty_eq, X_pow_dvd_iff]
    constructor
    · intro H
      by_contra hlt
      have h1 := H (D - q.natDegree) (by omega)
      rw [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hq] at h1
      exact h0 (leadingCoeff_eq_zero.1 h1)
    · intro H d hd
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    rw [VanishesToOrder, localPolynomial_coe, vanishingOrder_coe_eq_rootMultiplicity, le_rootMultiplicity_iff h0]
    constructor
    · intro H
      have h1 := comp_dvd_comp_of_dvd (X - C c) H
      simpa [comp_assoc, X_pow_comp] using h1
    · intro H
      have h1 := comp_dvd_comp_of_dvd (X + C c) H
      simpa [pow_comp] using h1

theorem vanishes_iff_zero_or_le_order {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) :
    VanishesToOrder b D m q ↔ q = 0 ∨ m ≤ projectiveVanishingOrder b D q := by
  by_cases h0 : q = 0
  · subst h0; simp only [true_or, iff_true]; exact vanishesToOrder_zero b D m
  · simp only [h0, false_or]; exact vanishes_iff_le_order_of_ne_zero h0 hq

theorem projectiveVanishingOrder_mul (b : OnePoint k) {D E : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : projectiveVanishingOrder b (D + E) (p * q) = projectiveVanishingOrder b D p + projectiveVanishingOrder b E q := by
  induction b using OnePoint.rec <;>
    simp only [vanishingOrder_infty_eq, vanishingOrder_coe_eq_rootMultiplicity, natDegree_mul hp hq, rootMultiplicity_mul (mul_ne_zero hp hq)]
  omega

theorem VanishesToOrder.exists_const_sub_raise_order {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : VanishesToOrder b D m p) (hq : VanishesToOrder b D m q)
    (hp' : ¬ VanishesToOrder b D (m + 1) p) : ∃ a : k, VanishesToOrder b D (m + 1) (q - C a * p) := by
  obtain ⟨p', hPFactor⟩ := hp
  obtain ⟨q', eq⟩ := hq
  have h0 : p'.coeff 0 ≠ 0 := fun h => hp' (by rw [VanishesToOrder, hPFactor, pow_succ]; exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q'.coeff 0 / p'.coeff 0, ?_⟩
  have hx : X ∣ q' - C (q'.coeff 0 / p'.coeff 0) * p' := by
    rw [X_dvd_iff, coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h0, sub_self]
  rw [VanishesToOrder, localPolynomial_sub, localPolynomial_C_mul, hPFactor, eq, pow_succ,
    show X ^ m * q' - C (q'.coeff 0 / p'.coeff 0) * (X ^ m * p') =
      X ^ m * (q' - C (q'.coeff 0 / p'.coeff 0) * p') by ring]
  exact mul_dvd_mul_left _ hx

theorem VanishesToOrder.exists_pointFactor_quotient {b : OnePoint k} {D m : ℕ} {q : k[X]} (h : VanishesToOrder b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = ratio_scalar_descends b ^ m * r := by
  have hm := (vanishes_iff_le_order_of_ne_zero h0 hq).1 h
  induction b using OnePoint.rec with
  | infty =>
    rw [vanishingOrder_infty_eq] at hm
    exact ⟨D - m, q, by omega, by omega, by rw [pointFactor_infty, one_pow, one_mul]⟩
  | coe c =>
    rw [vanishingOrder_coe_eq_rootMultiplicity, le_rootMultiplicity_iff h0] at hm
    obtain ⟨r, rfl⟩ := hm
    have hr : r ≠ 0 := right_ne_zero_of_mul h0
    have hd := natDegree_mul (pow_ne_zero m (X_sub_C_ne_zero c)) hr
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hd
    exact ⟨D - m, r, by omega, by omega, by rw [pointFactor_coe]⟩

theorem VanishesToOrder.cancel_pointFactor_pow_of_ne {b b' : OnePoint k} (hb : b ≠ b') {m e m' : ℕ} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : VanishesToOrder b' (m + e) m' (ratio_scalar_descends b ^ m * r)) : VanishesToOrder b' e m' r := by
  rw [VanishesToOrder, localPolynomial_mul b' (natDegree_pointFactor_pow_le b m) hr, localPolynomial_pow_linear b' (natDegree_pointFactor_le b)] at h
  exact ((coprime_X_localPointFactor_of_ne hb).pow).dvd_of_dvd_mul_left h

def vanishingProduct (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] := ∏ v ∈ N, ratio_scalar_descends (b v) ^ m v

theorem vanishingProduct_ne_zero (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : vanishingProduct m N b ≠ 0 := by
  exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (pointFactor_monic (b v)).ne_zero

theorem natDegree_vanishingProduct_le (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    (vanishingProduct m N b).natDegree ≤ ∑ v ∈ N, m v := by
  exact le_trans (natDegree_prod_le N _) (Finset.sum_le_sum fun v _ => natDegree_pointFactor_pow_le (b v) (m v))

theorem vanishingProduct_double_eq (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    vanishingProduct (fun v => 2 * n v) N b = finiteVanishingProduct n N b := by
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => exact one_pow _
  | coe c => rfl

theorem vanishesToOrder_vanishingProduct (m : ι → ℕ) {N : Finset ι} (b : ι → OnePoint k) {v : ι} (hWitness : v ∈ N) :
    VanishesToOrder (b v) (∑ w ∈ N, m w) (m v) (vanishingProduct m N b) := by
  classical
  have h := VanishesToOrder.mul (natDegree_pointFactor_pow_le (b v) (m v)) (natDegree_vanishingProduct_le m (N.erase v) b) (vanishesToOrder_pointFactor_pow (b v) (m v))
    (vanishesToOrder_zero_order (b v) _ (vanishingProduct m (N.erase v) b))
  rwa [add_zero, Finset.add_sum_erase N m hWitness, vanishingProduct, Finset.mul_prod_erase N (fun w => ratio_scalar_descends (b w) ^ m w) hWitness] at h

theorem exists_vanishingProduct_quotient (m : ι → ℕ) (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D : ℕ}
    {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) (h : ∀ v ∈ N, VanishesToOrder (b v) D (m v) q) :
    ∃ (e : ℕ) (r : k[X]), D = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧ q = vanishingProduct m N b * r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [vanishingProduct]⟩
  | insert a s ha ih =>
    obtain ⟨e1, r1, hD, hr1, rfl⟩ := (h a (Finset.mem_insert_self a s)).exists_pointFactor_quotient h0 hq
    have hb' : Set.InjOn b s := hb.mono (by simp)
    have h1 : ∀ w ∈ s, VanishesToOrder (b w) e1 (m w) r1 := fun w hw => by
      have hBaNeBw : b a ≠ b w := fun e => ha (by
        rw [hb (by simp) (by simp [hw]) e]; exact hw)
      have := h w (Finset.mem_insert_of_mem hw)
      rw [hD] at this
      exact VanishesToOrder.cancel_pointFactor_pow_of_ne hBaNeBw hr1 this
    obtain ⟨e, r, he, hr, rfl⟩ := ih hb' (right_ne_zero_of_mul h0) hr1 h1
    refine ⟨e, r, by rw [Finset.sum_insert ha]; omega, hr, ?_⟩
    simp only [vanishingProduct, Finset.prod_insert ha, mul_assoc]

end AuxiliaryTheory.PrimeCoordinates.WeightedSupport
