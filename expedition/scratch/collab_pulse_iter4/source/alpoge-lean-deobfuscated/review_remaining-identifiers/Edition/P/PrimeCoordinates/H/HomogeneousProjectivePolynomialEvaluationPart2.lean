/- Reading edition
Develops homogeneous polynomial evaluation on the projective line, characterizes vanishing
orders by factorization and proves that coprime pairs never vanish simultaneously at their
common degree.
-/

module
public import P.PrimeCoordinates.P.PolynomialPairVanishingScores

@[expose] public section

open Polynomial
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FunctionEstimates

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def tripleForm (D : ℕ) (q : k[X]) (x y : A) : A := MvPolynomial.aeval ![x, y] (q.homogenize D)

theorem tripleForm_eq_sum (D : ℕ) (q : k[X]) (x y : A) :
    tripleForm D q x y = ∑ i ∈ Finset.range (D + 1), algebraMap k A (q.coeff i) * x ^ i * y ^ (D - i) := by
  simp only [tripleForm, homogenize, map_sum, MvPolynomial.aeval_monomial,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_two, mul_assoc]

theorem linear_form_add (D : ℕ) (p q : k[X]) (x y : A) : tripleForm D (p + q) x y = tripleForm D p x y + tripleForm D q x y := by
  simp [tripleForm, homogenize_add]

theorem triple_form_sub (D : ℕ) (p q : k[X]) (x y : A) : tripleForm D (p - q) x y = tripleForm D p x y - tripleForm D q x y := by
  simp [tripleForm, homogenize_sub]

theorem triple_form_const_mul (D : ℕ) (c : k) (q : k[X]) (x y : A) :
    tripleForm D (C c * q) x y = algebraMap k A c * tripleForm D q x y := by simp [tripleForm, homogenize_C_mul]

theorem direct_sum_transpose_mul_form {ι : Type} (s : Finset ι) (D : ℕ) (q : ι → k[X]) (x y : A) :
    tripleForm D (∑ i ∈ s, q i) x y = ∑ i ∈ s, tripleForm D (q i) x y := by simp [tripleForm, homogenize_finsetSum]

theorem triple_form_one (D : ℕ) (x y : A) : tripleForm D (1 : k[X]) x y = y ^ D := by simp [tripleForm, homogenize_one]

theorem triple_form_mul {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) (x y : A) :
    tripleForm (D + E) (p * q) x y = tripleForm D p x y * tripleForm E q x y := by
  rw [tripleForm, homogenize_mul _ _ hp hq, map_mul]; rfl

theorem nat_degree_linear_pow_le {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : (L ^ n).natDegree ≤ n :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left n hL)

theorem triple_form_linear_pow {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    tripleForm n (L ^ n) x y = tripleForm 1 L x y ^ n := by
  induction n with
  | zero => simp [triple_form_one]
  | succ n ih => rw [pow_succ, triple_form_mul (nat_degree_linear_pow_le hL n) hL, ih, pow_succ]

theorem triple_form_linear (a b : k) (x y : A) :
    tripleForm 1 (C a * X + C b) x y = algebraMap k A a * x + algebraMap k A b * y := by
  simp [tripleForm_eq_sum, Finset.sum_range_succ, coeff_C, coeff_X]
  ring

theorem triple_form_scale (D : ℕ) (q : k[X]) (c x y : A) : tripleForm D q (c * x) (c * y) = c ^ D * tripleForm D q x y := by
  rw [tripleForm_eq_sum, tripleForm_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_pow, mul_pow, ← pow_mul_pow_sub c (Finset.mem_range_succ_iff.mp hi)]
  ring

theorem triple_form_X_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : tripleForm D q X 1 = q :=
  aeval_homogenize_X_one q hq

theorem triple_form_eval_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : tripleForm D q v 1 = q.eval v := by
  rw [tripleForm, aeval_homogenize_of_eq_one hq _ (by simp)]; simp

theorem triple_form_one_zero (D : ℕ) (q : k[X]) : tripleForm D q (1 : k) 0 = q.coeff D := by
  rw [tripleForm_eq_sum, Finset.sum_eq_single D] <;> simp +contextual [Nat.sub_eq_zero_iff_le]
  exact fun _ _ _ => .inr (by omega)

theorem nat_degree_triple_form_linear_le (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) :
    (tripleForm D q L L').natDegree ≤ D := by
  rw [tripleForm_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [Polynomial.algebraMap_eq, mul_assoc]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  exact (add_le_add (nat_degree_linear_pow_le hL i) (nat_degree_linear_pow_le hL' _)).trans
    (Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hi)).le

theorem triple_form_comp_linear (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) (x y : A) :
    tripleForm D (tripleForm D q L L') x y = tripleForm D q (tripleForm 1 L x y) (tripleForm 1 L' x y) := by
  rw [tripleForm_eq_sum D q L L', direct_sum_transpose_mul_form, tripleForm_eq_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hm := triple_form_mul (nat_degree_linear_pow_le hL i) (nat_degree_linear_pow_le hL' (D - i)) x y
  rw [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hi)] at hm
  rw [Polynomial.algebraMap_eq, mul_assoc, triple_form_const_mul, hm, triple_form_linear_pow hL, triple_form_linear_pow hL', mul_assoc]

def projectiveNumerator (s : OnePoint k) : k := s.elim 1 id
def projectiveDenominator (s : OnePoint k) : k := s.elim 0 fun _ => 1
def val (D : ℕ) (q : k[X]) (s : OnePoint k) : k := tripleForm D q (projectiveNumerator s) (projectiveDenominator s)
def ratio_scalar_descends (s : OnePoint k) : k[X] := s.elim 1 fun v => X - C v

theorem nat_degree_left_le_pair_degree2 (f g : k[X]) : f.natDegree ≤ pairDegree f g := le_max_left _ _

theorem nat_degree_right_le_pair_degree2 (f g : k[X]) : g.natDegree ≤ pairDegree f g := le_max_right _ _

theorem val_infty (D : ℕ) (q : k[X]) : val D q OnePoint.infty = q.coeff D := triple_form_one_zero D q

theorem val_coe {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : val D q v = q.eval v := triple_form_eval_one hq v

theorem natDegree_linear_le_one (s : OnePoint k) : (ratio_scalar_descends s).natDegree ≤ 1 := by
  cases s with | infty => simp [ratio_scalar_descends] | coe v => exact natDegree_X_sub_C_le (r := v)

theorem point_polynomial_ne_zero (s : OnePoint k) : ratio_scalar_descends s ≠ 0 := by
  cases s with | infty => exact one_ne_zero | coe v => exact X_sub_C_ne_zero v

theorem val_point_linear_self (s : OnePoint k) : val 1 (ratio_scalar_descends s) s = 0 := by
  cases s with
  | infty => rw [val_infty]; simp [ratio_scalar_descends, coeff_one]
  | coe v => rw [val_coe (natDegree_linear_le_one _)]; simp [ratio_scalar_descends]

theorem eq_const_mul_point_linear_of_val_zero {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : val 1 L s = 0) :
    ∃ c : k, L = C c * ratio_scalar_descends s := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, L = C a * X + C b := ⟨_, _, eq_X_add_C_of_natDegree_le_one hL⟩
  cases s with
  | infty =>
    exact ⟨b, by simp_all [val_infty, ratio_scalar_descends]⟩
  | coe v =>
    rw [val_coe hL] at h; simp at h
    refine ⟨a, ?_⟩
    rw [show b = -(a * v) by linear_combination h]
    simp [ratio_scalar_descends]
    ring

theorem coprime_point_linear_of_val_ne_zero {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : val D q s ≠ 0) :
    IsCoprime (ratio_scalar_descends s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [val_coe hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)

theorem target_polynomial_eq_triple_form (l : OnePoint k) (f g : k[X]) : targetPolynomial l f g = tripleForm 1 (ratio_scalar_descends l) g f := by
  cases l with
  | infty => show f = tripleForm 1 (1 : k[X]) g f; rw [triple_form_one, pow_one]
  | coe v =>
    rw [show ratio_scalar_descends (v : OnePoint k) = C 1 * X + C (-v) by simp [ratio_scalar_descends, sub_eq_add_neg], triple_form_linear]
    show g - C v * f = _; simp [Polynomial.algebraMap_eq]; ring

theorem projective_pair_eval_eq_ratio (f g : k[X]) (s : OnePoint k) :
    projectivePairEval f g s = projectiveRatio (val (pairDegree f g) f s) (val (pairDegree f g) g s) := by
  cases s with
  | infty => rw [val_infty, val_infty]; rfl
  | coe v => rw [val_coe (nat_degree_left_le_pair_degree2 f g), val_coe (nat_degree_right_le_pair_degree2 f g)]; rfl

theorem le_vanishing_order_iff_factorization {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    m ≤ projectiveVanishingOrder b D q ↔ ∃ (E : ℕ) (r : k[X]), D = m + E ∧ r.natDegree ≤ E ∧ q = ratio_scalar_descends b ^ m * r := by
  cases b with
  | infty =>
    show m ≤ D - q.natDegree ↔ ∃ E r, D = m + E ∧ r.natDegree ≤ E ∧ q = 1 ^ m * r
    simp only [one_pow, one_mul]
    exact ⟨fun h => ⟨D - m, q, by omega, by omega, rfl⟩, by rintro ⟨E, r, rfl, hr, rfl⟩; omega⟩
  | coe v =>
    show m ≤ rootMultiplicity v q ↔ ∃ E r, D = m + E ∧ r.natDegree ≤ E ∧ q = (X - C v) ^ m * r
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr0 : r ≠ 0 := by rintro rfl; simp at h₀
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero v)) hr0, natDegree_pow, natDegree_X_sub_C] at hq
      exact ⟨D - m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, hr⟩; exact ⟨r, hr⟩

theorem vanishing_order_const_mul (b : OnePoint k) (D : ℕ) {c : k} (hc : c ≠ 0) (q : k[X]) :
    projectiveVanishingOrder b D (C c * q) = projectiveVanishingOrder b D q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  cases b with
  | infty => show D - (C c * q).natDegree = D - q.natDegree; rw [natDegree_C_mul hc]
  | coe v =>
    show rootMultiplicity v (C c * q) = rootMultiplicity v q
    rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hq), rootMultiplicity_C, zero_add]

private theorem false_of_coprime_top_coeffs_zero_left {f g : k[X]} (h : IsCoprime f g)
    (e : max f.natDegree g.natDegree = f.natDegree) (hf : f.coeff (pairDegree f g) = 0)
    (hg : g.coeff (pairDegree f g) = 0) : False := by
  obtain rfl : f = 0 := leadingCoeff_eq_zero.mp (by rw [leadingCoeff, ← e]; exact hf)
  have hgd : g.natDegree = 0 := by simpa using e
  obtain rfl : g = 0 := by rw [eq_C_of_natDegree_eq_zero hgd]; simpa [pairDegree, hgd] using hg
  exact not_isUnit_zero (isCoprime_zero_left.mp h)

theorem val_ne_zero_or_of_coprime {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (pairDegree f g) f s ≠ 0 ∨ val (pairDegree f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [val_infty, val_infty]
    by_contra! hc
    rcases max_choice f.natDegree g.natDegree with e | e
    · exact false_of_coprime_top_coeffs_zero_left h e hc.1 hc.2
    · have e' : pairDegree g f = pairDegree f g := max_comm _ _
      exact false_of_coprime_top_coeffs_zero_left h.symm ((max_comm _ _).trans e) (e' ▸ hc.2) (e' ▸ hc.1)
  | coe v =>
    rw [val_coe (nat_degree_left_le_pair_degree2 f g), val_coe (nat_degree_right_le_pair_degree2 f g)]
    by_contra! hc
    exact not_isUnit_X_sub_C v (h.isUnit_of_dvd' (dvd_iff_isRoot.mpr hc.1) (dvd_iff_isRoot.mpr hc.2))

theorem pair_degree_eq_of_val_infty_ne_zero {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0) : pairDegree f g = D := by
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h <;> rw [val_infty] at h <;> simp [pairDegree, le_natDegree_of_ne_zero h]

private theorem projective_ratio_zero_left (y : k) : projectiveRatio 0 y = OnePoint.infty := by simp [projectiveRatio]
private theorem projective_ratio_of_ne_zero {x : k} (hx : x ≠ 0) (y : k) : projectiveRatio x y = ((y / x : k) : OnePoint k) := by
  simp [projectiveRatio, hx]

theorem ratio_mul_left_cancel {c : k} (hc : c ≠ 0) (x y : k) : projectiveRatio (c * x) (c * y) = projectiveRatio x y := by
  by_cases hx : x = 0 <;> simp [projectiveRatio, hx, hc, mul_div_mul_left]

theorem exists_scale_projective_coordinates {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ y = c * projectiveNumerator (projectiveRatio x y) ∧ x = c * projectiveDenominator (projectiveRatio x y) := by
  by_cases hx : x = 0
  · subst hx
    rw [projective_ratio_zero_left]
    exact ⟨y, by simpa using h, (mul_one y).symm, (mul_zero y).symm⟩
  · rw [projective_ratio_of_ne_zero hx]; exact ⟨x, hx, (mul_div_cancel₀ y hx).symm, (mul_one x).symm⟩

end AuxiliaryTheory.PrimeCoordinates.FunctionEstimates
