import PCurvature.ConjugateConnections.Basic
import Mathlib.Analysis.Polynomial.MahlerMeasure

noncomputable section
namespace PCurvatureTheory.Conjugate
open Polynomial Matrix Finset
open scoped PowerSeries Nat

structure Semi (R : Type*) [CommRing R] where
  fn : R → ℝ
  zero' : fn 0 = 0
  neg' : ∀ x, fn (-x) = fn x
  add' : ∀ x y, fn (x + y) ≤ fn x + fn y
  mul' : ∀ x y, fn (x * y) ≤ fn x * fn y
  one' : fn 1 ≤ 1

variable {R ι μ : Type*} [CommRing R] [Fintype μ] [DecidableEq μ] {r s δ : ℝ} {W d : ℕ}

namespace Semi

instance : FunLike (Semi R) R ℝ := ⟨fn, by rintro ⟨⟩ ⟨⟩ h; congr⟩

instance : RingSeminormClass (Semi R) R ℝ where
  map_zero := zero'
  map_neg_eq_map := neg'
  map_add_le_add := add'
  map_mul_le_mul := mul'

variable (p : Semi R) {x y : R} {f g : ι → R} {M M' : Matrix μ μ R}

theorem nonneg (x : R) : 0 ≤ p x := apply_nonneg p x
theorem one_le : p 1 ≤ 1 := p.one'
theorem add_le (hx : p x ≤ r) (hy : p y ≤ s) : p (x + y) ≤ r + s := (map_add_le_add p x y).trans (add_le_add hx hy)

theorem sub_le (hx : p x ≤ r) (hy : p y ≤ s) : p (x - y) ≤ r + s := by
  rw [sub_eq_add_neg]; exact p.add_le hx (by rwa [map_neg_eq_map])

theorem mul_le (hx : p x ≤ r) (hy : p y ≤ s) : p (x * y) ≤ r * s :=
  (map_mul_le_mul p x y).trans (mul_le_mul hx hy (p.nonneg y) ((p.nonneg x).trans hx))

theorem sum_le (t : Finset ι) (f : ι → R) : p (∑ i ∈ t, f i) ≤ ∑ i ∈ t, p (f i) :=
  le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) t f

theorem sum_le_card [Fintype ι] (h : ∀ i, p (f i) ≤ r) : p (∑ i, f i) ≤ Fintype.card ι * r :=
  (p.sum_le _ _).trans ((sum_le_sum fun i _ => h i).trans (by simp))

theorem prod_le (t : Finset ι) (h : ∀ i, p (f i) ≤ r) : p (∏ i ∈ t, f i) ≤ r ^ #t := by
  induction t using Finset.cons_induction with
  | empty => simpa using p.one_le
  | cons i t hi ih => rw [prod_cons, card_cons, pow_succ']; exact p.mul_le (h i) ih

theorem pow_le (h : p x ≤ r) (n : ℕ) : p (x ^ n) ≤ r ^ n := by simpa using p.prod_le (range n) fun _ => h

theorem prod_sub_le (t : Finset ι) (hr : 1 ≤ r) (hf : ∀ i, p (f i) ≤ r) (hg : ∀ i, p (g i) ≤ r) (h : ∀ i, p (f i - g i) ≤ δ) :
    p (∏ i ∈ t, f i - ∏ i ∈ t, g i) ≤ #t * r ^ #t * δ := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i t hi ih =>
    rw [prod_cons, prod_cons, card_cons, show ∀ a b c e : R, a * b - c * e = a * (b - e) + (a - c) * e by intros; ring]
    have := p.mul_le (h i) (p.prod_le t hg)
    refine (p.add_le (p.mul_le (hf i) ih) (this.trans (le_mul_of_one_le_right ((p.nonneg _).trans this) hr))).trans_eq ?_
    push_cast; ring

theorem units_smul (u : ℤˣ) (x : R) : p (u • x) = p x := by obtain rfl | rfl := Int.units_eq_one_or u <;> simp

theorem det_le (h : ∀ i j, p (M i j) ≤ r) : p M.det ≤ (Fintype.card μ)! * r ^ Fintype.card μ := by
  rw [det_apply, ← Fintype.card_perm]
  exact p.sum_le_card fun σ => (p.units_smul _ _).trans_le (p.prod_le _ fun i => h _ _)

theorem adjugate_le (hr : 1 ≤ r) (h : ∀ i j, p (M i j) ≤ r) (i j : μ) : p (M.adjugate i j) ≤ (Fintype.card μ)! * r ^ Fintype.card μ := by
  rw [adjugate_apply]
  refine p.det_le fun k l => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [p.one_le.trans hr, by rw [map_zero]; linarith, h _ _]

theorem det_sub_le (hr : 1 ≤ r) (hM : ∀ i j, p (M i j) ≤ r) (hM' : ∀ i j, p (M' i j) ≤ r) (h : ∀ i j, p (M i j - M' i j) ≤ δ) :
    p (M.det - M'.det) ≤ (Fintype.card μ)! * (Fintype.card μ * r ^ Fintype.card μ * δ) := by
  rw [det_apply, det_apply, ← sum_sub_distrib, ← Fintype.card_perm]
  refine p.sum_le_card fun σ => ?_
  rw [← smul_sub, p.units_smul]
  exact p.prod_sub_le _ hr (fun _ => hM _ _) (fun _ => hM' _ _) fun _ => h _ _

end Semi

def upTo (W : ℕ) : Semi ℂ⟦X⟧ where
  fn y := ∑ k ∈ range W, ‖PowerSeries.coeff k y‖
  zero' := by simp
  neg' := by simp
  add' y z := by rw [← sum_add_distrib]; exact sum_le_sum fun k _ => by rw [map_add]; exact norm_add_le _ _
  one' := by cases W <;> simp [sum_range_succ', PowerSeries.coeff_one]
  mul' y z := calc
    _ ≤ ∑ k ∈ range W, ∑ i ∈ range (k + 1), ‖PowerSeries.coeff i y‖ * ‖PowerSeries.coeff (k - i) z‖ := sum_le_sum fun k _ => by
      rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]; exact norm_sum_le_of_le _ fun _ _ => norm_mul_le _ _
    _ ≤ _ := by
      rw [sum_range_diag_flip W fun i j => ‖PowerSeries.coeff i y‖ * ‖PowerSeries.coeff j z‖, sum_mul_sum]
      exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) fun _ _ _ => by positivity

variable {y z : ℂ⟦X⟧} {f g : ℂ[X]}

theorem upTo_apply (W : ℕ) (y : ℂ⟦X⟧) : upTo W y = ∑ k ∈ range W, ‖PowerSeries.coeff k y‖ := rfl

theorem coeff_le_upTo (y : ℂ⟦X⟧) {k : ℕ} (h : k < W) : ‖PowerSeries.coeff k y‖ ≤ upTo W y :=
  single_le_sum (f := fun k => ‖PowerSeries.coeff k y‖) (fun _ _ => norm_nonneg _) (mem_range.2 h)

theorem upTo_le (h : ∀ k < W, ‖PowerSeries.coeff k y‖ ≤ r) : upTo W y ≤ W * r :=
  (sum_le_sum fun k hk => h k (mem_range.1 hk)).trans (by simp)

theorem upTo_mono (h : d ≤ W) (y : ℂ⟦X⟧) : upTo d y ≤ upTo W y := sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => norm_nonneg _
theorem Close.upTo_le (h : Close r W y z) : upTo W (y - z) ≤ W * r := Conjugate.upTo_le (by simpa [Close] using h)
theorem Close.of_upTo (h : upTo W (y - z) ≤ r) : Close r W y z := fun k hk => by simpa using (coeff_le_upTo _ hk).trans h

theorem upTo_derivative_le (W : ℕ) (y : ℂ⟦X⟧) : upTo W (PowerSeries.derivative y) ≤ W * upTo (W + 1) y := by
  rw [upTo_apply, upTo_apply, sum_range_succ', mul_add, mul_sum]
  refine le_add_of_le_of_nonneg (sum_le_sum fun k hk => ?_) (by positivity)
  rw [PowerSeries.coeff_derivative, norm_mul, mul_comm]
  gcongr
  exact_mod_cast mem_range.1 hk

theorem upTo_le_pow {C : ℝ} (h : ∀ n, ‖PowerSeries.coeff n y‖ ≤ C ^ n) (W : ℕ) : upTo W y ≤ (|C| + 2) ^ W := by
  induction W with
  | zero => simp [upTo_apply]
  | succ W ih =>
    have : C ^ W ≤ (|C| + 2) ^ W := (le_abs_self _).trans (by rw [abs_pow]; gcongr; simp)
    rw [upTo_apply, sum_range_succ, ← upTo_apply, pow_succ]
    linarith [h W, show 0 ≤ (|C| + 2) ^ W * |C| by positivity]

theorem Frames.sum_eq_upTo (h : f.natDegree < W) : (f.sum fun _ a => ‖a‖) = upTo W f := by
  simpa [upTo_apply] using f.sum_over_range' (f := fun _ a => ‖a‖) (by simp) W h

theorem Frames.upTo_le_sum (W : ℕ) (f : ℂ[X]) : upTo W f ≤ f.sum fun _ a => ‖a‖ :=
  (upTo_mono (by omega) _).trans (sum_eq_upTo (W := W + f.natDegree + 1) (by omega)).ge

open Frames in
def l1 : Semi ℂ[X] where
  fn f := f.sum fun _ a => ‖a‖
  zero' := by simp
  neg' := by simp [Polynomial.sum]
  add' f g := by rw [sum_eq_upTo (lt_add_one _), Polynomial.coe_add]; exact (upTo _).add_le (upTo_le_sum _ _) (upTo_le_sum _ _)
  mul' f g := by rw [sum_eq_upTo (lt_add_one _), Polynomial.coe_mul]; exact (upTo _).mul_le (upTo_le_sum _ _) (upTo_le_sum _ _)
  one' := by rw [sum_eq_upTo (lt_add_one _), Polynomial.coe_one]; exact (upTo _).one_le

theorem l1_eq_upTo (h : f.natDegree < W) : l1 f = upTo W f := Frames.sum_eq_upTo h
theorem l1_eq_sum (h : f.natDegree < W) : l1 f = ∑ k ∈ range W, ‖f.coeff k‖ := by simp [l1_eq_upTo h, upTo_apply]
theorem upTo_coe_le (W : ℕ) (f : ℂ[X]) : upTo W f ≤ l1 f := Frames.upTo_le_sum W f
theorem coeff_le_l1 (f : ℂ[X]) (k : ℕ) : ‖f.coeff k‖ ≤ l1 f := by simpa using (coeff_le_upTo _ (lt_add_one k)).trans (upTo_coe_le _ f)
theorem Size.of_l1 (hd : f.natDegree ≤ d) (h : l1 f ≤ r) : Size d r f := ⟨hd, fun k => (coeff_le_l1 f k).trans h⟩

theorem Size.l1_le (h : Size d r f) : l1 f ≤ (d + 1) * r := by
  rw [l1_eq_upTo (Nat.lt_add_one_of_le h.1)]; exact_mod_cast upTo_le fun k _ => by simpa using h.2 k

theorem exists_le_coeff (hd : f.natDegree ≤ d) (h : (d + 1) * r ≤ l1 f) : ∃ k, r ≤ ‖f.coeff k‖ := by
  rw [l1_eq_sum (Nat.lt_add_one_of_le hd)] at h
  exact (exists_le_of_sum_le (s := range (d + 1)) (f := fun _ => r) (by simp) (by simpa using h)).imp fun _ h => h.2

theorem l1_smul (c : ℂ) (f : ℂ[X]) : l1 (c • f) = ‖c‖ * l1 f := by
  rw [l1_eq_sum (Nat.lt_add_one_of_le (natDegree_smul_le c f)), l1_eq_sum (lt_add_one _)]; simp [mul_sum]

@[simp] theorem l1_monomial (k : ℕ) (c : ℂ) : l1 (monomial k c) = ‖c‖ := sum_monomial_index c (fun _ a => ‖a‖) norm_zero
@[simp] theorem l1_C (c : ℂ) : l1 (C c) = ‖c‖ := l1_monomial 0 c
theorem l1_pos (h : f ≠ 0) : 0 < l1 f := (norm_pos_iff.2 (leadingCoeff_ne_zero.2 h)).trans_le (coeff_le_l1 _ _)

theorem l1_derivative_le (hd : f.natDegree ≤ d) : l1 (derivative f) ≤ (d + 1) * l1 f := by
  rw [l1_eq_upTo (W := d + 1) (by have := natDegree_derivative_le f; omega), ← PowerSeries.derivative_coe]
  grw [upTo_derivative_le, upTo_coe_le]; simp

theorem norm_eval_le_l1 (hd : f.natDegree ≤ d) {x : ℂ} (hr : 1 ≤ r) (hx : ‖x‖ ≤ r) : ‖f.eval x‖ ≤ l1 f * r ^ d := by
  rw [eval_eq_sum_range' (Nat.lt_add_one_of_le hd), l1_eq_sum (Nat.lt_add_one_of_le hd), sum_mul]
  refine norm_sum_le_of_le _ fun k hk => ?_
  grw [norm_mul, norm_pow, hx, pow_le_pow_right₀ hr (mem_range_succ_iff.1 hk)]

theorem mahler_le_l1 (f : ℂ[X]) : f.mahlerMeasure ≤ l1 f := mahlerMeasure_le_sum_norm_coeff f

theorem l1_le_mahler (hd : f.natDegree ≤ d) : l1 f ≤ 2 ^ d * f.mahlerMeasure := by
  rw [l1_eq_sum (lt_add_one _)]
  refine (sum_le_sum fun k _ => norm_coeff_le_choose_mul_mahlerMeasure k f).trans ?_
  rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  exact mul_le_mul_of_nonneg_right (mod_cast Nat.pow_le_pow_right two_pos hd) (mahlerMeasure_nonneg _)

theorem gelfond (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ W) : l1 f * l1 g ≤ 2 ^ (d + W) * l1 (f * g) := by
  grw [← mahler_le_l1 (f * g), mahlerMeasure_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (l1_le_mahler hf) (l1_le_mahler hg) (l1.nonneg _) ((l1.nonneg _).trans (l1_le_mahler hf))

theorem exists_upTo_inv_le (q : ℂ[X]) : ∃ C ≥ (1 : ℝ), ∀ W, upTo W (q : ℂ⟦X⟧)⁻¹ ≤ C ^ W := by
  have := l1.nonneg q
  refine ⟨1 + ‖(q.coeff 0)⁻¹‖ * (l1 q + 1), le_add_of_nonneg_right (by positivity), fun W => ?_⟩
  induction W with
  | zero => simp [upTo_apply]
  | succ W ih =>
    rw [upTo_apply, sum_range_succ, ← upTo_apply, pow_succ', add_mul, one_mul, PowerSeries.coeff_inv, Polynomial.constantCoeff_coe, mul_assoc]
    refine add_le_add ih ?_
    split_ifs with h
    · exact le_mul_of_one_le_right (norm_nonneg _) (by simp [h])
    rw [norm_mul, norm_neg, ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
    grw [← ih, upTo_apply, mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simp only [Prod.swap, lt_irrefl, ite_false, add_zero]
    refine norm_sum_le_of_le _ fun k hk => ?_
    rw [ite_eq_left (mem_range.1 hk), norm_mul, Polynomial.coeff_coe]
    gcongr
    linarith [coeff_le_l1 q (W - k)]

theorem exists_upTo_inv_pow_le (q : ℂ[X]) : ∃ C ≥ (1 : ℝ), ∀ W n, upTo W ((q : ℂ⟦X⟧) ^ n)⁻¹ ≤ C ^ (W + n) := by
  obtain ⟨C, hC, h⟩ := exists_upTo_inv_le q
  have h2 : 1 ≤ 2 * C := by linarith
  refine ⟨2 * C, h2, fun W n => ?_⟩
  let ρ := PowerSeries.rescale ((2 * C : ℝ) : ℂ)⁻¹
  have eq (y) : upTo W (ρ y) = ∑ k ∈ range W, ‖PowerSeries.coeff k y‖ / (2 * C) ^ k := by
    simp [ρ, upTo_apply, abs_of_nonneg (zero_le_one.trans hC), div_eq_inv_mul, ← inv_pow]
  have : upTo W (ρ (q : ℂ⟦X⟧)⁻¹) ≤ 2 * C := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_geometric_two_le W) (by positivity))
    rw [eq, sum_mul]
    refine sum_le_sum fun k _ => ?_
    grw [coeff_le_upTo _ (lt_add_one k), h, mul_pow, div_pow, pow_succ, one_pow]
    exact le_of_eq (by field_simp)
  have inv : ((q : ℂ⟦X⟧) ^ n)⁻¹ = (q : ℂ⟦X⟧)⁻¹ ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, PowerSeries.mul_inv_rev, ih, pow_succ']
  grw [pow_add, ← (upTo W).pow_le this n, ← map_pow, eq, inv, upTo_apply, mul_sum]
  refine sum_le_sum fun k hk => ?_
  grw [← pow_le_pow_right₀ h2 (mem_range.1 hk).le, mul_div_cancel₀ _ (by positivity)]

theorem degree_det_le {M : Matrix μ μ R[X]} (h : ∀ i j, (M i j).natDegree ≤ d) : M.det.natDegree ≤ Fintype.card μ * d := by
  rw [det_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans
    ((natDegree_prod_le _ _).trans ((sum_le_sum fun i _ => h _ _).trans (by simp)))

theorem degree_adjugate_le {M : Matrix μ μ R[X]} (h : ∀ i j, (M i j).natDegree ≤ d) (i j : μ) : (M.adjugate i j).natDegree ≤ Fintype.card μ * d := by
  rw [adjugate_apply]
  refine degree_det_le fun k l => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs <;> simp [h]

end PCurvatureTheory.Conjugate
