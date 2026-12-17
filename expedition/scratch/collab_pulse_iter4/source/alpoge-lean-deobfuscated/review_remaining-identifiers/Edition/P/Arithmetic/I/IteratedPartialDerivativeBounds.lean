/- Reading edition
Uses the Jacobian estimate on g and coordinate polynomials to bound single partials, then
iterated mixed partials of f by powers of C·budget^ε times coordinate sizes times |f| off
a curve.
-/

module

public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial

namespace DerivativeBounds

lemma val_mul31 (p q : BinaryPolynomial2) (z : ℤ × ℤ) : val (p * q) z = val p z * val q z := by
  simp [val, ev]

lemma val_prod {ι : Type*} (s : Finset ι) (p : ι → BinaryPolynomial2) (z : ℤ × ℤ) :
    val (∏ i ∈ s, p i) z = ∏ i ∈ s, val (p i) z := by
  unfold val ev
  exact map_prod (MvPolynomial.eval _) _ _

lemma val_X0 (z : ℤ × ℤ) : val (X 0) z = z.1 := by simp [val, ev]

lemma val_X1 (z : ℤ × ℤ) : val (X 1) z = z.2 := by simp [val, ev]

def HasDegreeBelow (i : Fin 2) (k : ℕ) (p : BinaryPolynomial2) : Prop := ∀ s ∈ p.support, s i < k

lemma degreeBelow_pderiv (i j : Fin 2) (k : ℕ) (p : BinaryPolynomial2) (hp : HasDegreeBelow j k p) :
    HasDegreeBelow j k (pderiv i p) := by
  intro s hs
  rw [mem_support_iff, coeff_pderiv] at hs
  have h1 : s + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff]
    intro h
    exact hs (by rw [h, zero_mul])
  calc s j ≤ (s + Finsupp.single i 1 : Fin 2 →₀ ℕ) j := by simp
    _ < k := hp _ h1

lemma degreeBelow_pderiv_self (i : Fin 2) (k : ℕ) (p : BinaryPolynomial2) (hp : HasDegreeBelow i (k + 1) p) :
    HasDegreeBelow i k (pderiv i p) := by
  intro s hs
  rw [mem_support_iff, coeff_pderiv] at hs
  have h1 : s + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff]
    intro h
    exact hs (by rw [h, zero_mul])
  have := hp _ h1
  simp at this
  omega

lemma degreeBelow_iter_pderiv (i j : Fin 2) (k m : ℕ) (p : BinaryPolynomial2) (hp : HasDegreeBelow j k p) :
    HasDegreeBelow j k ((pderiv i)^[m] p) := by
  induction m generalizing p with
  | zero => exact hp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (degreeBelow_pderiv i j k p hp)

lemma iter_pderiv_eq_zero (i : Fin 2) (k : ℕ) (p : BinaryPolynomial2) (hp : HasDegreeBelow i k p) :
    (pderiv i)^[k] p = 0 := by
  induction k generalizing p with
  | zero =>
    exact support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun m hm =>
      Nat.not_lt_zero _ (hp m hm))
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (degreeBelow_pderiv_self i k p hp)

lemma iter_pderiv_eq_zero_of_le (i : Fin 2) (k m : ℕ) (p : BinaryPolynomial2) (hp : HasDegreeBelow i k p)
    (hm : k ≤ m) :
    (pderiv i)^[m] p = 0 :=
  iter_pderiv_eq_zero i m p (fun s hs => (hp s hs).trans_le hm)

lemma degreeBelow_of_degreeOf_lt (i : Fin 2) (k : ℕ) (p : BinaryPolynomial2) (hk : degreeOf i p < k) : HasDegreeBelow i k p :=
  fun _ hs => (monomial_le_degreeOf i hs).trans_lt hk

lemma exists_pderiv_zero_val_bound_off_curve (hIndexJ : BinaryJacobianDeterminantBound) (ε : ℝ) (hε : 0 < ε) (g : BinaryPolynomial2) : ∃ (H : BinaryPolynomial2) (C : ℝ), H ≠ 0 ∧
    ∀ z, val H z ≠ 0 →
      |(val (pderiv 0 g) z : ℝ)| ≤ C * budget z ^ ε * (|(z.2 : ℝ)| * |(val g z : ℝ)|) := by
  obtain ⟨H, C, hH, hb⟩ := hIndexJ g (X 1) ε hε
  refine ⟨H, C, hH, fun z hz => ?_⟩
  have h := hb z hz
  rw [pderiv_X_self, pderiv_X_of_ne (by decide), mul_one, mul_zero, sub_zero, val_mul31,
    val_X1] at h
  calc _ ≤ _ := h
    _ = _ := by push_cast; rw [abs_mul]; ring

lemma exists_pderiv_one_val_bound_off_curve (hIndexJ : BinaryJacobianDeterminantBound) (ε : ℝ) (hε : 0 < ε) (g : BinaryPolynomial2) : ∃ (H : BinaryPolynomial2) (C : ℝ), H ≠ 0 ∧
    ∀ z, val H z ≠ 0 →
      |(val (pderiv 1 g) z : ℝ)| ≤ C * budget z ^ ε * (|(z.1 : ℝ)| * |(val g z : ℝ)|) := by
  obtain ⟨H, C, hH, hb⟩ := hIndexJ (X 0) g ε hε
  refine ⟨H, C, hH, fun z hz => ?_⟩
  have h := hb z hz
  rw [pderiv_X_self, pderiv_X_of_ne (by decide), one_mul, zero_mul, sub_zero, val_mul31,
    val_X0] at h
  calc _ ≤ _ := h
    _ = _ := by push_cast; rw [abs_mul]

lemma one_le_budget (z : ℤ × ℤ) : 1 ≤ budget z := by
  unfold budget
  have := abs_nonneg (z.1 : ℝ)
  have := abs_nonneg (z.2 : ℝ)
  linarith

end DerivativeBounds

open DerivativeBounds in
theorem jacobian_implies_deriv_bounds : JacobianImpliesDerivBounds := by
  intro hIndexJ f ε hε
  choose H0 C0 hZeroNe hPderiv0Bound using exists_pderiv_zero_val_bound_off_curve hIndexJ ε hε
  choose H1 C1 hOneNe2 hb1 using exists_pderiv_one_val_bound_off_curve hIndexJ ε hε
  set n := degreeOf 0 f + degreeOf 1 f + 1 with hn
  set G : ℕ → ℕ → BinaryPolynomial2 := fun a b => (pderiv 0)^[a] ((pderiv 1)^[b] f) with hG
  set F : ℕ → BinaryPolynomial2 := fun b => (pderiv 1)^[b] f with hF
  have hF0 : ∀ b, n ≤ b → F b = 0 := fun b hb =>
    iter_pderiv_eq_zero_of_le 1 n b f (degreeBelow_of_degreeOf_lt 1 n f (by omega)) hb
  have hGZero : ∀ a b, n ≤ a → G a b = 0 := fun a b ha =>
    iter_pderiv_eq_zero_of_le 0 n a _ (degreeBelow_iter_pderiv 1 0 n b f (degreeBelow_of_degreeOf_lt 0 n f (by omega))) ha
  set C : ℝ := 1 + ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |C0 (G a b)| +
    ∑ b ∈ Finset.range n, |C1 (F b)| with hC
  have hS0 : 0 ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |C0 (G a b)| := by positivity
  have hS1 : 0 ≤ ∑ b ∈ Finset.range n, |C1 (F b)| := by positivity
  have hC0Bound : ∀ a b, a < n → b < n → C0 (G a b) ≤ C := by
    intro a b ha hb
    have h1 : |C0 (G a b)| ≤ ∑ b ∈ Finset.range n, |C0 (G a b)| :=
      Finset.single_le_sum (f := fun b => |C0 (G a b)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hb)
    have h2 : ∑ b ∈ Finset.range n, |C0 (G a b)| ≤
        ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |C0 (G a b)| :=
      Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.range n, |C0 (G a b)|)
        (fun _ _ => by positivity) (Finset.mem_range.2 ha)
    have := le_abs_self (C0 (G a b))
    linarith
  have hC1Bound : ∀ b, b < n → C1 (F b) ≤ C := by
    intro b hb
    have h1 : |C1 (F b)| ≤ ∑ b ∈ Finset.range n, |C1 (F b)| :=
      Finset.single_le_sum (f := fun b => |C1 (F b)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hb)
    have := le_abs_self (C1 (F b))
    linarith
  refine ⟨(∏ a ∈ Finset.range n, ∏ b ∈ Finset.range n, H0 (G a b)) *
    ∏ b ∈ Finset.range n, H1 (F b), C, ?_, by linarith, ?_⟩
  · refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2
      fun b _ => hZeroNe _) (Finset.prod_ne_zero_iff.2 fun b _ => hOneNe2 _)
  intro z hz i j
  rw [val_mul31, val_prod, val_prod] at hz
  simp_rw [val_prod] at hz
  obtain ⟨hLeftNe, hRightNe⟩ := mul_ne_zero_iff.1 hz
  have hValNe : ∀ a b, a < n → b < n → val (H0 (G a b)) z ≠ 0 := fun a b ha hb =>
    Finset.prod_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 hLeftNe a (Finset.mem_range.2 ha)) b
      (Finset.mem_range.2 hb)
  have hv1 : ∀ b, b < n → val (H1 (F b)) z ≠ 0 := fun b hb =>
    Finset.prod_ne_zero_iff.1 hRightNe b (Finset.mem_range.2 hb)
  set s := budget z ^ ε with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg (by linarith [one_le_budget z]) _
  have hK : 0 ≤ C * s := mul_nonneg (by linarith) hs0
  have hu : 0 ≤ 1 + |(z.1 : ℝ)| := by positivity
  have hOnePlusNonneg : 0 ≤ 1 + |(z.2 : ℝ)| := by positivity
  have c1 : ∀ b, |(val (F b) z : ℝ)| ≤
      (C * s) ^ b * (1 + |(z.1 : ℝ)|) ^ b * |(val f z : ℝ)| := by
    intro b
    induction b with
    | zero => simp [hF]
    | succ b ih =>
      by_cases hb : b < n
      · have hFs : F (b + 1) = pderiv 1 (F b) := Function.iterate_succ_apply' _ _ _
        rw [hFs]
        calc _ ≤ C1 (F b) * s * (|(z.1 : ℝ)| * |(val (F b) z : ℝ)|) := hb1 _ z (hv1 b hb)
          _ ≤ C * s * ((1 + |(z.1 : ℝ)|) * |(val (F b) z : ℝ)|) := by
            gcongr
            · exact hC1Bound b hb
            · linarith
          _ ≤ C * s * ((1 + |(z.1 : ℝ)|) *
              ((C * s) ^ b * (1 + |(z.1 : ℝ)|) ^ b * |(val f z : ℝ)|)) := by gcongr
          _ = _ := by ring
      · rw [hF0 (b + 1) (by omega)]
        simp only [val, ev, map_zero, Rat.cast_zero, abs_zero]
        positivity
  have c0 : ∀ a b, |(val (G a b) z : ℝ)| ≤
      (C * s) ^ a * (1 + |(z.2 : ℝ)|) ^ a * |(val (F b) z : ℝ)| := by
    intro a b
    induction a with
    | zero => simp [hG, hF]
    | succ a ih =>
      by_cases hab : a < n ∧ b < n
      · have hGSucc : G (a + 1) b = pderiv 0 (G a b) := Function.iterate_succ_apply' _ _ _
        rw [hGSucc]
        calc _ ≤ C0 (G a b) * s * (|(z.2 : ℝ)| * |(val (G a b) z : ℝ)|) :=
              hPderiv0Bound _ z (hValNe a b hab.1 hab.2)
          _ ≤ C * s * ((1 + |(z.2 : ℝ)|) * |(val (G a b) z : ℝ)|) := by
            gcongr
            · exact hC0Bound a b hab.1 hab.2
            · linarith
          _ ≤ C * s * ((1 + |(z.2 : ℝ)|) *
              ((C * s) ^ a * (1 + |(z.2 : ℝ)|) ^ a * |(val (F b) z : ℝ)|)) := by gcongr
          _ = _ := by ring
      · have hz : G (a + 1) b = 0 := by
          rcases not_and_or.1 hab with ha | hb
          · exact hGZero _ _ (by omega)
          · have : F b = 0 := hF0 b (by omega)
            simp only [hG]
            rw [show (pderiv 1)^[b] f = F b from rfl, this]
            exact Function.iterate_fixed (map_zero _) _
        rw [hz]
        simp only [val, ev, map_zero, Rat.cast_zero, abs_zero]
        positivity
  calc _ ≤ (C * s) ^ i * (1 + |(z.2 : ℝ)|) ^ i * |(val (F j) z : ℝ)| := c0 i j
    _ ≤ (C * s) ^ i * (1 + |(z.2 : ℝ)|) ^ i *
        ((C * s) ^ j * (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|) := by gcongr; exact c1 j
    _ = _ := by ring

end ArithmeticCore.Deduction2.BinaryValues2
