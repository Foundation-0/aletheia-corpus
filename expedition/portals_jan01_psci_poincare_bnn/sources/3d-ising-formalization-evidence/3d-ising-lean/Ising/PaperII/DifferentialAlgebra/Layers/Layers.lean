import Ising.PaperII.DifferentialAlgebra.Layers.Field

set_option autoImplicit false

/-!
# Paper II, Appendix I: `y`-layers of a series in `k⟦y⟧⟦t⟧` and their degrees in `t`

The proof of lem:degreegap (App. I l.93-157) works in the ring of series `Σ_s C_s(t) y^s`
and compares degrees in `t` layer by layer. Here the ambient ring is `k⟦y⟧⟦t⟧` (outer
variable `t`, the variable of differentiation; `∂_t y = 0`), and

* `p2Q_layer s G` is the coefficient of `y^s`, a power series in `t` (`P2QDefs.lean`); the
  layer maps are additive, turn products into Cauchy products (`p2Q_layer_mul`) and commute
  with `∂_t` (`p2Q_layer_derivative`);
* `p2Q_yIdeal s` is the ideal of series vanishing to order at least `s` in `y`; "all
  `t`-derivatives of `R_s` vanish to order at least `s` in `y`" is
  `p2Q_iterDeriv_mem_yIdeal`, and `O(y^{2s})` is `p2Q_yIdeal_sq`;
* `p2Q_degLE F M D G` says: for `s ≤ M` the layer `[y^s] G` is a polynomial in `t` of degree
  at most `D + F s`. For a superadditive weight `F` this filtration is multiplicative
  (`p2Q_degLE_mul`), which gives the uniform bound "the product has degree at most
  `D + Σ_i φ(s_i)`" of l.145-146 in the form `p2Q_degLE_aeval`.
-/

open PowerSeries
open scoped Polynomial

namespace Ising3D

noncomputable section

variable {k : Type*} [CommRing k]

/-! ## Layers -/

/-- A series in `k⟦y⟧⟦t⟧` is determined by its `y`-layers. -/
theorem p2Q_layer_ext {G H : k⟦X⟧⟦X⟧} (h : ∀ s, p2Q_layer s G = p2Q_layer s H) : G = H := by
  ext n s
  have := congrArg (PowerSeries.coeff n) (h s)
  rwa [p2Q_coeff_layer, p2Q_coeff_layer] at this

/-- The layer of zero. -/
@[simp]
theorem p2Q_layer_zero (s : ℕ) : p2Q_layer s (0 : k⟦X⟧⟦X⟧) = 0 := by
  ext n
  simp [p2Q_coeff_layer]

/-- Layers are additive. -/
theorem p2Q_layer_add (s : ℕ) (G H : k⟦X⟧⟦X⟧) :
    p2Q_layer s (G + H) = p2Q_layer s G + p2Q_layer s H := by
  ext n
  simp [p2Q_coeff_layer]

/-- Layers of a negative. -/
theorem p2Q_layer_neg (s : ℕ) (G : k⟦X⟧⟦X⟧) : p2Q_layer s (-G) = -p2Q_layer s G := by
  ext n
  simp [p2Q_coeff_layer]

/-- Layers of a difference. -/
theorem p2Q_layer_sub (s : ℕ) (G H : k⟦X⟧⟦X⟧) :
    p2Q_layer s (G - H) = p2Q_layer s G - p2Q_layer s H := by
  ext n
  simp [p2Q_coeff_layer]

/-- Layers of a finite sum. -/
theorem p2Q_layer_sum {ι : Type*} (s : ℕ) (V : Finset ι) (G : ι → k⟦X⟧⟦X⟧) :
    p2Q_layer s (∑ i ∈ V, G i) = ∑ i ∈ V, p2Q_layer s (G i) := by
  classical
  induction V using Finset.induction_on with
  | empty => simp
  | insert a V ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, p2Q_layer_add, ih]

/-- **Layers of a product**: the Cauchy product in `y`. -/
theorem p2Q_layer_mul (s : ℕ) (G H : k⟦X⟧⟦X⟧) :
    p2Q_layer s (G * H) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, p2Q_layer p.1 G * p2Q_layer p.2 H := by
  ext n
  rw [p2Q_coeff_layer, PowerSeries.coeff_mul, map_sum, map_sum]
  simp only [PowerSeries.coeff_mul, p2Q_coeff_layer]
  exact Finset.sum_comm

/-- **Layers commute with `∂_t`** (`∂_t y = 0`). -/
theorem p2Q_layer_derivative (s : ℕ) (G : k⟦X⟧⟦X⟧) :
    p2Q_layer s (d⁄dX G) = d⁄dX (p2Q_layer s G) := by
  ext n
  rw [p2Q_coeff_layer, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
    p2Q_coeff_layer]
  have h1 : ((n : k⟦X⟧) + 1) = PowerSeries.C ((n : k) + 1) := by
    rw [map_add, map_natCast, map_one]
  rw [h1, PowerSeries.coeff_mul_C]

/-- Layers commute with iterated `t`-derivatives. -/
theorem p2Q_layer_iterDeriv (s i : ℕ) (G : k⟦X⟧⟦X⟧) :
    p2Q_layer s (spread_iterDeriv i G) = spread_iterDeriv i (p2Q_layer s G) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [spread_iterDeriv_succ, spread_iterDeriv_succ, p2Q_layer_derivative, ih]

/-- The layers of an element of the coefficient ring `k⟦y⟧[t]`. -/
theorem p2Q_coeff_layer_coe (s n : ℕ) (p : (k⟦X⟧)[X]) :
    PowerSeries.coeff n (p2Q_layer s (p : k⟦X⟧⟦X⟧)) = PowerSeries.coeff s (p.coeff n) := by
  rw [p2Q_coeff_layer, Polynomial.coeff_coe]

/-- The layers of `1`. -/
theorem p2Q_coeff_layer_one (s n : ℕ) :
    PowerSeries.coeff n (p2Q_layer s (1 : k⟦X⟧⟦X⟧)) = if n = 0 ∧ s = 0 then 1 else 0 := by
  rw [p2Q_coeff_layer, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · simp [hn, PowerSeries.coeff_one]
  · simp [hn]

/-- Iterated derivatives of a polynomial, as power series. -/
theorem p2Q_iterDeriv_coe {R : Type*} [CommRing R] (i : ℕ) (p : R[X]) :
    spread_iterDeriv i (p : R⟦X⟧) = ((Polynomial.derivative^[i] p : R[X]) : R⟦X⟧) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [spread_iterDeriv_succ, ih, PowerSeries.derivative_coe, Function.iterate_succ_apply']

/-! ## Vanishing to order `s` in `y` -/

/-- The ideal of series in `k⟦y⟧⟦t⟧` all of whose `y`-layers below `s` vanish
("vanish to order at least `s` in `y`"). -/
def p2Q_yIdeal (k : Type*) [CommRing k] (s : ℕ) : Ideal (k⟦X⟧⟦X⟧) where
  carrier := {G | ∀ i < s, p2Q_layer i G = 0}
  add_mem' := fun {G H} hG hH i hi ↦ by rw [p2Q_layer_add, hG i hi, hH i hi, add_zero]
  zero_mem' := fun i _ ↦ p2Q_layer_zero i
  smul_mem' := fun c G hG i hi ↦ by
    rw [smul_eq_mul, p2Q_layer_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum : p.1 + p.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [hG p.2 (by omega), mul_zero]

/-- Membership in `p2Q_yIdeal`. -/
theorem p2Q_mem_yIdeal (s : ℕ) (G : k⟦X⟧⟦X⟧) :
    G ∈ p2Q_yIdeal k s ↔ ∀ i < s, p2Q_layer i G = 0 :=
  Iff.rfl

/-- **`O(y^s) · O(y^s) ⊆ O(y^{2s})`.** -/
theorem p2Q_yIdeal_sq (s : ℕ) : p2Q_yIdeal k s ^ 2 ≤ p2Q_yIdeal k (2 * s) := by
  rw [pow_two, Ideal.mul_le]
  intro G hG H hH i hi
  rw [p2Q_layer_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hsum : p.1 + p.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rcases lt_or_ge p.1 s with h1 | h1
  · rw [hG p.1 h1, zero_mul]
  · rw [hH p.2 (by omega), mul_zero]

/-- The `t`-derivative preserves the order of vanishing in `y`. -/
theorem p2Q_derivative_mem_yIdeal {s : ℕ} {G : k⟦X⟧⟦X⟧} (hG : G ∈ p2Q_yIdeal k s) :
    d⁄dX G ∈ p2Q_yIdeal k s := by
  intro i hi
  rw [p2Q_layer_derivative, hG i hi, map_zero]

/-- **All `t`-derivatives of a series vanishing to order `s` in `y` vanish to order `s`**
(App. I l.111). -/
theorem p2Q_iterDeriv_mem_yIdeal {s : ℕ} {G : k⟦X⟧⟦X⟧} (hG : G ∈ p2Q_yIdeal k s) (i : ℕ) :
    spread_iterDeriv i G ∈ p2Q_yIdeal k s := by
  induction i with
  | zero => exact hG
  | succ i ih =>
    rw [spread_iterDeriv_succ]
    exact p2Q_derivative_mem_yIdeal ih

/-- The remainder `R_s = g - g_{<s}` of the truncation of `g = Σ_s C_s y^s` vanishes to
order `s` in `y`. -/
theorem p2Q_truncation_sub_mem_yIdeal (C : ℕ → k[X]) (s : ℕ) :
    p2Q_ofLayers (fun j ↦ if j < s then C j else 0) - p2Q_ofLayers C ∈ p2Q_yIdeal k s := by
  intro i hi
  rw [p2Q_layer_sub, p2Q_layer_ofLayers, p2Q_layer_ofLayers]
  simp only [hi, ↓reduceIte, sub_self]

/-! ## Degrees in `t`, layer by layer -/

/-- `p2Q_degLE F M D G`: for every `s ≤ M`, the `y`-layer `[y^s] G` has no coefficient of
`t^n` with `n > D + F s`. -/
def p2Q_degLE (F : ℕ → ℝ) (M : ℕ) (D : ℝ) (G : k⟦X⟧⟦X⟧) : Prop :=
  ∀ s ≤ M, ∀ n, PowerSeries.coeff n (p2Q_layer s G) ≠ 0 → (n : ℝ) ≤ D + F s

/-- The bound may be increased. -/
theorem p2Q_degLE_mono {F : ℕ → ℝ} {M : ℕ} {D D' : ℝ} {G : k⟦X⟧⟦X⟧} (h : D ≤ D')
    (hG : p2Q_degLE F M D G) : p2Q_degLE F M D' G :=
  fun s hs n hn ↦ (hG s hs n hn).trans (by linarith)

/-- Zero satisfies every bound. -/
theorem p2Q_degLE_zero (F : ℕ → ℝ) (M : ℕ) (D : ℝ) : p2Q_degLE F M D (0 : k⟦X⟧⟦X⟧) := by
  intro s _ n hn
  rw [p2Q_layer_zero, map_zero] at hn
  exact absurd rfl hn

/-- Sums. -/
theorem p2Q_degLE_add {F : ℕ → ℝ} {M : ℕ} {D : ℝ} {G H : k⟦X⟧⟦X⟧}
    (hG : p2Q_degLE F M D G) (hH : p2Q_degLE F M D H) : p2Q_degLE F M D (G + H) := by
  intro s hs n hn
  rw [p2Q_layer_add, map_add] at hn
  by_cases h1 : PowerSeries.coeff n (p2Q_layer s G) = 0
  · rw [h1, zero_add] at hn
    exact hH s hs n hn
  · exact hG s hs n h1

/-- Finite sums. -/
theorem p2Q_degLE_sum {ι : Type*} {F : ℕ → ℝ} {M : ℕ} {D : ℝ} (V : Finset ι)
    (G : ι → k⟦X⟧⟦X⟧) (hG : ∀ i ∈ V, p2Q_degLE F M D (G i)) :
    p2Q_degLE F M D (∑ i ∈ V, G i) := by
  classical
  induction V using Finset.induction_on with
  | empty => exact p2Q_degLE_zero F M D
  | insert a V ha ih =>
    rw [Finset.sum_insert ha]
    exact p2Q_degLE_add (hG a (Finset.mem_insert_self a V))
      (ih fun i hi ↦ hG i (Finset.mem_insert_of_mem hi))

/-- **Products**: for a weight `F` that is superadditive on `i + j ≤ M`, the bounds add. -/
theorem p2Q_degLE_mul {F : ℕ → ℝ} {M : ℕ} {D₁ D₂ : ℝ} {G H : k⟦X⟧⟦X⟧}
    (hF : ∀ i j, i + j ≤ M → F i + F j ≤ F (i + j))
    (hG : p2Q_degLE F M D₁ G) (hH : p2Q_degLE F M D₂ H) :
    p2Q_degLE F M (D₁ + D₂) (G * H) := by
  intro s hs n hn
  rw [p2Q_layer_mul, map_sum] at hn
  obtain ⟨p, hp, hpn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [PowerSeries.coeff_mul] at hpn
  obtain ⟨q, hq, hqn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpn
  have hps : p.1 + p.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hqs : q.1 + q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  have h1 := hG p.1 (by omega) q.1 (left_ne_zero_of_mul hqn)
  have h2 := hH p.2 (by omega) q.2 (right_ne_zero_of_mul hqn)
  have h3 := hF p.1 p.2 (by omega)
  rw [hps] at h3
  have h4 : (n : ℝ) = (q.1 : ℝ) + (q.2 : ℝ) := by rw [← hqs, Nat.cast_add]
  linarith

/-- The series `1`. -/
theorem p2Q_degLE_one {F : ℕ → ℝ} (M : ℕ) (hF0 : 0 ≤ F 0) :
    p2Q_degLE F M 0 (1 : k⟦X⟧⟦X⟧) := by
  intro s _ n hn
  rw [p2Q_coeff_layer_one] at hn
  by_cases h : n = 0 ∧ s = 0
  · rw [h.1, h.2, Nat.cast_zero, zero_add]
    exact hF0
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at hn

/-- Powers of a series of bound `0`. -/
theorem p2Q_degLE_pow {F : ℕ → ℝ} {M : ℕ} {G : k⟦X⟧⟦X⟧}
    (hF : ∀ i j, i + j ≤ M → F i + F j ≤ F (i + j)) (hF0 : 0 ≤ F 0)
    (hG : p2Q_degLE F M 0 G) (m : ℕ) : p2Q_degLE F M 0 (G ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact p2Q_degLE_one M hF0
  | succ m ih =>
    rw [pow_succ]
    have := p2Q_degLE_mul hF ih hG
    rwa [add_zero] at this

/-- Finite products of series of bound `0`. -/
theorem p2Q_degLE_prod {ι : Type*} {F : ℕ → ℝ} {M : ℕ}
    (hF : ∀ i j, i + j ≤ M → F i + F j ≤ F (i + j)) (hF0 : 0 ≤ F 0) (V : Finset ι)
    (G : ι → k⟦X⟧⟦X⟧) (hG : ∀ i ∈ V, p2Q_degLE F M 0 (G i)) :
    p2Q_degLE F M 0 (∏ i ∈ V, G i) := by
  classical
  induction V using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact p2Q_degLE_one M hF0
  | insert a V ha ih =>
    rw [Finset.prod_insert ha]
    have := p2Q_degLE_mul hF (hG a (Finset.mem_insert_self a V))
      (ih fun i hi ↦ hG i (Finset.mem_insert_of_mem hi))
    rwa [add_zero] at this

/-- An element of the coefficient ring `k⟦y⟧[t]` is bounded by its degree in `t`. -/
theorem p2Q_degLE_coe {F : ℕ → ℝ} {M : ℕ} (hF : ∀ s ≤ M, 0 ≤ F s) (p : (k⟦X⟧)[X]) :
    p2Q_degLE F M p.natDegree (p : k⟦X⟧⟦X⟧) := by
  intro s hs n hn
  rw [p2Q_coeff_layer_coe] at hn
  have h1 : p.coeff n ≠ 0 := fun h0 ↦ hn (by rw [h0, map_zero])
  have h2 : (n : ℝ) ≤ p.natDegree := Nat.cast_le.mpr (Polynomial.le_natDegree_of_ne_zero h1)
  linarith [hF s hs]

/-- **Differentiation cannot increase the degree** (App. I l.144-145). -/
theorem p2Q_degLE_derivative {F : ℕ → ℝ} {M : ℕ} {D : ℝ} {G : k⟦X⟧⟦X⟧}
    (hG : p2Q_degLE F M D G) : p2Q_degLE F M D (d⁄dX G) := by
  intro s hs n hn
  rw [p2Q_layer_derivative, PowerSeries.coeff_derivative] at hn
  have h1 := hG s hs (n + 1) (left_ne_zero_of_mul hn)
  rw [Nat.cast_add, Nat.cast_one] at h1
  linarith

/-- Iterated derivatives. -/
theorem p2Q_degLE_iterDeriv {F : ℕ → ℝ} {M : ℕ} {D : ℝ} {G : k⟦X⟧⟦X⟧}
    (hG : p2Q_degLE F M D G) (i : ℕ) : p2Q_degLE F M D (spread_iterDeriv i G) := by
  induction i with
  | zero => exact hG
  | succ i ih =>
    rw [spread_iterDeriv_succ]
    exact p2Q_degLE_derivative ih

/-- **The common degree bound `D` of the coefficients of `P`** (App. I l.140-141): the
largest `t`-degree of a coefficient of `P ∈ k⟦y⟧[t][Y_0, Y_1, …]`. -/
def p2Q_coeffDeg (P : MvPolynomial ℕ (k⟦X⟧)[X]) : ℕ :=
  P.support.sup fun m ↦ (P.coeff m).natDegree

/-- **Degree of a polynomial expression** (App. I l.140-146). If the weight `F` is
superadditive on `i + j ≤ M` and nonnegative, and the arguments `x i` have bound `0`, then
`P(x)` has bound `D`, the common degree bound of the coefficients of `P`. The bound does not
depend on `F`, `M` or `x`. -/
theorem p2Q_degLE_aeval {F : ℕ → ℝ} {M : ℕ}
    (hF : ∀ i j, i + j ≤ M → F i + F j ≤ F (i + j)) (hF0 : ∀ s ≤ M, 0 ≤ F s)
    (x : ℕ → k⟦X⟧⟦X⟧) (P : MvPolynomial ℕ (k⟦X⟧)[X])
    (hx : ∀ i ∈ P.vars, p2Q_degLE F M 0 (x i)) :
    p2Q_degLE F M (p2Q_coeffDeg P) (MvPolynomial.aeval x P) := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine p2Q_degLE_sum _ _ fun m hm ↦ ?_
  have h1 : p2Q_degLE F M 0 (∏ i ∈ m.support, x i ^ m i) :=
    p2Q_degLE_prod hF (hF0 0 (Nat.zero_le M)) _ _ fun i hi ↦
      p2Q_degLE_pow hF (hF0 0 (Nat.zero_le M))
        (hx i ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩)) _
  have h2 := p2Q_degLE_mul hF (p2Q_degLE_coe hF0 (P.coeff m)) h1
  rw [add_zero, ← spread_algebraMap_coe] at h2
  refine p2Q_degLE_mono ?_ h2
  exact Nat.cast_le.mpr (Finset.le_sup (f := fun m ↦ (P.coeff m).natDegree) hm)

/-- A bounded layer is a polynomial in `t`. -/
theorem p2Q_layer_polynomial {F : ℕ → ℝ} {M : ℕ} {D : ℝ} {G : k⟦X⟧⟦X⟧}
    (hG : p2Q_degLE F M D G) (s : ℕ) (hs : s ≤ M) :
    ∃ p : k[X], (p : k⟦X⟧) = p2Q_layer s G := by
  obtain ⟨N, hN⟩ := exists_nat_gt (D + F s)
  refine ⟨PowerSeries.trunc N (p2Q_layer s G), ?_⟩
  ext n
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with h
  · rfl
  · by_contra hne
    have h1 := hG s hs n (Ne.symm hne)
    have h2 : (N : ℝ) ≤ n := Nat.cast_le.mpr (not_lt.mp h)
    linarith

end

end Ising3D
