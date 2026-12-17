/- Reading edition
Tracks how edge polynomials transform under partial derivatives and how root multiplicity
drops, deriving lower bounds for suitable iterated derivatives of f near the curve u ≈
a·v^λ.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial
open scoped Polynomial

namespace RootDerivBound

theorem sliceEdge_eq_sum_superset (g : BinaryPolynomial2) (lam ν : ℚ) (s : Finset (Fin 2 →₀ ℕ)) (hs : g.support ⊆ s) :
    edgePolynomial g lam ν = ∑ m ∈ s, if wt lam m = ν then Polynomial.monomial (m 0) (g.coeff m) else 0 := by
  unfold edgePolynomial
  rw [Finset.sum_filter]
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  simp

theorem sliceEdge_add (g h : BinaryPolynomial2) (lam ν : ℚ) : edgePolynomial (g + h) lam ν = edgePolynomial g lam ν + edgePolynomial h lam ν := by
  classical
  rw [sliceEdge_eq_sum_superset (g + h) lam ν _ support_add, sliceEdge_eq_sum_superset g lam ν _ Finset.subset_union_left,
    sliceEdge_eq_sum_superset h lam ν _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

theorem sliceEdge_monomial (n : Fin 2 →₀ ℕ) (c lam ν : ℚ) :
    edgePolynomial (monomial n c) lam ν = if wt lam n = ν then Polynomial.monomial (n 0) c else 0 := by
  rw [sliceEdge_eq_sum_superset _ lam ν {n} support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

theorem sliceEdge_ne_zero (f : BinaryPolynomial2) (lam ν : ℚ) (h : ∃ m ∈ f.support, wt lam m = ν) :
    edgePolynomial f lam ν ≠ 0 := by
  intro hE
  obtain ⟨m, hm, hw⟩ := h
  have hc := congrArg (fun p => Polynomial.coeff p (m 0)) hE
  simp only [Polynomial.coeff_zero] at hc
  rw [sliceEdge_eq_sum_superset f lam ν f.support subset_rfl, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single m] at hc
  · simp only [hw, ↓reduceIte, Polynomial.coeff_monomial_same] at hc
    exact (mem_support_iff.mp hm) hc
  · intro m' _ hmNe
    split_ifs with hw'
    · rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      intro h0
      exfalso
      apply hmNe
      have h1 : (m' 1 : ℚ) = m 1 := by
        unfold wt at hw hw'
        rw [h0] at hw'
        linarith
      ext i
      fin_cases i
      · exact h0
      · exact_mod_cast h1
    · simp
  · intro h
    exact absurd hm h

theorem support_pderiv (i : Fin 2) (g : BinaryPolynomial2) (m : Fin 2 →₀ ℕ) (h : m ∈ (pderiv i g).support) :
    ∃ n ∈ g.support, 1 ≤ n i ∧ m = n - Finsupp.single i 1 := by
  classical
  rw [g.as_sum, map_sum] at h
  obtain ⟨n, hn, hmn⟩ := Finset.mem_biUnion.mp (support_sum h)
  rw [pderiv_monomial, support_monomial] at hmn
  split_ifs at hmn with h0
  · simp at hmn
  · refine ⟨n, hn, ?_, Finset.mem_singleton.mp hmn⟩
    have hNeZero := mul_ne_zero_iff.mp h0
    exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hNeZero.2)

theorem wt_sub_single_zero (lam : ℚ) (n : Fin 2 →₀ ℕ) (h : 1 ≤ n 0) :
    wt lam (n - Finsupp.single 0 1) = wt lam n - lam := by
  simp [wt, Nat.cast_sub h]
  ring

theorem wt_sub_single_one (lam : ℚ) (n : Fin 2 →₀ ℕ) (h : 1 ≤ n 1) :
    wt lam (n - Finsupp.single 1 1) = wt lam n - 1 := by
  simp [wt, Nat.cast_sub h]
  ring

theorem sliceEdge_pderiv_zero (g : BinaryPolynomial2) (lam ν : ℚ) :
    edgePolynomial (pderiv 0 g) lam (ν - lam) = Polynomial.derivative (edgePolynomial g lam ν) := by
  induction g using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [pderiv_monomial, sliceEdge_monomial, sliceEdge_monomial]
    rcases Nat.eq_zero_or_pos (n 0) with h0 | h0
    · split_ifs <;> simp [h0]
    · rw [wt_sub_single_zero lam n h0]
      by_cases hw : wt lam n = ν
      · simp [hw, Polynomial.derivative_monomial]
      · have hw' : wt lam n - lam ≠ ν - lam := fun h => hw (by linarith)
        simp [hw, hw']
  | add p q hp hq => rw [map_add, sliceEdge_add, sliceEdge_add, hp, hq, map_add]

theorem X_mul_derivative_monomial (j : ℕ) (b : ℚ) :
    Polynomial.X * Polynomial.derivative (Polynomial.monomial j b) =
      Polynomial.monomial j (b * j) := by
  cases j with
  | zero => simp
  | succ j => rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, Polynomial.X_mul_monomial]

theorem sliceEdge_pderiv_one_monomial (n : Fin 2 →₀ ℕ) (c lam ν : ℚ) :
    edgePolynomial (pderiv 1 (monomial n c)) lam (ν - 1) =
      if wt lam n = ν then Polynomial.monomial (n 0) (c * n 1) else 0 := by
  rw [pderiv_monomial, sliceEdge_monomial]
  rcases Nat.eq_zero_or_pos (n 1) with h1 | h1
  · split_ifs <;> simp [h1]
  · rw [wt_sub_single_one lam n h1]
    by_cases hw : wt lam n = ν
    · simp [hw]
    · have hw' : wt lam n - 1 ≠ ν - 1 := fun h => hw (by linarith)
      simp [hw, hw']

theorem sliceEdge_pderiv_one (g : BinaryPolynomial2) (lam ν : ℚ) :
    edgePolynomial (pderiv 1 g) lam (ν - 1) = Polynomial.C ν * edgePolynomial g lam ν -
      Polynomial.C lam * (Polynomial.X * Polynomial.derivative (edgePolynomial g lam ν)) := by
  induction g using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [sliceEdge_pderiv_one_monomial, sliceEdge_monomial]
    split_ifs with hw
    · rw [X_mul_derivative_monomial, Polynomial.C_mul_monomial, Polynomial.C_mul_monomial,
        ← map_sub]
      congr 1
      unfold wt at hw
      linear_combination c * hw
    · simp
  | add p q hp hq =>
    rw [map_add, sliceEdge_add, sliceEdge_add, hp, hq, Polynomial.derivative_add]
    ring

theorem exists_root_order_of_add_mul_deriv (a α : ℝ) (β G : ℝ[X]) (r : ℕ) (hβ : β.eval a ≠ 0) (hG : G.eval a ≠ 0) :
    ∃ G' : ℝ[X], Polynomial.C α * ((Polynomial.X - Polynomial.C a) ^ (r + 1) * G) +
        β * Polynomial.derivative ((Polynomial.X - Polynomial.C a) ^ (r + 1) * G) =
        (Polynomial.X - Polynomial.C a) ^ r * G' ∧ G'.eval a ≠ 0 := by
  refine ⟨Polynomial.C α * (Polynomial.X - Polynomial.C a) * G +
    β * (Polynomial.C (((r + 1 : ℕ) : ℝ)) * G +
      (Polynomial.X - Polynomial.C a) * Polynomial.derivative G),
    ?_, ?_⟩
  · rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C_pow, Nat.add_sub_cancel]
    ring
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, zero_mul, mul_zero, zero_add, add_zero]
    exact mul_ne_zero hβ (mul_ne_zero (by positivity) hG)

theorem wt_iter_pderiv_zero_le (f : BinaryPolynomial2) (lam μ : ℚ) (h : ∀ m ∈ f.support, wt lam m ≤ μ) (i : ℕ) :
    ∀ m ∈ ((pderiv 0)^[i] f).support, wt lam m ≤ μ - i * lam := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    intro m hm
    rw [Function.iterate_succ_apply'] at hm
    obtain ⟨n, hn, h1, rfl⟩ := support_pderiv 0 _ m hm
    rw [wt_sub_single_zero lam n h1]
    have := ih n hn
    push_cast
    linarith

theorem wt_iter_pderiv_one_le (f : BinaryPolynomial2) (lam μ : ℚ) (h : ∀ m ∈ f.support, wt lam m ≤ μ) (i : ℕ) :
    ∀ m ∈ ((pderiv 1)^[i] f).support, wt lam m ≤ μ - i := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    intro m hm
    rw [Function.iterate_succ_apply'] at hm
    obtain ⟨n, hn, h1, rfl⟩ := support_pderiv 1 _ m hm
    rw [wt_sub_single_one lam n h1]
    have := ih n hn
    push_cast
    linarith

theorem root_mult_iter_pderiv_zero (f : BinaryPolynomial2) (lam μ : ℚ) (a : ℝ) (k : ℕ) (G : ℝ[X])
    (hE : (edgePolynomial f lam μ).map (algebraMap ℚ ℝ) = (Polynomial.X - Polynomial.C a) ^ k * G)
    (hG : G.eval a ≠ 0) (i : ℕ) (hi : i ≤ k) :
    ∃ G' : ℝ[X], (edgePolynomial ((pderiv 0)^[i] f) lam (μ - i * lam)).map (algebraMap ℚ ℝ) =
      (Polynomial.X - Polynomial.C a) ^ (k - i) * G' ∧ G'.eval a ≠ 0 := by
  induction i with
  | zero => exact ⟨G, by simpa using hE, hG⟩
  | succ i ih =>
    obtain ⟨G', h1, h2⟩ := ih (by omega)
    have hki : k - i = (k - (i + 1)) + 1 := by omega
    obtain ⟨G'', h3, h4⟩ := exists_root_order_of_add_mul_deriv a 0 1 G' (k - (i + 1)) (by simp) h2
    refine ⟨G'', ?_, h4⟩
    rw [Function.iterate_succ_apply', show μ - ((i + 1 : ℕ) : ℚ) * lam = (μ - i * lam) - lam by
      push_cast; ring, sliceEdge_pderiv_zero, ← Polynomial.derivative_map, h1, hki, ← h3]
    simp

theorem root_mult_iter_pderiv_one (f : BinaryPolynomial2) (lam μ : ℚ) (a : ℝ) (hLamPos19 : 0 < lam) (ha : 0 < a) (k : ℕ) (G : ℝ[X])
    (hE : (edgePolynomial f lam μ).map (algebraMap ℚ ℝ) = (Polynomial.X - Polynomial.C a) ^ k * G)
    (hG : G.eval a ≠ 0) (i : ℕ) (hi : i ≤ k) :
    ∃ G' : ℝ[X], (edgePolynomial ((pderiv 1)^[i] f) lam (μ - i)).map (algebraMap ℚ ℝ) =
      (Polynomial.X - Polynomial.C a) ^ (k - i) * G' ∧ G'.eval a ≠ 0 := by
  induction i with
  | zero => exact ⟨G, by simpa using hE, hG⟩
  | succ i ih =>
    obtain ⟨G', h1, h2⟩ := ih (by omega)
    have hki : k - i = (k - (i + 1)) + 1 := by omega
    have hβ : (-(Polynomial.C (algebraMap ℚ ℝ lam) * Polynomial.X)).eval a ≠ 0 := by
      have : (algebraMap ℚ ℝ lam) ≠ 0 := by simpa using hLamPos19.ne'
      simpa using mul_ne_zero this ha.ne'
    obtain ⟨G'', h3, h4⟩ := exists_root_order_of_add_mul_deriv a (algebraMap ℚ ℝ (μ - i)) _ G' (k - (i + 1)) hβ h2
    refine ⟨G'', ?_, h4⟩
    rw [Function.iterate_succ_apply', show μ - ((i + 1 : ℕ) : ℚ) = (μ - i) - 1 by push_cast; ring,
      sliceEdge_pderiv_one, ← h3, ← hki, ← h1]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.derivative_map]
    ring

theorem exists_value_lower_bound_near_curve (hLeadingApprox : WeightedLeadingApprox) (g : BinaryPolynomial2) (lam ν : ℚ) (a : ℝ) (ha : 0 < a)
    (hw : ∀ m ∈ g.support, wt lam m ≤ ν)
    (hP : ((edgePolynomial g lam ν).map (algebraMap ℚ ℝ)).eval a ≠ 0) :
    ∃ κ c e : ℝ, 0 < κ ∧ κ < a / 2 ∧ 1 ≤ c ∧ 0 < e ∧ ∀ u v : ℝ,
      |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
        e * v ^ (ν : ℝ) ≤ |aeval ![u, v] g| := by
  set P := (edgePolynomial g lam ν).map (algebraMap ℚ ℝ)
  have hPa : 0 < |P.eval a| := abs_pos.mpr hP
  obtain ⟨δ, hδ, hDelta⟩ := Metric.continuous_iff.mp P.continuous a (|P.eval a| / 2) (by linarith)
  set κ := min (δ / 2) (a / 4)
  have hKappaPos : 0 < κ := lt_min (by linarith) (by linarith)
  have hKappaLtDelta : κ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hKappaLtHalf : κ < a / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨c, hc1, hc⟩ := hLeadingApprox g lam ν (a + κ) (|P.eval a| / 4) hw (by linarith)
  refine ⟨κ, c, |P.eval a| / 4, hKappaPos, hKappaLtHalf, hc1, by linarith, fun u v huv hWitness => ?_⟩
  have hvPos4 : 0 < v := by linarith
  have hs : 0 < v ^ (lam : ℝ) := Real.rpow_pos_of_pos hvPos4 _
  have hV : 0 < v ^ (ν : ℝ) := Real.rpow_pos_of_pos hvPos4 _
  have hu : |u| ≤ (a + κ) * v ^ (lam : ℝ) := by
    have := abs_sub_abs_le_abs_sub u (a * v ^ (lam : ℝ))
    rw [abs_of_pos (mul_pos ha hs)] at this
    nlinarith
  have key := hc u v hu hWitness
  have hwa : dist (u / v ^ (lam : ℝ)) a < δ := by
    rw [Real.dist_eq]
    have : u / v ^ (lam : ℝ) - a = (u - a * v ^ (lam : ℝ)) / v ^ (lam : ℝ) := by
      field_simp
    rw [this, abs_div, abs_of_pos hs, div_lt_iff₀ hs]
    nlinarith
  have hDist := hDelta _ hwa
  rw [Real.dist_eq] at hDist
  have hEvalLower : |P.eval a| / 2 ≤ |P.eval (u / v ^ (lam : ℝ))| := by
    have := abs_sub_abs_le_abs_sub (P.eval a) (P.eval (u / v ^ (lam : ℝ)))
    rw [abs_sub_comm] at hDist
    linarith
  have hAevalEq : Polynomial.aeval (u / v ^ (lam : ℝ)) (edgePolynomial g lam ν) = P.eval (u / v ^ (lam : ℝ)) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [hAevalEq] at key
  have h1 := abs_sub_abs_le_abs_sub (v ^ (ν : ℝ) * P.eval (u / v ^ (lam : ℝ))) (aeval ![u, v] g)
  have h2 : |v ^ (ν : ℝ) * P.eval (u / v ^ (lam : ℝ)) - aeval ![u, v] g| =
      |aeval ![u, v] g - v ^ (ν : ℝ) * P.eval (u / v ^ (lam : ℝ))| := abs_sub_comm _ _
  rw [abs_mul, abs_of_pos hV] at h1
  nlinarith [mul_le_mul_of_nonneg_left hEvalLower hV.le]

end RootDerivBound

open RootDerivBound in
theorem root_deriv_lower_bound : ApproxImpliesDerivBound := by
  intro hLeadingApprox f lam μ a hTop hLamPos19 ha
  set k := edgeRootMultiplicity f lam μ a
  have hE : (edgePolynomial f lam μ).map (algebraMap ℚ ℝ) ≠ 0 :=
    Polynomial.map_ne_zero (sliceEdge_ne_zero f lam μ hTop.2)
  obtain ⟨G, hG, hNotDvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hE a
  have hGEvalNe : G.eval a ≠ 0 := fun h => hNotDvd (Polynomial.dvd_iff_isRoot.mpr h)
  obtain ⟨hGEq, hGSpec2, hG0EvalNe⟩ := root_mult_iter_pderiv_zero f lam μ a k G hG hGEvalNe k le_rfl
  obtain ⟨hGForm, hGOne, hGSpec⟩ := root_mult_iter_pderiv_one f lam μ a hLamPos19 ha k G hG hGEvalNe k le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at hGSpec2 hGOne
  obtain ⟨kappaU, c0, e0, hKappaPos, hKappaUpper, hc0, he0, h0⟩ :=
    exists_value_lower_bound_near_curve hLeadingApprox _ lam _ a ha (wt_iter_pderiv_zero_le f lam μ hTop.1 k) (by rw [hGSpec2]; exact hG0EvalNe)
  obtain ⟨kappaV, c1, e1, hKappaVPos, -, -, he1, h1⟩ :=
    exists_value_lower_bound_near_curve hLeadingApprox _ lam _ a ha (wt_iter_pderiv_one_le f lam μ hTop.1 k) (by rw [hGOne]; exact hGSpec)
  refine ⟨min kappaU kappaV, max c0 c1, min e0 e1, lt_min hKappaPos hKappaVPos, lt_of_le_of_lt (min_le_left _ _) hKappaUpper,
    le_max_of_le_left hc0, lt_min he0 he1, fun u v huv hWitness => ⟨?_, ?_⟩⟩
  · have hvPos4 : 0 < v := by linarith [le_max_left c0 c1]
    have hs := Real.rpow_pos_of_pos hvPos4 (lam : ℝ)
    have := h0 u v (huv.trans   (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le))
      (lt_of_le_of_lt (le_max_left _ _) hWitness)
    have hcast : (((μ - k *     lam : ℚ)) : ℝ) = (μ : ℝ) - k * lam := by push_cast; ring
    rw [hcast] at this
    exact le_trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_pos_of_pos hvPos4 _).le) this
  · have hvPos4 : 0 < v := by linarith [le_max_left c0 c1]
    have hs := Real.rpow_pos_of_pos hvPos4 (lam : ℝ)
    have := h1 u v (huv.trans   (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le))
      (lt_of_le_of_lt (le_max_right _ _) hWitness)
    have hcast : (((μ - k :     ℚ)) : ℝ) = (μ : ℝ) - k := by push_cast; ring
    rw [hcast] at this
    exact le_trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos hvPos4 _).le) this

end ArithmeticCore.Deduction2.BinaryValues2
