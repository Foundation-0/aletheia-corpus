import Ising.PaperII.Pressure.LeeYang.Torus

/-!
# Stage P2E: the Lee–Yang zeros of every torus, the folded values and the norm product

Paper II, section 7 (`07-yang-lee.tex`): prop:roots (lines 24-40), (eq:folded-measure)
(lines 79-85) and the norm product of lines 115-121, for every periodic cube (odd side
included) and every real field (zero field included).

* `p2E_QR_eval_pos`, `p2E_QR_eval_one_pos`: `Q_V(t, y) > 0` for `t > 0`, in particular
  `Q_V(1, y) > 0` (positivity of the partition function), for every real `K`;
* `p2E_zeros_ne_one`: `r_j(y) ≠ 1`; `p2E_prop_roots`: prop:roots as a whole;
* `p2E_fold_circle`, `p2E_fold_lt_one`, `p2E_folded_zeros`: (eq:folded-measure),
  `λ_j = cos²(θ_j/2) = (2 + r_j + r_j⁻¹)/4 = |1 + r_j|²/4 ∈ [0, 1)`;
* `p2E_QR_sq`, `p2E_W_sq`: the polynomial identities
  `Q_V(t, y)² = Π_j ((1 + t)² - 4 λ_j t)` and `R_V² = W_V(y, s)² = Π_j (1 - 4 λ_j s)`, over all
  `V` zeros with multiplicity (the real form of the norm identity (eq:fold) for every `L`: each
  zero `-1` contributes the factor `(1 + t)²`, resp. `1`);
* `p2E_factor_pos`, `p2E_norm_product`, `p2E_norm_product_zero_coupling`: for real `h`,
  `Q_V²/(1 + t)^{2V} = Π_j (1 - w λ_j)` with every factor positive, also at `w = 1`; at `y = 1`
  both sides are one.
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### Positivity and the zeros -/

/-- `Q_V(t, y) > 0` for real `t > 0` and every real `K` (`y = e^{-4K}`): a sum of positive
terms. -/
theorem p2E_QR_eval_pos (L : ℕ) [NeZero L] (K t : ℝ) (ht : 0 < t) :
    0 < (exAH_QR L K).eval t := by
  have h := exAH_field_partition L K (-(Real.log t) / 2)
  have h1 : Real.exp (-2 * (-(Real.log t) / 2)) = t := by
    rw [show -2 * (-(Real.log t) / 2) = Real.log t by ring, Real.exp_log ht]
  rw [h1] at h
  have hZ := exAH_Z_pos L K (-(Real.log t) / 2)
  rw [h] at hZ
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 hZ

/-- **`Q_V(1, y) > 0`** (positivity of the partition function at `h = 0`; `07`, lines 38-39),
for every real `K`. -/
theorem p2E_QR_eval_one_pos (L : ℕ) [NeZero L] (K : ℝ) : 0 < (exAH_QR L K).eval 1 := by
  exact p2E_QR_eval_pos L K 1 one_pos

/-- **prop:roots, second clause: `r_j(y) ≠ 1`.** No zero of `Q_V(·, y)` equals one (for every
real `K`, since `Q_V(1, y) > 0`). -/
theorem p2E_zeros_ne_one (L : ℕ) [NeZero L] (K : ℝ) : ∀ z ∈ exAH_zeros L K, z ≠ 1 := by
  intro z hz h1
  rw [exAH_zeros, mem_aroots] at hz
  have h4 := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (1 : ℝ) (exAH_QR L K)
  rw [map_one, ← h1, hz.2, Complex.coe_algebraMap] at h4
  have h5 : (exAH_QR L K).eval 1 = 0 := by exact_mod_cast h4.symm
  exact (p2E_QR_eval_one_pos L K).ne' h5

/-- **prop:roots (Lee–Yang zeros on a finite torus), (eq:leeyang).** For `K ≥ 0`
(`0 < y ≤ 1`), `Q_V(·, y)` has `V = L³` zeros counted with multiplicity, each of modulus one
and different from one. -/
theorem p2E_prop_roots (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    Multiset.card (exAH_zeros L K) = L ^ 3 ∧ ∀ z ∈ exAH_zeros L K, ‖z‖ = 1 ∧ z ≠ 1 := by
  exact ⟨exAH_zeros_card L K, fun z hz ↦
    ⟨exAH_zeros_norm L K hK z hz, p2E_zeros_ne_one L K z hz⟩⟩

/-! ### The folded values -/

/-- On the unit circle `(Re z)² + (Im z)² = 1`. -/
theorem p2E_circle_re_im (z : ℂ) (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have h := Complex.normSq_apply z
  rw [Complex.normSq_eq_norm_sq, hz] at h
  nlinarith

/-- **(eq:folded-measure) on the unit circle.** For `|z| = 1` with argument `θ`,
`λ = cos²(θ/2) = (2 + z + z⁻¹)/4 = |1 + z|²/4 ∈ [0, 1]`, where `λ = exAH_fold z`. -/
theorem p2E_fold_circle (z : ℂ) (hz : ‖z‖ = 1) :
    exAH_fold z = Real.cos (Complex.arg z / 2) ^ 2 ∧
      (exAH_fold z : ℂ) = (2 + z + z⁻¹) / 4 ∧
      exAH_fold z = ‖1 + z‖ ^ 2 / 4 ∧ 0 ≤ exAH_fold z ∧ exAH_fold z ≤ 1 := by
  have hn := p2E_circle_re_im z hz
  have hz2 : Complex.exp (Complex.arg z * Complex.I) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at h
  have hinv : z⁻¹ = (starRingEnd ℂ) z := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
    simp
  refine ⟨?_, ?_, ?_, (exAH_fold_mem_Icc z hz).1, (exAH_fold_mem_Icc z hz).2⟩
  · conv_lhs => rw [← hz2]
    exact exAH_fold_exp _
  · rw [hinv, add_assoc, Complex.add_conj, exAH_fold]
    push_cast
    ring
  · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, exAH_fold]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
    nlinarith

/-- A point of the unit circle other than `1` has folded value `λ < 1`. -/
theorem p2E_fold_lt_one (z : ℂ) (hz : ‖z‖ = 1) (h1 : z ≠ 1) : exAH_fold z < 1 := by
  have hn := p2E_circle_re_im z hz
  rcases (exAH_fold_mem_Icc z hz).2.lt_or_eq with h | h
  · exact h
  · exfalso
    rw [exAH_fold] at h
    have hre : z.re = 1 := by linarith
    have him : z.im = 0 := by
      have h2 : z.im ^ 2 = 0 := by
        rw [hre] at hn
        linarith
      exact (pow_eq_zero_iff two_ne_zero).1 h2
    exact h1 (Complex.ext (by simpa using hre) (by simpa using him))

/-- **(eq:folded-measure).** For `K ≥ 0` every zero `r_j = e^{iθ_j}` of `Q_V(·, y)` has
`λ_j = cos²(θ_j/2) = (2 + r_j + r_j⁻¹)/4 = |1 + r_j|²/4 ∈ [0, 1)`; the strict inequality
`λ_j < 1` is `r_j ≠ 1`. -/
theorem p2E_folded_zeros (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    ∀ z ∈ exAH_zeros L K,
      exAH_fold z = Real.cos (Complex.arg z / 2) ^ 2 ∧
        (exAH_fold z : ℂ) = (2 + z + z⁻¹) / 4 ∧
        exAH_fold z = ‖1 + z‖ ^ 2 / 4 ∧ exAH_fold z ∈ Set.Ico (0 : ℝ) 1 := by
  intro z hz
  have hn := exAH_zeros_norm L K hK z hz
  obtain ⟨h1, h2, h3, h4, -⟩ := p2E_fold_circle z hn
  exact ⟨h1, h2, h3, h4, p2E_fold_lt_one z hn (p2E_zeros_ne_one L K z hz)⟩

/-- The folded zeros lie in `[0, 1)`, for `K ≥ 0`. -/
theorem p2E_fold_mem_Ico (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    ∀ z ∈ exAH_zeros L K, 0 ≤ exAH_fold z ∧ exAH_fold z < 1 := by
  intro z hz
  have hn := exAH_zeros_norm L K hK z hz
  exact ⟨(exAH_fold_mem_Icc z hn).1, p2E_fold_lt_one z hn (p2E_zeros_ne_one L K z hz)⟩

/-! ### The norm product -/

/-- **The square of `Q_V` through the folded zeros.** For `K ≥ 0` and every `L`,
`Q_V(t, y)² = Π_{j=1}^V ((1 + t)² - 4 λ_j t)` in `ℝ[t]`, the product over all zeros with
multiplicity (for odd `V` the zero `-1` has `λ = 0` and contributes `(1 + t)²`). -/
theorem p2E_QR_sq (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    exAH_QR L K ^ 2 = ((exAH_zeros L K).map fun ζ ↦
      ((1 + X) ^ 2 - C (4 * exAH_fold ζ) * X : ℝ[X])).prod := by
  obtain ⟨Λ, -, -, hP, hfold⟩ := exAH_pair_factor (exAH_QR L K) (exAH_QR_monic L K)
    (fun z hz ↦ exAH_zeros_norm L K hK z (by
      rw [exAH_zeros, mem_aroots]
      exact ⟨(exAH_QR_monic L K).ne_zero, hz⟩))
    (p2E_QR_eval_one_pos L K).ne'
  have hmm : ((exAH_zeros L K).map fun ζ ↦ ((1 + X) ^ 2 - C (4 * exAH_fold ζ) * X : ℝ[X])) =
      ((exAH_zeros L K).map exAH_fold).map fun l ↦ ((1 + X) ^ 2 - C (4 * l) * X : ℝ[X]) := by
    rw [Multiset.map_map]
    rfl
  rw [hmm, exAH_zeros, hfold, Multiset.map_add, Multiset.map_add, Multiset.prod_add,
    Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]
  conv_lhs => rw [hP]
  have hpow : ((1 + X : ℝ[X]) ^ 2) ^ ((exAH_QR L K).natDegree % 2) =
      ((1 + X) ^ ((exAH_QR L K).natDegree % 2)) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  simp only [mul_zero, C_0, zero_mul, sub_zero]
  rw [hpow]
  generalize (1 + X : ℝ[X]) ^ ((exAH_QR L K).natDegree % 2) = A
  ring

/-- `Π_a (c f(a)) = c^{|s|} Π_a f(a)` over a multiset. -/
theorem p2E_ms_prod_const_mul {α R : Type*} [CommMonoid R] (s : Multiset α) (c : R)
    (f : α → R) : (s.map fun a ↦ c * f a).prod = c ^ Multiset.card s * (s.map f).prod := by
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]

/-- The value of `Q_V(t, y)²` at a real point: `Π_j ((1 + t)² - 4 λ_j t)`, for `K ≥ 0`. -/
theorem p2E_QR_sq_eval (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (t : ℝ) :
    (exAH_QR L K).eval t ^ 2 =
      ((exAH_zeros L K).map fun ζ ↦ (1 + t) ^ 2 - 4 * exAH_fold ζ * t).prod := by
  have h := congrArg (fun P : ℝ[X] ↦ P.eval t) (p2E_QR_sq L K hK)
  simp only [eval_pow, eval_multiset_prod, Multiset.map_map] at h
  rw [h]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun ζ _ ↦ ?_)
  simp

/-- The value of a reciprocal sum at a point `t ≠ -1` of a field:
`Σ_j w_j t^j (1 + t)^{N - 2j} = (1 + t)^N W(t/(1 + t)²)` for `deg W ≤ N/2`. -/
theorem p2E_recSum_eval {F : Type*} [Field F] (N : ℕ) (W : F[X]) (hW : W.natDegree ≤ N / 2)
    (t : F) (ht1 : 1 + t ≠ 0) :
    (exAH_recSum N W).eval t = (1 + t) ^ N * W.eval (t / (1 + t) ^ 2) := by
  rw [exAH_recSum, eval_finsetSum,
    eval_eq_sum_range' (lt_of_le_of_lt hW (Nat.lt_succ_self _)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2 : 2 * j ≤ N := by
    have := Finset.mem_range.1 hj
    omega
  have h3 : (1 + t) ^ N = (1 + t) ^ (N - 2 * j) * ((1 + t) ^ 2) ^ j := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  simp only [eval_mul, eval_pow, eval_add, eval_one, eval_X, eval_C]
  rw [h3, div_pow]
  field_simp

/-- **The norm identity (eq:fold) at real `y`, every `L`.** For `K ≥ 0`,
`R_V² = W_V(y, s)² = Π_{j=1}^V (1 - 4 λ_j s)` in `ℝ[s]`; with `ξ = (1 - y) s` and
`4 λ_j s = ξ α_j` this is `R_V² = Π_j (1 - ξ α_j) = N(1 - ξα)`. -/
theorem p2E_W_sq (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    p2E_WF L (exAE_y K) ^ 2 = ((exAH_zeros L K).map fun ζ ↦
      (1 - C (4 * exAH_fold ζ) * X : ℝ[X])).prod := by
  have hdegW : (p2E_WF L (exAE_y K)).natDegree ≤ L ^ 3 / 2 :=
    natDegree_map_le.trans (exAH_W_spec L).1
  have hdeg1 : (p2E_WF L (exAE_y K) ^ 2).natDegree ≤ 2 * L ^ 3 / 2 := by
    refine natDegree_pow_le.trans ?_
    omega
  have hdeg2 : ((exAH_zeros L K).map fun ζ ↦
      (1 - C (4 * exAH_fold ζ) * X : ℝ[X])).prod.natDegree ≤ 2 * L ^ 3 / 2 := by
    have h := exAH_fd_natDegree_prod_le ((exAH_zeros L K).map exAH_fold)
    rw [Multiset.map_map, Multiset.card_map, exAH_zeros_card] at h
    have h2 : 2 * L ^ 3 / 2 = L ^ 3 := by omega
    rw [h2]
    exact h
  have hdeg := (natDegree_sub_le _ _).trans (max_le hdeg1 hdeg2)
  refine sub_eq_zero.1 (exAH_fd_recSum_eq_zero (2 * L ^ 3) _ hdeg ?_)
  refine eq_zero_of_infinite_isRoot _ (Set.Infinite.mono ?_ (Set.Ioi_infinite (0 : ℝ)))
  intro t ht
  have ht0 : (0 : ℝ) < t := ht
  have ht1 : (1 : ℝ) + t ≠ 0 := by positivity
  have hQ := p2E_QF_eq_W L (exAE_y K) t ht1
  rw [p2E_QF_real] at hQ
  have hs : t / (1 + t) ^ 2 * (1 + t) ^ 2 = t := div_mul_cancel₀ _ (pow_ne_zero 2 ht1)
  have hfac : ((exAH_zeros L K).map fun ζ ↦ (1 + t) ^ 2 - 4 * exAH_fold ζ * t) =
      (exAH_zeros L K).map fun ζ ↦
        (1 + t) ^ 2 * (1 - 4 * exAH_fold ζ * (t / (1 + t) ^ 2)) := by
    refine Multiset.map_congr rfl fun ζ _ ↦ ?_
    field_simp
  have hsq := p2E_QR_sq_eval L K hK t
  rw [hfac, p2E_ms_prod_const_mul, exAH_zeros_card, ← pow_mul, hQ] at hsq
  have hev : ((exAH_zeros L K).map fun ζ ↦ (1 - C (4 * exAH_fold ζ) * X : ℝ[X])).prod.eval
      (t / (1 + t) ^ 2) =
      ((exAH_zeros L K).map fun ζ ↦ 1 - 4 * exAH_fold ζ * (t / (1 + t) ^ 2)).prod := by
    rw [eval_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun ζ _ ↦ ?_)
    simp
  change IsRoot _ t
  rw [IsRoot.def, p2E_recSum_eval _ _ hdeg t ht1, eval_sub, eval_pow, hev, mul_sub, ← hsq]
  ring

/-- **Each factor is positive for real `h`, also at `w = 1`** (`07`, lines 120-121): for
`K ≥ 0`, every real `h` and every zero, `1 - w λ_j > 0` with `w = sech² h`. -/
theorem p2E_factor_pos (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    ∀ ζ ∈ exAH_zeros L K, 0 < 1 - exAH_fold ζ / Real.cosh h ^ 2 := by
  intro ζ hζ
  obtain ⟨h0, h1⟩ := p2E_fold_mem_Ico L K hK ζ hζ
  have hc : 1 ≤ Real.cosh h ^ 2 := by nlinarith [Real.one_le_cosh h]
  have h2 : exAH_fold ζ / Real.cosh h ^ 2 ≤ exAH_fold ζ := div_le_self h0 hc
  linarith

/-- **The norm product at a real field** (`07`, lines 115-119). For `K ≥ 0`
(`0 < y ≤ 1`), every `L` and every real `h` (`h = 0` included), with `t = e^{-2h}` and
`w = sech² h`: `Q_V(t, y)²/(1 + t)^{2V} = Π_{j=1}^V (1 - w λ_j)`. -/
theorem p2E_norm_product (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    (exAH_QR L K).eval (Real.exp (-2 * h)) ^ 2 / (1 + Real.exp (-2 * h)) ^ (2 * L ^ 3) =
      ((exAH_zeros L K).map fun ζ ↦ 1 - exAH_fold ζ / Real.cosh h ^ 2).prod := by
  have ht1 : (0 : ℝ) < 1 + Real.exp (-2 * h) := by positivity
  have h2 : ((exAH_zeros L K).map fun ζ ↦
      (1 + Real.exp (-2 * h)) ^ 2 - 4 * exAH_fold ζ * Real.exp (-2 * h)) =
      (exAH_zeros L K).map fun ζ ↦
        (1 + Real.exp (-2 * h)) ^ 2 * (1 - exAH_fold ζ / Real.cosh h ^ 2) :=
    Multiset.map_congr rfl fun ζ _ ↦ exAH_fold_factor h (exAH_fold ζ)
  rw [p2E_QR_sq_eval L K hK, h2, p2E_ms_prod_const_mul, exAH_zeros_card, ← pow_mul,
    mul_div_cancel_left₀ _ (pow_pos ht1 _).ne']

/-- **The norm product extends to `y = 1` with both sides equal to one** (`07`, line 120). -/
theorem p2E_norm_product_zero_coupling (L : ℕ) [NeZero L] (h : ℝ) :
    (exAH_QR L 0).eval (Real.exp (-2 * h)) ^ 2 / (1 + Real.exp (-2 * h)) ^ (2 * L ^ 3) = 1 ∧
      ((exAH_zeros L 0).map fun ζ ↦ 1 - exAH_fold ζ / Real.cosh h ^ 2).prod = 1 := by
  have ht1 : (1 : ℝ) + Real.exp (-2 * h) ≠ 0 := by positivity
  constructor
  · rw [p2E_QR_zero_coupling, eval_pow, eval_add, eval_one, eval_X, ← pow_mul, mul_comm (L ^ 3) 2,
      div_self (pow_ne_zero _ ht1)]
  · have h0 : exAH_fold (-1) = 0 := by simp [exAH_fold]
    rw [p2E_zeros_zero_coupling, Multiset.map_replicate, h0, zero_div, sub_zero,
      Multiset.prod_replicate, one_pow]

end

end Ising3D
