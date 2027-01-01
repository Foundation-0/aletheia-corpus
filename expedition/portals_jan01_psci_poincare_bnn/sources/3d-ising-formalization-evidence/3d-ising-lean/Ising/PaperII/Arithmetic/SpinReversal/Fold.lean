import Ising.PaperII.Arithmetic.SpinReversal.Poly
import Ising.PaperII.Arithmetic.FoldedAlgebra.Roots
import Ising.PaperII.Pressure.LeeYang.Zeros

set_option autoImplicit false

/-!
# Paper II, stage P2N: spin reversal, the invariant `η` and the polynomials `C_{V,n}`

Source: Appendix G of the paper, l.89-116 (`appendices/G-dimensional-reduction.tex`).

* Spin reversal preserves every `p_i(S)`, `Q_V/(1 + t)^V` is invariant under `t ↦ 1/t`, and the
  factorization `(1 - t r)(1 - t/r) = (1 + t)² [1 - η (2 + r + 1/r)]` (`p2N_reversal`,
  `p2N_ratio_invariant`, `p2N_eta_quadratic`, `p2N_zero_factor`, G.09).
* The expansion of `-V⁻¹ log (Q_V/(1 + t)^V)` in `η` with the coefficients
  `C_{V,n} = (1/2V) Σ_j (2 + r_j + 1/r_j)^n` (`p2N_fold_log`, `p2N_CV_roots`, G.10).
* (eq:directional-C): `p2N_CV_transform`, `p2N_directional_C` (G.11).
-/

open Polynomial
open scoped PowerSeries

namespace Ising3D

/-! ### Spin reversal (G.09) -/

/-- (Appendix G l.89-90) "On the torus, spin reversal replaces `S` by its complement and preserves
every `p_i(S)`"; the number of elements changes to `V - |S|`. -/
theorem p2N_reversal {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)]
    (S : Finset (p2A_TorusSite N)) :
    (∀ i, p2N_pi (p2N_tu N) Sᶜ i = p2N_pi (p2N_tu N) S i) ∧ S.card ≤ ∏ i, N i ∧
      Sᶜ.card = ∏ i, N i - S.card := by
  have hc : Sᶜ.card = ∏ i, N i - S.card := by rw [Finset.card_compl, p2N_card_torus]
  have hle : S.card ≤ ∏ i, N i := by rw [← p2N_card_torus]; exact Finset.card_le_univ S
  refine ⟨fun i ↦ ?_, hle, hc⟩
  have h1 := p2N_boundary_torus N S i
  have h2 := p2N_boundary_torus N Sᶜ i
  have h3 : (Finset.univ.filter fun x : p2A_TorusSite N ↦ ¬(x ∈ Sᶜ ↔ x + p2N_tu N i ∈ Sᶜ)) =
      Finset.univ.filter fun x : p2A_TorusSite N ↦ ¬(x ∈ S ↔ x + p2N_tu N i ∈ S) := by
    refine Finset.filter_congr fun x _ ↦ ?_
    rw [Finset.mem_compl, Finset.mem_compl, not_iff_not]
    exact not_iff_not
  rw [h3, h1] at h2
  omega

/-- The coefficients of `Q_V(t, 𝐲)`: the sum of `∏ y_i^{p_i(S)}` over the `S` with `|S| = k`. -/
theorem p2N_Q_coeff {H : Type*} [AddCommGroup H] [DecidableEq H] {d : ℕ} (u : Fin d → H)
    (W : Finset H) {R : Type*} [CommRing R] (y : Fin d → R) (k : ℕ) :
    (p2N_Q u W (X : R[X]) fun i ↦ C (y i)).coeff k =
      ∑ S ∈ W.powerset.filter (fun S ↦ S.card = k), ∏ i, y i ^ p2N_pi u S i := by
  rw [p2N_Q, finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h1 : (∏ i, C (y i) ^ p2N_pi u S i : R[X]) = C (∏ i, y i ^ p2N_pi u S i) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun k _ ↦ (map_pow _ _ _).symm
  rw [h1, mul_comm, coeff_C_mul_X_pow]
  simp only [eq_comm]

/-- The coefficients of `Q_V(t, 𝐲)` on the torus are symmetric: `[t^{V-k}] Q_V = [t^k] Q_V`. -/
theorem p2N_QT_coeff_symm {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] {R : Type*} [CommRing R]
    (y : Fin d → R) (k : ℕ) (hk : k ≤ ∏ i, N i) :
    (p2N_QT N (X : R[X]) fun i ↦ C (y i)).coeff (∏ i, N i - k) =
      (p2N_QT N (X : R[X]) fun i ↦ C (y i)).coeff k := by
  rw [p2N_QT, p2N_Q_coeff, p2N_Q_coeff, Finset.powerset_univ]
  refine Finset.sum_bij' (fun S _ ↦ Sᶜ) (fun S _ ↦ Sᶜ) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have h := p2N_reversal N S
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    omega
  · intro S hS
    have h := p2N_reversal N S
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    omega
  · intro S _
    exact compl_compl S
  · intro S _
    exact compl_compl S
  · intro S _
    exact Finset.prod_congr rfl fun i _ ↦ by rw [(p2N_reversal N S).1 i]

/-- The coefficients of `Q_V(t, 𝐲)` on the torus vanish above the degree `V`. -/
theorem p2N_QT_coeff_gt {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] {R : Type*} [CommRing R]
    (y : Fin d → R) (k : ℕ) (hk : ∏ i, N i < k) :
    (p2N_QT N (X : R[X]) fun i ↦ C (y i)).coeff k = 0 := by
  rw [p2N_QT, p2N_Q_coeff, Finset.filter_eq_empty_iff.2, Finset.sum_empty]
  intro S _ hS
  have h := (p2N_reversal N S).2.1
  omega

/-- `Q_V(t, 𝐲)` has degree at most `V` and is reciprocal at `V`, over every commutative ring. -/
theorem p2N_QT_reflect {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] {R : Type*} [CommRing R]
    (y : Fin d → R) :
    (p2N_QT N (X : R[X]) fun i ↦ C (y i)).natDegree ≤ ∏ i, N i ∧
      (p2N_QT N (X : R[X]) fun i ↦ C (y i)).reflect (∏ i, N i) =
        p2N_QT N (X : R[X]) fun i ↦ C (y i) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ p2N_QT_coeff_gt N y k hk, ?_⟩
  ext k
  rw [coeff_reflect]
  rcases le_or_gt k (∏ i, N i) with hk | hk
  · rw [revAt_le hk, p2N_QT_coeff_symm N y k hk]
  · rw [revAt_eq_self_of_lt hk]

/-- Spin reversal for the polynomial: `Q_V(t, 𝐲) ∈ R[t]` is monic of degree `V = ∏ N_i`, has
constant term one and is reciprocal, for all values `y_i` in a commutative ring. -/
theorem p2N_QT_reciprocal {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] {R : Type*} [CommRing R]
    [Nontrivial R] (y : Fin d → R) :
    (p2N_QT N (X : R[X]) fun i ↦ C (y i)).Monic ∧
      (p2N_QT N (X : R[X]) fun i ↦ C (y i)).natDegree = ∏ i, N i ∧
      (p2N_QT N (X : R[X]) fun i ↦ C (y i)).coeff 0 = 1 ∧
      (p2N_QT N (X : R[X]) fun i ↦ C (y i)).reflect (∏ i, N i) =
        p2N_QT N (X : R[X]) fun i ↦ C (y i) := by
  obtain ⟨h1, h2⟩ := p2N_QT_reflect N y
  have h0 : (p2N_QT N (X : R[X]) fun i ↦ C (y i)).coeff 0 = 1 := p2N_Q_coeff_zero _ _ _
  have hV : (p2N_QT N (X : R[X]) fun i ↦ C (y i)).coeff (∏ i, N i) = 1 := by
    have h := p2N_QT_coeff_symm N y 0 (Nat.zero_le _)
    rw [Nat.sub_zero, h0] at h
    exact h
  have hd : (p2N_QT N (X : R[X]) fun i ↦ C (y i)).natDegree = ∏ i, N i :=
    natDegree_eq_of_le_of_coeff_ne_zero h1 (by rw [hV]; exact one_ne_zero)
  refine ⟨?_, hd, h0, h2⟩
  rw [Monic, leadingCoeff, hd, hV]

/-- (Appendix G l.90-93) "Its ratio to the independent-spin value `(1 + t)^V` is invariant under
`t ↦ t⁻¹`", at all points `t ≠ 0`, `y_i` of a field. -/
theorem p2N_ratio_invariant {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] {F : Type*} [Field F]
    (t : F) (ht : t ≠ 0) (y : Fin d → F) :
    p2N_QT N t⁻¹ y / (1 + t⁻¹) ^ (∏ i, N i) = p2N_QT N t y / (1 + t) ^ (∏ i, N i) := by
  have h1 : p2N_QT N t⁻¹ y * t ^ (∏ i, N i) = p2N_QT N t y := by
    rw [p2N_QT, p2N_QT, p2N_Q, p2N_Q, Finset.powerset_univ, Finset.sum_mul]
    refine Finset.sum_bij' (fun S _ ↦ Sᶜ) (fun S _ ↦ Sᶜ) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_univ _) (fun S _ ↦ compl_compl S) (fun S _ ↦ compl_compl S) ?_
    intro S _
    obtain ⟨h1, h2, h3⟩ := p2N_reversal N S
    have h5 : ∏ i, y i ^ p2N_pi (p2N_tu N) Sᶜ i = ∏ i, y i ^ p2N_pi (p2N_tu N) S i :=
      Finset.prod_congr rfl fun i _ ↦ by rw [h1 i]
    rw [h3, h5]
    have h4 : t ^ (∏ i, N i) = t ^ S.card * t ^ (∏ i, N i - S.card) := by
      rw [← pow_add, Nat.add_sub_cancel' h2]
    rw [h4, inv_pow]
    field_simp
  have h2 : (1 + t⁻¹) ^ (∏ i, N i) * t ^ (∏ i, N i) = (1 + t) ^ (∏ i, N i) := by
    rw [← mul_pow, add_mul, one_mul, inv_mul_cancel₀ ht, add_comm]
  rw [← h1, ← h2, mul_div_mul_right _ _ (pow_ne_zero _ ht)]

/-- (Appendix G l.92-97) `η = t/(1 + t)²` takes the same value at `t` and `t⁻¹`, and "the two
reciprocal fugacities satisfy `η t² + (2η - 1) t + η = 0`"; conversely the solutions of this
equation are `t` and `t⁻¹`. For `t = e^{-2h}`, `η = 1/(4 cosh² h)`. -/
theorem p2N_eta_quadratic :
    (∀ {F : Type*} [Field F] (t : F), t ≠ 0 → 1 + t ≠ 0 →
      t⁻¹ / (1 + t⁻¹) ^ 2 = t / (1 + t) ^ 2 ∧
      ∀ x : F, t / (1 + t) ^ 2 * x ^ 2 + (2 * (t / (1 + t) ^ 2) - 1) * x + t / (1 + t) ^ 2 = 0 ↔
        x = t ∨ x = t⁻¹) ∧
    ∀ h : ℝ, Real.exp (-2 * h) / (1 + Real.exp (-2 * h)) ^ 2 = p2N_eta h := by
  refine ⟨fun {F} _ t ht ht1 ↦ ⟨?_, fun x ↦ ?_⟩, fun h ↦ ?_⟩
  · have h1 : 1 + t⁻¹ = (1 + t) / t := by field_simp; ring
    rw [h1]
    field_simp
  · have h1 : t / (1 + t) ^ 2 * x ^ 2 + (2 * (t / (1 + t) ^ 2) - 1) * x + t / (1 + t) ^ 2 =
        (x - t) * (t * x - 1) / (1 + t) ^ 2 := by
      field_simp
      ring
    rw [h1, div_eq_zero_iff, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (eq_inv_of_mul_eq_one_right h)
      · exact absurd h (pow_ne_zero _ ht1)
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (by rw [h, mul_inv_cancel₀ ht]))
  · rw [p2N_eta, Real.cosh_eq]
    have h1 : Real.exp (-2 * h) = Real.exp (-h) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have h2 : Real.exp h * Real.exp (-h) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 := Real.exp_pos h
    have h4 := Real.exp_pos (-h)
    rw [h1, div_eq_div_iff (by positivity) (by positivity)]
    have h5 : 1 + Real.exp (-h) ^ 2 = Real.exp (-h) * (Real.exp h + Real.exp (-h)) := by
      linear_combination -h2
    rw [h5]
    ring

/-- (Appendix G l.98-102) "For any zero `r_j` of `Q_V(t, 𝐲)` in the fugacity plane",
`(1 - t r_j)(1 - t r_j⁻¹) = (1 + t)² [1 - η (2 + r_j + r_j⁻¹)]`, `η = t/(1 + t)²`; the zeros are
not zero, so `r_j⁻¹` makes sense. -/
theorem p2N_zero_factor {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] {F : Type*} [Field F]
    (y : Fin d → F) (r : F) (hr : p2N_QT N r y = 0) (t : F) (ht : 1 + t ≠ 0) :
    r ≠ 0 ∧ (1 - t * r) * (1 - t * r⁻¹) =
      (1 + t) ^ 2 * (1 - t / (1 + t) ^ 2 * (2 + r + r⁻¹)) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    have h1 : p2N_QT N (0 : F) y = 1 := by
      rw [p2N_QT, p2N_Q, Finset.sum_eq_single ∅]
      · simp [p2N_pi_empty]
      · intro S _ hS
        rw [zero_pow (Finset.card_ne_zero.2 (Finset.ne_empty_iff_nonempty.1 hS)), zero_mul]
      · exact fun h ↦ absurd (Finset.empty_mem_powerset _) h
    rw [h1] at hr
    exact one_ne_zero hr
  refine ⟨hr0, ?_⟩
  field_simp
  ring

/-! ### The expansion in `η` (G.10) -/

/-- The expansion of `Q_V` in the reciprocal basis, over `ℤ[𝐲]`. -/
theorem p2N_W_recSum {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    (p2N_W N).natDegree ≤ (∏ i, N i) / 2 ∧ (p2N_W N).coeff 0 = 1 ∧
      exAH_recSum (∏ i, N i) (p2N_W N) = p2N_QTX N := by
  obtain ⟨h1, h2⟩ := p2N_QT_reflect N (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℤ)
  obtain ⟨h3, h4, h5⟩ := exAH_recW_spec (∏ i, N i) (p2N_QTX N) h1 h2
  exact ⟨h3, h4.trans (p2N_QTX_coeff_zero N), h5⟩

/-- The polynomial `W_V(η, 𝐲)`: degree at most `V/2`, constant term one, and
`Q_V(t, 𝐲) = (1 + t)^V W_V(t/(1 + t)², 𝐲)`, written without division as
`Q_V = Σ_j w_j t^j (1 + t)^{V-2j}`. -/
theorem p2N_W_spec {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    (p2N_W N).natDegree ≤ (∏ i, N i) / 2 ∧ (p2N_W N).coeff 0 = 1 ∧
      p2N_QTX N = ∑ j ∈ Finset.range ((∏ i, N i) / 2 + 1),
        C ((p2N_W N).coeff j) * X ^ j * (1 + X) ^ ((∏ i, N i) - 2 * j) := by
  obtain ⟨h1, h2, h3⟩ := p2N_W_recSum N
  exact ⟨h1, h2, h3.symm⟩

/-- `H_m[∏_a (1 - a t)] = -Σ_a a^m` for `m ≥ 1`. -/
theorem p2N_H_prod {R : Type*} [CommRing R] (s : Multiset R) (m : ℕ) (hm : 1 ≤ m) :
    p2B_H (s.map fun a ↦ (1 - C a * X : R[X])).prod m = -(s.map fun a ↦ a ^ m).sum := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  set P : R[X] := (s.map fun a ↦ (1 - C a * X : R[X])).prod with hP
  have h0 : P.coeff 0 = 1 := by
    rw [hP, coeff_zero_eq_eval_zero, eval_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun x hx ↦ ?_
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
    simp
  have h1 := p2C_mx_prod_linear s
  have h2 : p2B_logDer P =
      PowerSeries.X * -PowerSeries.mk fun k ↦ (s.map fun a ↦ a ^ (k + 1)).sum := by
    symm
    apply p2B_logDer_unique P h0
    rw [Polynomial.coe_mul, Polynomial.coe_X, ← PowerSeries.derivative_coe, h1]
    ring
  rw [p2B_H, h2, PowerSeries.coeff_succ_X_mul, map_neg, PowerSeries.coeff_mk]

/-- Substitution of a series without constant term preserves the constant term one. -/
theorem p2N_subst_constantCoeff {R : Type*} [CommRing R] (f a : R⟦X⟧)
    (hf : PowerSeries.constantCoeff f = 1) (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.constantCoeff (f.subst a : R⟦X⟧) = 1 := by
  have h1 := p2C_coeff_subst_congr (f := f) (g := (1 : R⟦X⟧)) ha 0 fun k hk ↦ by
    rw [Nat.le_zero.1 hk, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one]
  have h2 : ((1 : R⟦X⟧).subst a : R⟦X⟧) = 1 := by
    rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' ha), map_one]
  rw [h2] at h1
  have h3 : PowerSeries.coeff 0 (1 : R⟦X⟧) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one]
  exact (PowerSeries.coeff_zero_eq_constantCoeff_apply (f.subst a : R⟦X⟧)).symm.trans
    (h1.trans h3)

/-- `W(s(t)) (1 + t)^V = Σ_j w_j t^j (1 + t)^{V-2j}` with `s(t) = t/(1 + t)²`, as formal series. -/
theorem p2N_recSum_subst {R : Type*} [CommRing R] (V : ℕ) (W : R[X]) (hW : W.natDegree ≤ V / 2) :
    ((W : R⟦X⟧).subst (p2C_sSer R) : R⟦X⟧) * (1 + PowerSeries.X) ^ V =
      ((exAH_recSum V W : R[X]) : R⟦X⟧) := by
  have hs : PowerSeries.HasSubst (p2C_sSer R) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (p2C_sSer_constantCoeff R)
  have h1 : ((W : R⟦X⟧).subst (p2C_sSer R) : R⟦X⟧) = aeval (p2C_sSer R) W := by
    rw [← PowerSeries.coe_substAlgHom hs]
    exact PowerSeries.substAlgHom_coe hs W
  rw [h1, aeval_eq_sum_range' (lt_of_le_of_lt hW (Nat.lt_succ_self _)), Finset.sum_mul, exAH_recSum,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2 : V = 2 * j + (V - 2 * j) := by
    have := Finset.mem_range.1 hj
    omega
  rw [map_mul, map_mul, map_pow, map_pow, map_add, map_one,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X, Polynomial.coe_C]
  conv_lhs => rw [hj2]
  rw [pow_add, pow_mul, PowerSeries.smul_eq_C_mul]
  have h2 := p2C_sSer_rel R
  calc PowerSeries.C (W.coeff j) * p2C_sSer R ^ j *
        (((1 + PowerSeries.X) ^ 2) ^ j * (1 + PowerSeries.X) ^ (V - 2 * j))
      = PowerSeries.C (W.coeff j) * (p2C_sSer R * (1 + PowerSeries.X) ^ 2) ^ j *
          (1 + PowerSeries.X) ^ (V - 2 * j) := by
        rw [mul_pow]
        ring
    _ = _ := by rw [h2]

/-- `log (Q/(1 + t)^V)` for `Q = (1 + t)^V W(t/(1 + t)²)` is the substitution `η = t/(1 + t)²` in
`log W(η)`. -/
theorem p2N_log_recSum {A : Type*} [CommRing A] [Algebra ℚ A] (V : ℕ) (W : A[X])
    (hW : W.natDegree ≤ V / 2) (h0 : W.coeff 0 = 1) (q : ℚ) :
    -(q • (PowerSeries.logOf ((exAH_recSum V W : A[X]) : A⟦X⟧) - (V : ℚ) • PowerSeries.log A)) =
      ((-(q • PowerSeries.logOf (W : A⟦X⟧))).subst (p2C_sSer A) : A⟦X⟧) := by
  have hs := p2C_sSer_constantCoeff A
  have hW0 : PowerSeries.constantCoeff (W : A⟦X⟧) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, h0]
  have hc1 : PowerSeries.constantCoeff ((W : A⟦X⟧).subst (p2C_sSer A) : A⟦X⟧) = 1 :=
    p2N_subst_constantCoeff _ _ hW0 hs
  have hc2 : PowerSeries.constantCoeff (1 + PowerSeries.X : A⟦X⟧) = 1 := by
    rw [map_add, map_one, PowerSeries.constantCoeff_X, add_zero]
  rw [← p2N_recSum_subst V W hW, p2C_logOf_mul hc1 (by rw [map_pow, hc2, one_pow]),
    p2C_logOf_pow hc2, PowerSeries.logOf_one_add_X, ← p2C_logOf_subst hW0 hs]
  have h5 : ((V : ℕ) : A) • PowerSeries.log A = ((V : ℕ) : ℚ) • PowerSeries.log A := by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  rw [h5, add_sub_cancel_right]
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hs
  rw [← PowerSeries.coe_substAlgHom hsub, map_neg]
  congr 1
  exact (AlgHom.map_smul_of_tower _ _ _).symm

/-- `C_{V,n} = -V⁻¹ H_n[W_V]`. -/
theorem p2N_CV_eq_H {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (n : ℕ) :
    p2N_CV N n = -(((∏ i, N i : ℕ) : ℚ)⁻¹ • p2B_H ((p2N_W N).map (p2N_toQ d)) n) := by
  have h0 : ((p2N_W N).map (p2N_toQ d)).coeff 0 = 1 := by
    rw [coeff_map, (p2N_W_recSum N).2.1, map_one]
  rw [p2N_CV, ← p2B_coeff_log _ h0, smul_smul, div_eq_mul_inv, mul_comm]

/-- `Σ_{n ≥ 1} (C_{V,n}/n) η^n = -V⁻¹ log W_V(η)`. -/
theorem p2N_CV_series {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    (PowerSeries.mk fun n ↦ if n = 0 then 0 else ((n : ℚ)⁻¹) • p2N_CV N n) =
      -(((∏ i, N i : ℕ) : ℚ)⁻¹ • PowerSeries.logOf
        (((p2N_W N).map (p2N_toQ d) : (MvPolynomial (Fin d) ℚ)[X]) :
          (MvPolynomial (Fin d) ℚ)⟦X⟧)) := by
  have h0 : ((p2N_W N).map (p2N_toQ d)).coeff 0 = 1 := by
    rw [coeff_map, (p2N_W_recSum N).2.1, map_one]
  rw [p2B_log_eq _ h0]
  ext1 n
  rw [PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_smul, PowerSeries.coeff_mk, p2N_CV_eq_H]
  split_ifs with hn
  · rw [hn, p2B_H_zero, smul_zero, smul_zero, neg_zero]
  · rw [smul_neg, smul_comm]

/-- (Appendix G l.103-109), first line: as formal series in `t` over `ℚ[𝐲]`,
`-V⁻¹ log (Q_V(t, 𝐲)/(1 + t)^V) = Σ_{n ≥ 1} (η^n/n) C_{V,n}` with `η = t/(1 + t)²`
(`p2C_sSer`); `log (Q_V/(1 + t)^V)` is `log Q_V - V log(1 + t)`. -/
theorem p2N_fold_log {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    -(((∏ i, N i : ℕ) : ℚ)⁻¹ •
        (PowerSeries.logOf (((p2N_QTX N).map (p2N_toQ d) : (MvPolynomial (Fin d) ℚ)[X]) :
            (MvPolynomial (Fin d) ℚ)⟦X⟧) -
          ((∏ i, N i : ℕ) : ℚ) • PowerSeries.log (MvPolynomial (Fin d) ℚ))) =
      ((PowerSeries.mk fun n ↦ if n = 0 then 0 else ((n : ℚ)⁻¹) • p2N_CV N n).subst
        (p2C_sSer (MvPolynomial (Fin d) ℚ)) : (MvPolynomial (Fin d) ℚ)⟦X⟧) := by
  obtain ⟨h1, h2, h3⟩ := p2N_W_recSum N
  have hQ : (p2N_QTX N).map (p2N_toQ d) =
      exAH_recSum (∏ i, N i) ((p2N_W N).map (p2N_toQ d)) := by
    rw [← h3]
    simp only [exAH_recSum, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, coeff_map]
  rw [p2N_CV_series, hQ]
  exact p2N_log_recSum _ _ (natDegree_map_le.trans h1) (by rw [coeff_map, h2, map_one]) _

/-- A monic reciprocal polynomial with constant term one that splits is `∏_r (1 - r t)` and
`∏_r (1 - t/r)` over its roots `r`, and no root is zero. -/
theorem p2N_prod_roots {F : Type*} [Field F] (P : F[X]) (hm : P.Monic) (h0 : P.coeff 0 = 1)
    (hr : P.reverse = P) (hs : P.Splits) :
    (∀ r ∈ P.roots, r ≠ 0) ∧ P = (P.roots.map fun r ↦ (1 - C r * X : F[X])).prod ∧
      P = (P.roots.map fun r ↦ (1 - C r⁻¹ * X : F[X])).prod := by
  have hne : ∀ r ∈ P.roots, r ≠ 0 := by
    rintro r hr0 rfl
    have h := (mem_roots'.1 hr0).2
    rw [IsRoot.def, ← coeff_zero_eq_eval_zero, h0] at h
    exact one_ne_zero h
  have hP := hs.eq_prod_roots_of_monic hm
  refine ⟨hne, ?_, ?_⟩
  · rw [← p2C_reverse_prod, ← hP, hr]
  · have h2 : P.roots.map (fun r ↦ (X - C r : F[X])) =
        P.roots.map (fun r ↦ C (-r) * (1 - C r⁻¹ * X : F[X])) := by
      refine Multiset.map_congr rfl fun r hr ↦ ?_
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ (hne r hr)]
      simp only [C_neg, C_1]
      ring
    have h3 : (P.roots.map fun r ↦ (C (-r) : F[X])).prod = 1 := by
      have h := hs.eval_eq_prod_roots_of_monic hm 0
      rw [← coeff_zero_eq_eval_zero, h0] at h
      have h4 : (P.roots.map fun r ↦ -r).prod = 1 := by
        rw [h]
        exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ (zero_sub r).symm)
      have h5 := congrArg (C : F →+* F[X]) h4
      rw [← Multiset.prod_hom, Multiset.map_map, C_1] at h5
      exact h5
    conv_lhs => rw [hP, h2, Multiset.prod_map_mul, h3, one_mul]

/-- `P(t)² = ∏_r ((1 + t)² - (2 + r + r⁻¹) t)` over the roots `r` of a monic reciprocal polynomial
with constant term one that splits. -/
theorem p2N_sq_roots {F : Type*} [Field F] (P : F[X]) (hm : P.Monic) (h0 : P.coeff 0 = 1)
    (hr : P.reverse = P) (hs : P.Splits) (t : F) :
    P.eval t ^ 2 = (P.roots.map fun r ↦ (1 + t) ^ 2 - (2 + r + r⁻¹) * t).prod := by
  obtain ⟨hne, h1, h2⟩ := p2N_prod_roots P hm h0 hr hs
  have e1 : P.eval t = (P.roots.map fun r ↦ 1 - r * t).prod := by
    conv_lhs => rw [h1, eval_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ ?_)
    simp
  have e2 : P.eval t = (P.roots.map fun r ↦ 1 - r⁻¹ * t).prod := by
    conv_lhs => rw [h2, eval_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ ?_)
    simp
  rw [sq]
  nth_rewrite 1 [e1]
  rw [e2, ← Multiset.prod_map_mul]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr ↦ ?_)
  have := hne r hr
  field_simp
  ring

/-- If `P = (1 + t)^V W(t/(1 + t)²)` is monic of degree `V`, reciprocal, with constant term one and
splits with roots `r`, then `W(η)² = ∏_r (1 - (2 + r + r⁻¹) η)`. -/
theorem p2N_W_sq {F : Type*} [Field F] [Infinite F] (V : ℕ) (P W : F[X]) (hm : P.Monic)
    (hd : P.natDegree = V) (h0 : P.coeff 0 = 1) (hr : P.reverse = P) (hs : P.Splits)
    (hW : W.natDegree ≤ V / 2) (hrec : exAH_recSum V W = P) :
    W ^ 2 = (P.roots.map fun r ↦ (1 - C (2 + r + r⁻¹) * X : F[X])).prod := by
  have hcard : Multiset.card P.roots = V := by rw [← hs.natDegree_eq_card_roots, hd]
  have hd1 : (W ^ 2).natDegree ≤ 2 * V / 2 := by
    rw [Nat.mul_div_cancel_left _ two_pos]
    refine natDegree_pow_le.trans ?_
    omega
  have hd2 : (P.roots.map fun r ↦ (1 - C (2 + r + r⁻¹) * X : F[X])).prod.natDegree ≤
      2 * V / 2 := by
    rw [Nat.mul_div_cancel_left _ two_pos, ← hcard]
    refine (natDegree_multiset_prod_le _).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _ 1 ?_).trans ?_
    · intro x hx
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hx
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_one]
        exact Nat.zero_le _
      · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    · rw [Multiset.card_map, smul_eq_mul, mul_one]
  refine exAH_recSum_injective (2 * V) _ _ hd1 hd2 ?_
  refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (-1 : F)).infinite_compl.mono ?_)
  intro t ht
  have ht1 : 1 + t ≠ 0 := fun h ↦ ht (by
    rw [Set.mem_singleton_iff]
    linear_combination h)
  change eval t _ = eval t _
  have h2 := p2E_recSum_eval V W hW t ht1
  rw [hrec] at h2
  rw [p2E_recSum_eval _ _ hd1 t ht1, p2E_recSum_eval _ _ hd2 t ht1, eval_pow, pow_mul',
    ← mul_pow, ← h2, p2N_sq_roots P hm h0 hr hs t, eval_multiset_prod, Multiset.map_map,
    ← pow_mul, mul_comm V 2, pow_mul, ← hcard, ← p2E_ms_prod_const_mul]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ ?_)
  simp only [Function.comp_apply, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  field_simp

/-- `2 H_n[W] = -Σ_r (2 + r + r⁻¹)^n` in the situation of `p2N_W_sq`. -/
theorem p2N_H_W {F : Type*} [Field F] [Infinite F] (V : ℕ) (P W : F[X]) (hm : P.Monic)
    (hd : P.natDegree = V) (h0 : P.coeff 0 = 1) (hr : P.reverse = P) (hs : P.Splits)
    (hW : W.natDegree ≤ V / 2) (hW0 : W.coeff 0 = 1) (hrec : exAH_recSum V W = P) (n : ℕ)
    (hn : 1 ≤ n) : 2 * p2B_H W n = -(P.roots.map fun r ↦ (2 + r + r⁻¹) ^ n).sum := by
  have h1 := p2N_W_sq V P W hm hd h0 hr hs hW hrec
  have h2 := p2N_H_prod (P.roots.map fun r ↦ 2 + r + r⁻¹) n hn
  rw [Multiset.map_map, Multiset.map_map] at h2
  have h3 : p2B_H (W ^ 2) n = 2 * p2B_H W n := by
    rw [sq, p2B_H, p2B_logDer_mul W W hW0 hW0, map_add, two_mul]
    rfl
  rw [← h3, h1]
  exact h2

/-- The data of `Q_V(t, 𝐲)` over a field, in the form used by the lemmas on roots. -/
theorem p2N_QT_field {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] {F : Type*} [Field F]
    (y : Fin d → F) :
    (p2N_QT N (X : F[X]) fun i ↦ C (y i)).reverse = p2N_QT N (X : F[X]) fun i ↦ C (y i) := by
  have h := p2N_QT_reciprocal N y
  rw [reverse, h.2.1, h.2.2.2]

/-- The polynomial `W_V` at a point `𝐲` of a field. -/
theorem p2N_W_field {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] {F : Type*} [Field F]
    [Algebra ℚ F] (y : Fin d → F) :
    (((p2N_W N).map (p2N_toQ d)).map (MvPolynomial.aeval (R := ℚ) y).toRingHom).natDegree ≤
        (∏ i, N i) / 2 ∧
      (((p2N_W N).map (p2N_toQ d)).map (MvPolynomial.aeval (R := ℚ) y).toRingHom).coeff 0 = 1 ∧
      exAH_recSum (∏ i, N i)
          (((p2N_W N).map (p2N_toQ d)).map (MvPolynomial.aeval (R := ℚ) y).toRingHom) =
        p2N_QT N (X : F[X]) fun i ↦ C (y i) := by
  obtain ⟨h1, h2, h3⟩ := p2N_W_recSum N
  refine ⟨natDegree_map_le.trans (natDegree_map_le.trans h1), ?_, ?_⟩
  · rw [coeff_map, coeff_map, h2, map_one, map_one]
  · have h4 : p2N_QT N (X : F[X]) (fun i ↦ C (y i)) =
        ((p2N_QTX N).map (p2N_toQ d)).map (MvPolynomial.aeval (R := ℚ) y).toRingHom := by
      rw [Polynomial.map_map, p2N_QTX_map]
      congr 1
      funext i
      rw [RingHom.comp_apply, p2N_toQ, MvPolynomial.map_X]
      exact congrArg C (MvPolynomial.aeval_X y i).symm
    rw [h4, ← h3]
    simp only [exAH_recSum, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, coeff_map]

/-- (Appendix G l.103-109), second line: `C_{V,n} = (1/2V) Σ_{j=1}^{V} (2 + r_j + r_j⁻¹)^n`, the sum
running over the zeros `r_j` of `Q_V(t, 𝐲)`, counted with multiplicity, in any field `F` of
characteristic zero with elements `y_1, …, y_d` over which `Q_V` splits (a splitting field over
`ℚ(𝐲)`, or `ℂ` and complex values of `𝐲`). There are `V` zeros. -/
theorem p2N_CV_roots {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] {F : Type*} [Field F]
    [CharZero F] [Algebra ℚ F] (y : Fin d → F)
    (hs : (p2N_QT N (X : F[X]) fun i ↦ C (y i)).Splits) (n : ℕ) (hn : 1 ≤ n) :
    Multiset.card (p2N_QT N (X : F[X]) fun i ↦ C (y i)).roots = ∏ i, N i ∧
      MvPolynomial.aeval y (p2N_CV N n) = (2 * ((∏ i, N i : ℕ) : F))⁻¹ *
        ((p2N_QT N (X : F[X]) fun i ↦ C (y i)).roots.map fun r ↦ (2 + r + r⁻¹) ^ n).sum := by
  obtain ⟨hm, hd, h0, -⟩ := p2N_QT_reciprocal N y
  obtain ⟨hW1, hW2, hW3⟩ := p2N_W_field N y
  have hcard : Multiset.card (p2N_QT N (X : F[X]) fun i ↦ C (y i)).roots = ∏ i, N i := by
    rw [← hs.natDegree_eq_card_roots, hd]
  refine ⟨hcard, ?_⟩
  have hV : ((∏ i, N i : ℕ) : F) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ NeZero.ne (N i)
  have h1 := p2N_H_W (∏ i, N i) _ _ hm hd h0 (p2N_QT_field N y) hs hW1 hW2 hW3 n hn
  have h2 : ((p2N_W N).map (p2N_toQ d)).coeff 0 = 1 := by
    rw [coeff_map, (p2N_W_recSum N).2.1, map_one]
  rw [p2B_H_map _ _ h2] at h1
  have h3 : MvPolynomial.aeval y (p2N_CV N n) =
      -(((∏ i, N i : ℕ) : F)⁻¹ * (MvPolynomial.aeval (R := ℚ) y).toRingHom
        (p2B_H ((p2N_W N).map (p2N_toQ d)) n)) := by
    rw [p2N_CV_eq_H, map_neg, map_smul, Algebra.smul_def, map_inv₀, map_natCast]
    rfl
  rw [h3, mul_inv, ← neg_eq_iff_eq_neg.2 h1]
  field_simp

/-! ### (eq:directional-C) (G.11) -/

/-- `Σ_r (2 + r + r⁻¹)^n = V binom(2n, n) - 2 Σ_{m=1}^n binom(2n, n+m) H_m[P]` for the roots of a
monic reciprocal polynomial `P` of degree `V` with constant term one that splits. -/
theorem p2N_power_sum {F : Type*} [Field F] (V : ℕ) (P : F[X]) (hm : P.Monic)
    (hd : P.natDegree = V) (h0 : P.coeff 0 = 1) (hr : P.reverse = P) (hs : P.Splits) (n : ℕ) :
    (P.roots.map fun r ↦ (2 + r + r⁻¹) ^ n).sum = (V : F) * (Nat.choose (2 * n) n : F) -
      2 * ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : F) * p2B_H P m := by
  obtain ⟨hne, h1, h2⟩ := p2N_prod_roots P hm h0 hr hs
  have hcard : Multiset.card P.roots = V := by rw [← hs.natDegree_eq_card_roots, hd]
  have h3 : ∀ m ∈ Finset.Icc 1 n, (P.roots.map fun r ↦ r ^ m + r⁻¹ ^ m).sum =
      -2 * p2B_H P m := by
    intro m hm1
    have hm2 := (Finset.mem_Icc.1 hm1).1
    have e1 := p2N_H_prod P.roots m hm2
    have e2 := p2N_H_prod (P.roots.map fun r ↦ r⁻¹) m hm2
    rw [← h1] at e1
    rw [Multiset.map_map, Multiset.map_map] at e2
    have e3 : p2B_H P m = -(P.roots.map fun r ↦ r⁻¹ ^ m).sum := by
      conv_lhs => rw [h2]
      exact e2
    rw [Multiset.sum_map_add]
    linear_combination e1 + e3
  have h4 : P.roots.map (fun r ↦ (2 + r + r⁻¹) ^ n) = P.roots.map fun r ↦
      ((Nat.choose (2 * n) n : F) +
        ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : F) * (r ^ m + r⁻¹ ^ m)) := by
    refine Multiset.map_congr rfl fun r hr1 ↦ ?_
    rw [p2C_binomial_fold r r⁻¹ (mul_inv_cancel₀ (hne r hr1)) n,
      Nat.centralBinom_eq_two_mul_choose]
  have h5 : (P.roots.map fun r ↦ ∑ m ∈ Finset.Icc 1 n,
      (Nat.choose (2 * n) (n + m) : F) * (r ^ m + r⁻¹ ^ m)).sum =
      ∑ m ∈ Finset.Icc 1 n, (P.roots.map fun r ↦
        (Nat.choose (2 * n) (n + m) : F) * (r ^ m + r⁻¹ ^ m)).sum :=
    Multiset.sum_map_sum_map P.roots (Finset.Icc 1 n).val
  rw [h4, Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul,
    h5, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m hm1 ↦ ?_
  rw [Multiset.sum_map_mul_left, h3 m hm1]
  ring

/-- "Expanding the `n`th power in `r_j`" (Appendix G l.110): on every torus
`C_{V,n} = ½ binom(2n, n) - V⁻¹ Σ_{m=1}^{n} binom(2n, n+m) [t^m] (t ∂_t Q_V/Q_V)`. -/
theorem p2N_CV_transform {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (n : ℕ) (hn : 1 ≤ n) :
    p2N_CV N n = MvPolynomial.C ((Nat.choose (2 * n) n : ℚ) / 2) -
      ((∏ i, N i : ℕ) : ℚ)⁻¹ • ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose (2 * n) (n + m) : MvPolynomial (Fin d) ℚ) *
          p2N_toQ d (p2B_H (p2N_QTX N) m) := by
  set E := p2N_E d
  let F := AlgebraicClosure E
  let y : Fin d → F := fun i ↦ algebraMap E F (p2N_yE d i)
  have hinj : Function.Injective (MvPolynomial.aeval (R := ℚ) y) := by
    have h1 : (MvPolynomial.aeval (R := ℚ) y).toRingHom =
        (algebraMap E F).comp (algebraMap (MvPolynomial (Fin d) ℚ) E) := by
      refine MvPolynomial.ringHom_ext (fun q ↦ ?_) fun i ↦ ?_
      · change MvPolynomial.aeval y (MvPolynomial.C q) = _
        rw [MvPolynomial.aeval_C]
        exact (congrFun (congrArg DFunLike.coe (RingHom.ext_rat (algebraMap ℚ F)
          (((algebraMap E F).comp (algebraMap (MvPolynomial (Fin d) ℚ) E)).comp
            MvPolynomial.C))) q)
      · change MvPolynomial.aeval y (MvPolynomial.X i) = _
        rw [MvPolynomial.aeval_X, RingHom.comp_apply]
        change algebraMap E F (p2N_yE d i) = _
        rw [p2N_yE, p2N_emb, RingHom.comp_apply, p2N_toQ, MvPolynomial.map_X]
    have h2 : Function.Injective (MvPolynomial.aeval (R := ℚ) y).toRingHom := by
      rw [h1, RingHom.coe_comp]
      exact (algebraMap E F).injective.comp (IsFractionRing.injective _ _)
    exact h2
  apply hinj
  have hs : (p2N_QT N (X : F[X]) fun i ↦ C (y i)).Splits := IsAlgClosed.splits _
  obtain ⟨hm, hd, h0, -⟩ := p2N_QT_reciprocal N y
  have hV : ((∏ i, N i : ℕ) : F) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ NeZero.ne (N i)
  have h5 : ∀ m, p2B_H (p2N_QT N (X : F[X]) fun i ↦ C (y i)) m =
      MvPolynomial.aeval y (p2N_toQ d (p2B_H (p2N_QTX N) m)) := by
    intro m
    have h4 : p2N_QT N (X : F[X]) (fun i ↦ C (y i)) =
        (p2N_QTX N).map ((MvPolynomial.aeval (R := ℚ) y).toRingHom.comp (p2N_toQ d)) := by
      rw [p2N_QTX_map]
      congr 1
      funext i
      rw [RingHom.comp_apply, p2N_toQ, MvPolynomial.map_X]
      exact congrArg C (MvPolynomial.aeval_X y i).symm
    rw [h4, p2B_H_map _ _ (p2N_QTX_coeff_zero N)]
    rfl
  rw [(p2N_CV_roots N y hs n hn).2, p2N_power_sum _ _ hm hd h0 (p2N_QT_field N y) hs, map_sub,
    map_smul, map_sum, MvPolynomial.aeval_C, Algebra.smul_def, map_inv₀, map_natCast, map_div₀,
    map_natCast, map_ofNat]
  simp only [map_mul, map_natCast, h5]
  field_simp

/-- (eq:directional-C) For every torus with sides at least `2n` (the paper: a cube with `L > 2n`),
`C_n^{(d)} = -(n/V) [η^n] log (Q_V(t, 𝐲)/(1 + t)^V) = ½ binom(2n, n) + Σ_m binom(2n, n+m)
G_m^{(d)}`. The middle expression is `C_{V,n}`. -/
theorem p2N_directional_C {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (n : ℕ) (hn : 1 ≤ n)
    (hN : ∀ i, 2 * n ≤ N i) :
    p2N_toQ d (p2N_C d n) = -(((n : ℚ) / ((∏ i, N i : ℕ) : ℚ)) • PowerSeries.coeff n
        (PowerSeries.logOf (((p2N_W N).map (p2N_toQ d) : (MvPolynomial (Fin d) ℚ)[X]) :
          (MvPolynomial (Fin d) ℚ)⟦X⟧))) ∧
      p2N_toQ d (p2N_C d n) = p2N_CV N n ∧
      p2N_toQ d (p2N_C d n) = MvPolynomial.C ((Nat.choose (2 * n) n : ℚ) / 2) +
        ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : MvPolynomial (Fin d) ℚ) *
          p2N_toQ d (p2N_G d m) := by
  have h0 : (∏ i, N i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ NeZero.ne (N i)
  have h1 : p2N_toQ d (p2N_C d n) = MvPolynomial.C ((Nat.choose (2 * n) n : ℚ) / 2) +
      ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : MvPolynomial (Fin d) ℚ) *
        p2N_toQ d (p2N_G d m) := by
    obtain ⟨e1, e2⟩ := p2N_C_eq d n hn
    rw [e1, map_add, map_sum, map_natCast, e2]
    push_cast
    rw [mul_div_cancel_left₀ _ (two_ne_zero' ℚ), map_natCast]
    simp only [map_mul, map_natCast]
  have h2 : p2N_toQ d (p2N_C d n) = p2N_CV N n := by
    rw [h1, p2N_CV_transform N n hn, sub_eq_add_neg]
    congr 1
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hm
    rw [(p2N_G_spec N m hm1 (fun i ↦ by have := hN i; omega) 0).2.2.2, map_neg, map_mul,
      map_natCast, mul_neg, smul_neg, neg_neg, ← mul_smul_comm]
    congr 1
    rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_natCast
      (MvPolynomial.C : ℚ →+* MvPolynomial (Fin d) ℚ), ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast h0), map_one, one_mul]
  exact ⟨h2, h2, h1⟩

end Ising3D
