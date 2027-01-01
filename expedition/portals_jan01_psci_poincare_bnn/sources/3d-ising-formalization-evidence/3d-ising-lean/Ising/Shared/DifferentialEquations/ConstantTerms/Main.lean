import Ising.Shared.DifferentialEquations.ConstantTerms.Relation
import Ising.Shared.DifferentialEquations.Linear.PRecSpecialize

/-!
# The constant term of a rational function is P-recursive (Lipshitz, elementary form)

Assembly of the theorem `T_CT`.  Let `K` be a field of characteristic `0`,
`E = K[v^{±1}]⟦y, u⟧` (`ctSeries K ι (Fin 2)`, `y = x_0`, `u = x_1`) and `Q G = A` in `E` with
`A`, `Q` polynomials in `y, u` (with Laurent-polynomial coefficients) and `Q` invertible in `E`.
Put `Φ(y, u) = CT_v G`, i.e. `Φ_{h,k} = ctCoeff G (ctPair h k) 0`.

* `ct_constTerm_relation`: for any finite set `σ` of power-series variables, `CT_v G` satisfies
  a non-trivial linear recurrence whose coefficients are polynomials in the `y`-exponent.
* `ct_rational_isPRecursive` (boxes) and `ct_rational_isPRecursive_of_polynomial`
  (`MvPolynomial` data): if every row `Φ_{h,·}` is finitely supported, then
  `f h = ∑_k Φ_{h,k}`, the coefficient sequence of `Φ(y, 1)`, is P-recursive.
* `ct_rational_isPRecursive_unit`: the same without the variable `u`
  (`σ = Unit`, i.e. `E = K[v^{±1}]⟦y⟧`).
* `ct_even_shape_from`: the passage to the even part and to the exact shape of statement C30.
-/

noncomputable section

open scoped Polynomial

namespace Ising3D

section shift

variable {K ι σ : Type*} [CommRing K]

/-- Coefficients of the product with a Laurent monomial `v^g`. -/
theorem ctCoeff_C_single_mul (g : ι → ℤ) (G : ctSeries K ι σ) (s : σ →₀ ℕ) (m : ι → ℤ) :
    ctCoeff (MvPowerSeries.C (AddMonoidAlgebra.single g (1 : K)) * G) s m =
      ctCoeff G s (-g + m) := by
  rw [ctCoeff, MvPowerSeries.coeff_C_mul, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
    ctCoeff]

/-- Multiplying by `v^{-1} = ∏ v_i^{-1}` enlarges the box by one in the `v`-directions. -/
theorem ctBox_C_single_mul {d B : ℕ} {F : ctSeries K ι σ} (hF : F ∈ ctBox d B) :
    MvPowerSeries.C (AddMonoidAlgebra.single (fun _ : ι ↦ (-1 : ℤ)) (1 : K)) * F ∈
      ctBox d (B + 1) := by
  intro s m h
  rw [ctCoeff_C_single_mul] at h
  obtain ⟨h1, h2⟩ := hF s _ h
  refine ⟨h1, fun i ↦ ?_⟩
  have h3 := h2 i
  rw [Pi.add_apply, Pi.neg_apply, abs_le] at h3
  rw [abs_le]
  push_cast
  omega

/-- A Laurent monomial with invertible coefficient is a unit. -/
theorem ctLaurent_isUnit_single {K ι : Type*} [Field K] (g : ι → ℤ) {c : K} (hc : c ≠ 0) :
    IsUnit (AddMonoidAlgebra.single g c : ctLaurent K ι) := by
  refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-g) c⁻¹) ?_
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc,
    AddMonoidAlgebra.one_def]

end shift

section general

variable {K ι σ : Type*} [Field K] [CharZero K] [Fintype ι] [Fintype σ] [DecidableEq σ]

/-- **Recurrence for the constant term** (any finite set `σ` of power-series variables).
If `Q G = A` in `E = K[v^{±1}]⟦x⟧` with `Q` a unit and `A`, `Q` supported in a box, then
`Φ(s) = [x^s] CT_v G` satisfies a non-trivial linear recurrence
`∑_{t ∈ [0, N]^σ, t ≤ s} p_t((s - t)_y) Φ(s - t) = 0`, valid for all `s`, with `p_t ∈ K[X]`
not all zero. -/
theorem ct_constTerm_relation (y : σ) {d₀ B₀ : ℕ} {A Q G : ctSeries K ι σ}
    (hA : A ∈ ctBox d₀ B₀) (hQ : Q ∈ ctBox d₀ B₀) (hQu : IsUnit Q) (hG : Q * G = A) :
    ∃ (N : ℕ) (p : (σ → Fin (N + 1)) → K[X]), p ≠ 0 ∧ ∀ s : σ →₀ ℕ,
      ∑ t : σ → Fin (N + 1), (if ctExp t ≤ s then
        (p t).eval (((s - ctExp t) y : ℕ) : K) * ctCoeff G (s - ctExp t) 0 else 0) = 0 := by
  classical
  have hG' : Q * (MvPowerSeries.C (AddMonoidAlgebra.single (fun _ : ι ↦ (-1 : ℤ)) (1 : K)) * G) =
      MvPowerSeries.C (AddMonoidAlgebra.single (fun _ : ι ↦ (-1 : ℤ)) (1 : K)) * A := by
    rw [mul_left_comm, hG]
  obtain ⟨N, p, hp, h⟩ := ct_core_relation y (ctBox_C_single_mul hA)
    (ctBox_mono le_rfl (Nat.le_succ B₀) hQ) hQu hG'
  refine ⟨N, p, hp, fun s ↦ ?_⟩
  have h0 : (-(fun _ : ι ↦ (-1 : ℤ)) + fun _ : ι ↦ (-1 : ℤ)) = 0 := by
    funext i
    simp
  have hs := h s
  simp only [ctCoeff_C_single_mul, h0] at hs
  exact hs

end general

section pair

/-- The `y`-exponent of `y^h u^k`. -/
theorem ctPair_zero (h k : ℕ) : ctPair h k 0 = h := by
  simp [ctPair]

/-- The `u`-exponent of `y^h u^k`. -/
theorem ctPair_one (h k : ℕ) : ctPair h k 1 = k := by
  simp [ctPair]

/-- Divisibility of monomials in two variables. -/
theorem ctExp_le_ctPair {N : ℕ} (t : Fin 2 → Fin (N + 1)) (h k : ℕ) :
    ctExp t ≤ ctPair h k ↔ (t 0 : ℕ) ≤ h ∧ (t 1 : ℕ) ≤ k := by
  rw [Finsupp.le_def, Fin.forall_fin_two, ctPair_zero, ctPair_one, ctExp_apply, ctExp_apply]

/-- Quotient of monomials in two variables. -/
theorem ctPair_sub_ctExp {N : ℕ} (t : Fin 2 → Fin (N + 1)) (h k : ℕ) :
    ctPair h k - ctExp t = ctPair (h - (t 0 : ℕ)) (k - (t 1 : ℕ)) := by
  refine Finsupp.ext fun i ↦ ?_
  fin_cases i
  · simp [Finsupp.tsub_apply, ctPair_zero, ctExp_apply]
  · simp [Finsupp.tsub_apply, ctPair_one, ctExp_apply]

end pair

section main

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]

/-- **T_CT, box form.** Let `Q G = A` in `E = K[v^{±1}]⟦y, u⟧` with `Q` a unit of `E` and
`A`, `Q` supported in a box (i.e. polynomials in `y, u, v^{±1}`), and let
`Φ_{h,k} = ctCoeff G (ctPair h k) 0` be the coefficients of `Φ(y, u) = CT_v G`.  If every row
`Φ_{h,·}` is finitely supported with sum `f h` (so `f` is the coefficient sequence of
`Φ(y, 1)`), then `f` is P-recursive. -/
theorem ct_rational_isPRecursive {d₀ B₀ : ℕ} {A Q G : ctSeries K ι (Fin 2)}
    (hA : A ∈ ctBox d₀ B₀) (hQ : Q ∈ ctBox d₀ B₀) (hQu : IsUnit Q) (hG : Q * G = A)
    (f : ℕ → K)
    (hf : ∀ h : ℕ, ∃ B : ℕ, (∀ k : ℕ, B ≤ k → ctCoeff G (ctPair h k) 0 = 0) ∧
      f h = ∑ k ∈ Finset.range B, ctCoeff G (ctPair h k) 0) :
    IsPRecursive f := by
  classical
  obtain ⟨N, p, hp, hrel⟩ := ct_constTerm_relation (0 : Fin 2) hA hQ hQu hG
  refine prec_specialize_one (fun h k ↦ ctCoeff G (ctPair h k) 0) N (fun a c ↦ p ![a, c]) ?_ ?_
    f hf
  · intro h0
    apply hp
    funext t
    have ht : t = ![t 0, t 1] := by
      funext i
      fin_cases i <;> rfl
    rw [ht]
    exact congrFun (congrFun h0 (t 0)) (t 1)
  · intro h k
    have hs := hrel (ctPair h k)
    rw [← (finTwoArrowEquiv (Fin (N + 1))).symm.sum_comp, Fintype.sum_prod_type] at hs
    refine Eq.trans ?_ hs
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [finTwoArrowEquiv_symm_apply, ctExp_le_ctPair, ctPair_sub_ctExp, ctPair_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]

end main

end Ising3D
