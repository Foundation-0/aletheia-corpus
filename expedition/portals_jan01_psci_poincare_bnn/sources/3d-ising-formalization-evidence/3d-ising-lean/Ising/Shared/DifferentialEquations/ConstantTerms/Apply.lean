import Ising.Shared.DifferentialEquations.ConstantTerms.Main

/-!
# Constant terms of rational functions: the statements to apply

Consumer-facing forms of the theorem `T_CT` of `CTFiniteMain`:

* `ct_rational_isPRecursive_of_polynomial`: `A`, `Q` are given as `MvPolynomial (Fin 2)` over
  the Laurent polynomials (`y = X 0`, `u = X 1`), `Q` has an invertible constant coefficient,
  `Q G = A` in `K[v^{±1}]⟦y, u⟧`, every row of `Φ = CT_v G` is finitely supported; then the
  coefficient sequence of `Φ(y, 1)` is P-recursive.
* `ct_rational_isPRecursive_unit`, `ct_rational_isPRecursive_powerSeries`: the case without
  `u`: `A`, `Q ∈ K[v^{±1}][y]`, `Q G = A` in `K[v^{±1}]⟦y⟧`; then `n ↦ CT_v [y^n] G` is
  P-recursive.
* `ct_even_shape_from`: from `∑_j b_j y^{2j} = ∑_n f_n y^n` with `f` P-recursive to the exact
  shape of statement C30 for a sequence `a` agreeing with `b` for `j ≥ j₀`.
-/

noncomputable section

open scoped Polynomial

namespace Ising3D

section boxes

variable {K ι σ : Type*} [CommRing K] [Fintype ι]

/-- Every polynomial in the `x_s` with Laurent-polynomial coefficients is supported in a box. -/
theorem ctBox_of_mvPolynomial (P : MvPolynomial σ (ctLaurent K ι)) :
    ∃ d B : ℕ, (P : ctSeries K ι σ) ∈ ctBox d B := by
  classical
  refine ⟨P.support.sup fun s ↦ s.support.sup s,
    P.support.sup fun s ↦ (P.coeff s).coeff.support.sup fun m ↦
      Finset.univ.sup fun i ↦ (m i).natAbs, ?_⟩
  intro s m h
  rw [ctCoeff, MvPolynomial.coeff_coe] at h
  have hs : s ∈ P.support := MvPolynomial.mem_support_iff.mpr fun h0 ↦ h (by rw [h0]; rfl)
  have hm : m ∈ (P.coeff s).coeff.support := Finsupp.mem_support_iff.mpr h
  refine ⟨fun x ↦ ?_, fun i ↦ ?_⟩
  · by_cases hx : x ∈ s.support
    · exact (Finset.le_sup (f := s) hx).trans
        (Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.support.sup s) hs)
    · rw [Finsupp.notMem_support_iff.mp hx]
      exact Nat.zero_le _
  · have h1 : (m i).natAbs ≤ P.support.sup fun s ↦ (P.coeff s).coeff.support.sup fun m ↦
        Finset.univ.sup fun i ↦ (m i).natAbs :=
      (Finset.le_sup (f := fun i ↦ (m i).natAbs) (Finset.mem_univ i)).trans
        ((Finset.le_sup (f := fun m : ι → ℤ ↦ Finset.univ.sup fun i ↦ (m i).natAbs) hm).trans
          (Finset.le_sup (f := fun s ↦ (P.coeff s).coeff.support.sup fun m : ι → ℤ ↦
            Finset.univ.sup fun i ↦ (m i).natAbs) hs))
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1

/-- Every polynomial in one variable with Laurent-polynomial coefficients is supported in a
box (as a power series in the single variable `x_()`). -/
theorem ctBox_of_polynomial (P : (ctLaurent K ι)[X]) :
    ∃ d B : ℕ, ((P : PowerSeries (ctLaurent K ι)) : ctSeries K ι Unit) ∈ ctBox d B := by
  classical
  refine ⟨P.natDegree, P.support.sup fun n ↦ (P.coeff n).coeff.support.sup fun m ↦
      Finset.univ.sup fun i ↦ (m i).natAbs, ?_⟩
  intro s m h
  have hc : ctCoeff ((P : PowerSeries (ctLaurent K ι)) : ctSeries K ι Unit) s m =
      (P.coeff (s ())).coeff m := by
    have key : MvPowerSeries.coeff s (P : PowerSeries (ctLaurent K ι)) = P.coeff (s ()) := by
      conv_lhs => rw [Finsupp.unique_single s]
      exact Polynomial.coeff_coe P (s ())
    rw [ctCoeff, key]
  rw [hc] at h
  have h1 : P.coeff (s ()) ≠ 0 := fun h0 ↦ h (by rw [h0]; rfl)
  have hs : s () ∈ P.support := Polynomial.mem_support_iff.mpr h1
  have hm : m ∈ (P.coeff (s ())).coeff.support := Finsupp.mem_support_iff.mpr h
  refine ⟨fun x ↦ Polynomial.le_natDegree_of_ne_zero h1, fun i ↦ ?_⟩
  have h2 : (m i).natAbs ≤ P.support.sup fun n ↦ (P.coeff n).coeff.support.sup fun m ↦
      Finset.univ.sup fun i ↦ (m i).natAbs :=
    (Finset.le_sup (f := fun i ↦ (m i).natAbs) (Finset.mem_univ i)).trans
      ((Finset.le_sup (f := fun m : ι → ℤ ↦ Finset.univ.sup fun i ↦ (m i).natAbs) hm).trans
        (Finset.le_sup (f := fun n ↦ (P.coeff n).coeff.support.sup fun m : ι → ℤ ↦
          Finset.univ.sup fun i ↦ (m i).natAbs) hs))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h2

end boxes

section unit

/-- Divisibility of monomials in one variable. -/
theorem ctExp_le_single {N : ℕ} (t : Unit → Fin (N + 1)) (n : ℕ) :
    ctExp t ≤ Finsupp.single () n ↔ (t () : ℕ) ≤ n := by
  rw [Finsupp.le_def]
  constructor
  · intro h
    simpa [ctExp_apply] using h ()
  · intro h i
    simpa [ctExp_apply] using h

/-- Quotient of monomials in one variable. -/
theorem single_sub_ctExp {N : ℕ} (t : Unit → Fin (N + 1)) (n : ℕ) :
    Finsupp.single () n - ctExp t = Finsupp.single () (n - (t () : ℕ)) := by
  refine Finsupp.ext fun i ↦ ?_
  simp [Finsupp.tsub_apply, ctExp_apply]

end unit

section apply

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]

/-- **T_CT, polynomial form.** Let `A`, `Q` be polynomials in `y = X 0`, `u = X 1` with
Laurent-polynomial coefficients, `Q` with invertible constant coefficient (e.g. a monomial
`c v^g`, `c ≠ 0`), and let `G ∈ K[v^{±1}]⟦y, u⟧` satisfy `Q G = A`.  If every row of
`Φ_{h,k} = CT_v [y^h u^k] G` is finitely supported with sum `f h`, then `f` (the coefficient
sequence of `Φ(y, 1)`) is P-recursive. -/
theorem ct_rational_isPRecursive_of_polynomial (A Q : MvPolynomial (Fin 2) (ctLaurent K ι))
    (hQ : IsUnit (MvPolynomial.constantCoeff Q)) (G : ctSeries K ι (Fin 2))
    (hG : (Q : ctSeries K ι (Fin 2)) * G = (A : ctSeries K ι (Fin 2))) (f : ℕ → K)
    (hf : ∀ h : ℕ, ∃ B : ℕ, (∀ k : ℕ, B ≤ k → ctCoeff G (ctPair h k) 0 = 0) ∧
      f h = ∑ k ∈ Finset.range B, ctCoeff G (ctPair h k) 0) :
    IsPRecursive f := by
  obtain ⟨d₁, B₁, hA⟩ := ctBox_of_mvPolynomial A
  obtain ⟨d₂, B₂, hQb⟩ := ctBox_of_mvPolynomial Q
  have hQu : IsUnit (Q : ctSeries K ι (Fin 2)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    have hcc : MvPowerSeries.constantCoeff (Q : MvPowerSeries (Fin 2) (ctLaurent K ι)) =
        MvPolynomial.constantCoeff Q := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
        MvPolynomial.constantCoeff_eq]
    rwa [hcc]
  exact ct_rational_isPRecursive (ctBox_mono (le_max_left d₁ d₂) (le_max_left B₁ B₂) hA)
    (ctBox_mono (le_max_right d₁ d₂) (le_max_right B₁ B₂) hQb) hQu hG f hf

/-- **T_CT without the variable `u`, box form.** If `Q G = A` in `K[v^{±1}]⟦y⟧` (one
power-series variable, `σ = Unit`) with `Q` a unit and `A`, `Q` supported in a box, then
`n ↦ CT_v [y^n] G` is P-recursive. -/
theorem ct_rational_isPRecursive_unit {d₀ B₀ : ℕ} {A Q G : ctSeries K ι Unit}
    (hA : A ∈ ctBox d₀ B₀) (hQ : Q ∈ ctBox d₀ B₀) (hQu : IsUnit Q) (hG : Q * G = A) :
    IsPRecursive fun n ↦ ctCoeff G (Finsupp.single () n) 0 := by
  classical
  obtain ⟨N, p, hp, hrel⟩ := ct_constTerm_relation () hA hQ hQu hG
  refine isPRecursive_of_backward _ N (fun a ↦ p fun _ ↦ a) ?_ fun n ↦ ?_
  · intro h0
    apply hp
    funext t
    have ht : t = fun _ ↦ t () := rfl
    rw [ht]
    exact congrFun h0 (t ())
  · have hs := hrel (Finsupp.single () n)
    rw [← (Equiv.funUnique Unit (Fin (N + 1))).sum_comp]
    refine Eq.trans ?_ hs
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [ctExp_le_single, single_sub_ctExp, Finsupp.single_eq_same]
    rfl

/-- **T_CT without the variable `u`, polynomial form.** Let `A`, `Q` be polynomials in `y`
with Laurent-polynomial coefficients, `Q` with invertible constant coefficient, and let
`G ∈ K[v^{±1}]⟦y⟧` satisfy `Q G = A`.  Then `n ↦ CT_v [y^n] G` is P-recursive. -/
theorem ct_rational_isPRecursive_powerSeries (A Q : (ctLaurent K ι)[X])
    (hQ : IsUnit (Q.coeff 0)) (G : PowerSeries (ctLaurent K ι))
    (hG : (Q : PowerSeries (ctLaurent K ι)) * G = (A : PowerSeries (ctLaurent K ι))) :
    IsPRecursive fun n ↦ (PowerSeries.coeff n G).coeff 0 := by
  obtain ⟨d₁, B₁, hA⟩ := ctBox_of_polynomial A
  obtain ⟨d₂, B₂, hQb⟩ := ctBox_of_polynomial Q
  have hQu : IsUnit (Q : PowerSeries (ctLaurent K ι)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe]
    exact hQ
  exact ct_rational_isPRecursive_unit (ctBox_mono (le_max_left d₁ d₂) (le_max_left B₁ B₂) hA)
    (ctBox_mono (le_max_right d₁ d₂) (le_max_right B₁ B₂) hQb) hQu hG

end apply

/-- **Even part and the shape of statement C30.** If `f` is P-recursive, vanishes at the odd
indices and `f (2 j) = b j` (i.e. `∑_j b_j y^{2j} = ∑_n f_n y^n`), and `a` agrees with `b` for
`j ≥ j₀`, then `a` satisfies a non-trivial polynomial recurrence for all `j ≥ j₀`. -/
theorem ct_even_shape_from {K : Type*} [Field K] [CharZero K] {f a b : ℕ → K}
    (hf : IsPRecursive f) (heven : ∀ j : ℕ, f (2 * j) = b j)
    (hodd : ∀ j : ℕ, f (2 * j + 1) = 0) (j₀ : ℕ) (hab : ∀ j : ℕ, j₀ ≤ j → a j = b j) :
    ∃ (d : ℕ) (c : Fin (d + 1) → K[X]), c ≠ 0 ∧
      ∀ j : ℕ, j₀ ≤ j → ∑ i : Fin (d + 1), (c i).eval (j : K) * a (j + i) = 0 :=
  isPRecursive_shape_from (isPRecursive_even_part hf heven hodd) j₀ hab

end Ising3D
