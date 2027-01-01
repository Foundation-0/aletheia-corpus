import Ising.Shared.DifferentialEquations.ConstantTerms.Apply

/-!
# Rational elements of `K[v^{±1}]⟦x⟧`

`ctRational G` says that `G ∈ E = K[v^{±1}]⟦x⟧` is a quotient `A / Q` of two box-supported
elements (polynomials in `x` and `v^{±1}`) with `Q` invertible in `E`.  The rational elements
are closed under sums, products and scalar multiples, and contain the polynomials, so that a
series assembled from several rational pieces can be fed to `T_CT` without computing a common
denominator by hand:

* `ctRational_isPRecursive`: `G ∈ K[v^{±1}]⟦y, u⟧` rational, rows of `CT_v G` finitely
  supported ⟹ the coefficient sequence of `(CT_v G)(y, 1)` is P-recursive;
* `ctRational_isPRecursive_unit`: `G ∈ K[v^{±1}]⟦y⟧` rational ⟹ `n ↦ CT_v [y^n] G` is
  P-recursive.
-/

noncomputable section

namespace Ising3D

section closure

variable {K ι σ : Type*} [CommRing K]

/-- `G ∈ E = K[v^{±1}]⟦x⟧` is *rational*: `Q G = A` with `A`, `Q` supported in a box and `Q`
invertible in `E`. -/
def ctRational (G : ctSeries K ι σ) : Prop :=
  ∃ (d B : ℕ) (A Q : ctSeries K ι σ), A ∈ ctBox d B ∧ Q ∈ ctBox d B ∧ IsUnit Q ∧ Q * G = A

/-- A solution of `Q G = A` with box-supported `A`, `Q` and `Q` a unit is rational. -/
theorem ctRational_of_mul_eq {d B : ℕ} {A Q G : ctSeries K ι σ} (hA : A ∈ ctBox d B)
    (hQ : Q ∈ ctBox d B) (hQu : IsUnit Q) (hG : Q * G = A) : ctRational G :=
  ⟨d, B, A, Q, hA, hQ, hQu, hG⟩

/-- Box-supported elements are rational. -/
theorem ctRational_of_mem_ctBox {d B : ℕ} {G : ctSeries K ι σ} (hG : G ∈ ctBox d B) :
    ctRational G :=
  ⟨d, B, G, 1, hG, ctBox_mono (Nat.zero_le _) (Nat.zero_le _) ctBox_one, isUnit_one,
    one_mul G⟩

/-- Zero is rational. -/
theorem ctRational_zero : ctRational (0 : ctSeries K ι σ) :=
  ctRational_of_mem_ctBox (Submodule.zero_mem (ctBox 0 0))

/-- One is rational. -/
theorem ctRational_one : ctRational (1 : ctSeries K ι σ) :=
  ctRational_of_mem_ctBox ctBox_one

/-- The sum of two rational elements is rational. -/
theorem ctRational_add {G₁ G₂ : ctSeries K ι σ} (h₁ : ctRational G₁) (h₂ : ctRational G₂) :
    ctRational (G₁ + G₂) := by
  obtain ⟨d₁, B₁, A₁, Q₁, hA₁, hQ₁, hu₁, he₁⟩ := h₁
  obtain ⟨d₂, B₂, A₂, Q₂, hA₂, hQ₂, hu₂, he₂⟩ := h₂
  refine ⟨d₁ + d₂, B₁ + B₂, A₁ * Q₂ + Q₁ * A₂, Q₁ * Q₂,
    Submodule.add_mem _ (ctBox_mul hA₁ hQ₂) (ctBox_mul hQ₁ hA₂), ctBox_mul hQ₁ hQ₂,
    hu₁.mul hu₂, ?_⟩
  rw [← he₁, ← he₂]
  ring

/-- The product of two rational elements is rational. -/
theorem ctRational_mul {G₁ G₂ : ctSeries K ι σ} (h₁ : ctRational G₁) (h₂ : ctRational G₂) :
    ctRational (G₁ * G₂) := by
  obtain ⟨d₁, B₁, A₁, Q₁, hA₁, hQ₁, hu₁, he₁⟩ := h₁
  obtain ⟨d₂, B₂, A₂, Q₂, hA₂, hQ₂, hu₂, he₂⟩ := h₂
  refine ⟨d₁ + d₂, B₁ + B₂, A₁ * A₂, Q₁ * Q₂, ctBox_mul hA₁ hA₂, ctBox_mul hQ₁ hQ₂,
    hu₁.mul hu₂, ?_⟩
  rw [← he₁, ← he₂]
  ring

/-- A scalar multiple of a rational element is rational. -/
theorem ctRational_smul (c : K) {G : ctSeries K ι σ} (h : ctRational G) :
    ctRational (c • G) := by
  obtain ⟨d, B, A, Q, hA, hQ, hu, he⟩ := h
  refine ⟨d, B, c • A, Q, Submodule.smul_mem _ c hA, hQ, hu, ?_⟩
  rw [mul_smul_comm, he]

/-- The negative of a rational element is rational. -/
theorem ctRational_neg {G : ctSeries K ι σ} (h : ctRational G) : ctRational (-G) := by
  obtain ⟨d, B, A, Q, hA, hQ, hu, he⟩ := h
  refine ⟨d, B, -A, Q, Submodule.neg_mem _ hA, hQ, hu, ?_⟩
  rw [mul_neg, he]

/-- A finite sum of rational elements is rational. -/
theorem ctRational_sum {α : Type*} (t : Finset α) (G : α → ctSeries K ι σ)
    (h : ∀ a ∈ t, ctRational (G a)) : ctRational (∑ a ∈ t, G a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using ctRational_zero (K := K) (ι := ι) (σ := σ)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact ctRational_add (h a (Finset.mem_insert_self a t))
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- A finite product of rational elements is rational. -/
theorem ctRational_prod {α : Type*} (t : Finset α) (G : α → ctSeries K ι σ)
    (h : ∀ a ∈ t, ctRational (G a)) : ctRational (∏ a ∈ t, G a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using ctRational_one (K := K) (ι := ι) (σ := σ)
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact ctRational_mul (h a (Finset.mem_insert_self a t))
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- Polynomials are rational. -/
theorem ctRational_of_mvPolynomial [Fintype ι] (P : MvPolynomial σ (ctLaurent K ι)) :
    ctRational (P : ctSeries K ι σ) := by
  obtain ⟨d, B, hP⟩ := ctBox_of_mvPolynomial P
  exact ctRational_of_mem_ctBox hP

/-- A solution `G` of `Q G = A` with `A`, `Q` polynomials and `Q` of invertible constant
coefficient is rational. -/
theorem ctRational_of_mvPolynomial_mul_eq [Fintype ι] (A Q : MvPolynomial σ (ctLaurent K ι))
    (hQ : IsUnit (MvPolynomial.constantCoeff Q)) {G : ctSeries K ι σ}
    (hG : (Q : ctSeries K ι σ) * G = (A : ctSeries K ι σ)) : ctRational G := by
  obtain ⟨d₁, B₁, hA⟩ := ctBox_of_mvPolynomial A
  obtain ⟨d₂, B₂, hQb⟩ := ctBox_of_mvPolynomial Q
  have hQu : IsUnit (Q : ctSeries K ι σ) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    have hcc : MvPowerSeries.constantCoeff (Q : MvPowerSeries σ (ctLaurent K ι)) =
        MvPolynomial.constantCoeff Q := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
        MvPolynomial.constantCoeff_eq]
    rwa [hcc]
  exact ctRational_of_mul_eq (ctBox_mono (le_max_left d₁ d₂) (le_max_left B₁ B₂) hA)
    (ctBox_mono (le_max_right d₁ d₂) (le_max_right B₁ B₂) hQb) hQu hG

end closure

section apply

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]

/-- **T_CT for rational elements.** If `G ∈ K[v^{±1}]⟦y, u⟧` is rational and every row of
`Φ_{h,k} = CT_v [y^h u^k] G` is finitely supported with sum `f h`, then `f` (the coefficient
sequence of `Φ(y, 1)`) is P-recursive. -/
theorem ctRational_isPRecursive {G : ctSeries K ι (Fin 2)} (hG : ctRational G) (f : ℕ → K)
    (hf : ∀ h : ℕ, ∃ B : ℕ, (∀ k : ℕ, B ≤ k → ctCoeff G (ctPair h k) 0 = 0) ∧
      f h = ∑ k ∈ Finset.range B, ctCoeff G (ctPair h k) 0) :
    IsPRecursive f := by
  obtain ⟨d, B, A, Q, hA, hQ, hu, he⟩ := hG
  exact ct_rational_isPRecursive hA hQ hu he f hf

/-- **T_CT for rational elements, without the variable `u`.** If `G ∈ K[v^{±1}]⟦y⟧` is
rational then `n ↦ CT_v [y^n] G` is P-recursive. -/
theorem ctRational_isPRecursive_unit {G : ctSeries K ι Unit} (hG : ctRational G) :
    IsPRecursive fun n ↦ ctCoeff G (Finsupp.single () n) 0 := by
  obtain ⟨d, B, A, Q, hA, hQ, hu, he⟩ := hG
  exact ct_rational_isPRecursive_unit hA hQ hu he

end apply

end Ising3D
