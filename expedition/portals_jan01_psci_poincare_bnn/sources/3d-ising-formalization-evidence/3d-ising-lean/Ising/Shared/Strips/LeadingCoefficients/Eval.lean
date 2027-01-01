import Ising.Shared.Anisotropic.Poles.PoleLeadSlice
import Ising.Shared.Strips.LeadingCoefficients.Definitions

/-!
# The hop polynomial graded by the number of vertical bonds

`hopLead_dirEval` is the specialisation `w_b ↦ t` for the bonds of direction `2` and `w_b ↦ 1`
for the other bonds, an algebra homomorphism `ℂ[w_b] → ℂ[t]`.

* `hopLead_sum_coeff_eq`: for a polynomial `p` whose monomials are supported in `𝔅` and have
  degree `N`, the sum of the coefficients of `p` at the exponents with `K` bonds of direction
  `2` is the coefficient of `t^K` in `hopLead_dirEval p`.
* The hop polynomial `bondLeadPair Ω 𝔅 r z n` is such a polynomial for `N = 4r - 2 + n`, hence
  (`hopLead_bondDirLead_eq_coeff`) `bondDirLead Ω r z n N K` is the coefficient of `t^K` of its
  specialisation.
* The specialisations of the hop weight and of the tree amplitudes
  (`hopLead_dirEval_bondHopWt`, `hopLead_dirEval_treeResidue`).
-/

open Finset

namespace Ising3D

/-- The specialisation `w_b ↦ t` for the bonds of direction `2`, `w_b ↦ 1` for the others. -/
noncomputable def hopLead_dirEval : MvPolynomial Bond ℂ →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval fun b : Bond ↦ if b.2 = 2 then Polynomial.X else 1

/-- The specialisation of a variable. -/
theorem hopLead_dirEval_X (b : Bond) :
    hopLead_dirEval (MvPolynomial.X b) = if b.2 = 2 then Polynomial.X else 1 :=
  MvPolynomial.aeval_X _ _

/-- The specialisation of a monomial `c w^μ` is `c t^{dirDeg μ}`. -/
theorem hopLead_dirEval_monomial (μ : Bond →₀ ℕ) (c : ℂ) :
    hopLead_dirEval (MvPolynomial.monomial μ c) = Polynomial.C c * Polynomial.X ^ dirDeg μ := by
  rw [hopLead_dirEval, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  congr 1
  rw [Finsupp.prod, dirDeg, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  split_ifs <;> simp

/-- For a polynomial `p` all of whose monomials are supported in `𝔅` and have degree `N`, the
sum of the coefficients of `p` at the exponents with `K` bonds of direction `2` is the
coefficient of `t^K` in the specialisation of `p`. -/
theorem hopLead_sum_coeff_eq (𝔅 : Finset Bond) (N K : ℕ) (p : MvPolynomial Bond ℂ)
    (hp : ∀ μ, p.coeff μ ≠ 0 → μ ∈ 𝔅.finsuppAntidiag N) :
    ∑ μ ∈ (𝔅.finsuppAntidiag N).filter (fun μ ↦ dirDeg μ = K), p.coeff μ =
      (hopLead_dirEval p).coeff K := by
  classical
  conv_rhs => rw [p.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_filter]
  simp only [hopLead_dirEval_monomial, Polynomial.coeff_C_mul_X_pow]
  symm
  refine (Finset.sum_subset (fun μ hμ ↦ hp μ (MvPolynomial.mem_support_iff.mp hμ))
    fun μ _ hμ ↦ ?_).trans (Finset.sum_congr rfl fun μ _ ↦ ?_)
  · rw [MvPolynomial.notMem_support_iff.mp hμ, ite_self]
  · simp only [eq_comm]

/-! ### The monomials of the hop polynomial -/

/-- A monomial supported in `𝔅` lies in the subalgebra of the variables of `𝔅`. -/
theorem hopLead_monomial_mem_supported {𝔅 : Finset Bond} {μ : Bond →₀ ℕ} (hμ : μ.support ⊆ 𝔅)
    (c : ℂ) : MvPolynomial.monomial μ c ∈ MvPolynomial.supported ℂ (𝔅 : Set Bond) := by
  rw [MvPolynomial.mem_supported]
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPolynomial.vars_monomial hc]
    exact_mod_cast hμ

/-- The tree amplitudes are polynomials in the variables of `𝔅`. -/
theorem hopLead_treeResidue_mem_supported (𝔅 : Finset Bond) (z : ℂ) (S : Finset Site) :
    treeResidue 𝔅 z S ∈ MvPolynomial.supported ℂ (𝔅 : Set Bond) := by
  classical
  refine Subalgebra.sum_mem _ fun J hJ ↦ hopLead_monomial_mem_supported ?_ _
  rw [support_bondExp]
  exact Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1

/-- The hop weight is a polynomial in the variables of `𝔅`. -/
theorem hopLead_bondHopWt_mem_supported (𝔅 : Finset Bond) (D : Finset Site) :
    bondHopWt 𝔅 D ∈ MvPolynomial.supported ℂ (𝔅 : Set Bond) :=
  Subalgebra.sum_mem _ fun _ hb ↦
    MvPolynomial.X_mem_supported.mpr (Finset.mem_coe.mpr (Finset.mem_filter.mp hb).1)

/-- The leading vector `H^n A` consists of polynomials in the variables of `𝔅`. -/
theorem hopLead_bondLeadVec_mem_supported (Ω : Finset Site) (𝔅 : Finset Bond) (r : ℕ) (z : ℂ)
    (n : ℕ) (T : Finset Site) :
    bondLeadVec Ω 𝔅 r z n T ∈ MvPolynomial.supported ℂ (𝔅 : Set Bond) := by
  induction n generalizing T with
  | zero => exact hopLead_treeResidue_mem_supported 𝔅 z T
  | succ n ih =>
    rw [bondLeadVec_succ]
    exact Subalgebra.sum_mem _ fun S _ ↦
      Subalgebra.mul_mem _ (hopLead_bondHopWt_mem_supported 𝔅 _) (ih S)

/-- The monomials of the hop polynomial are supported in `𝔅` and have degree `4r - 2 + n`. -/
theorem hopLead_mem_finsuppAntidiag_of_coeff_ne_zero (Ω : Finset Site) (𝔅 : Finset Bond) (r : ℕ)
    (z : ℂ) {n N : ℕ} (hN : N + 2 = 4 * r + n) {μ : Bond →₀ ℕ}
    (hμ : (bondLeadPair Ω 𝔅 r z n).coeff μ ≠ 0) : μ ∈ 𝔅.finsuppAntidiag N := by
  classical
  have hsupp : μ.support ⊆ 𝔅 := by
    have hmem : bondLeadPair Ω 𝔅 r z n ∈ MvPolynomial.supported ℂ (𝔅 : Set Bond) :=
      Subalgebra.sum_mem _ fun T _ ↦ Subalgebra.mul_mem _
        (hopLead_treeResidue_mem_supported 𝔅 z T) (hopLead_bondLeadVec_mem_supported Ω 𝔅 r z n T)
    intro b hb
    by_contra hb𝔅
    have hv : b ∉ (bondLeadPair Ω 𝔅 r z n).vars := fun h ↦
      hb𝔅 (Finset.mem_coe.mp (MvPolynomial.mem_supported.mp hmem (Finset.mem_coe.mpr h)))
    exact Finsupp.mem_support_iff.mp hb
      (MvPolynomial.mem_support_notMem_vars_zero (MvPolynomial.mem_support_iff.mpr hμ) hv)
  have hdeg : μ.degree + 2 = 4 * r + n := by
    by_contra hne
    apply hμ
    rw [bondLeadPair, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hd : p.1.degree + p.2.degree = μ.degree := by rw [← hp, map_add]
    have hc := (Finset.mem_powersetCard.mp hT).2
    by_cases h1 : p.1.degree + 1 = 2 * r
    · rw [coeff_bondLeadVec_eq_zero_of_degree_ne Ω 𝔅 r z n hc (by omega), mul_zero]
    · rw [coeff_treeResidue_eq_zero_of_degree_ne 𝔅 z T (by omega), zero_mul]
  refine Finset.mem_finsuppAntidiag.2 ⟨?_, hsupp⟩
  rw [← Finset.sum_subset hsupp fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi,
    ← Finsupp.degree_apply]
  omega

/-- `bondDirLead Ω r z n N K`, `N = 4r - 2 + n`, is the coefficient of `t^K` in the
specialisation of the hop polynomial of `Ω`. -/
theorem hopLead_bondDirLead_eq_coeff (Ω : Finset Site) (r : ℕ) (z : ℂ) {n N : ℕ}
    (hN : N + 2 = 4 * r + n) (K : ℕ) :
    bondDirLead Ω r z n N K =
      (hopLead_dirEval (bondLeadPair Ω (bonds Ω) r z n)).coeff K :=
  hopLead_sum_coeff_eq (bonds Ω) N K _ fun _ hμ ↦
    hopLead_mem_finsuppAntidiag_of_coeff_ne_zero Ω (bonds Ω) r z hN hμ

/-! ### The specialisations of the hop weight and of the tree amplitudes -/

/-- The specialisation of the hop weight: `t` for a bond of direction `2` with ends `D`, `1`
for a bond of another direction. -/
theorem hopLead_dirEval_bondHopWt (𝔅 : Finset Bond) (D : Finset Site) :
    hopLead_dirEval (bondHopWt 𝔅 D) =
      ∑ b ∈ 𝔅.filter (fun b ↦ oddSites {b} = D),
        if b.2 = 2 then (Polynomial.X : Polynomial ℂ) else 1 := by
  rw [bondHopWt, map_sum]
  exact Finset.sum_congr rfl fun b _ ↦ hopLead_dirEval_X b

/-- The specialisation of the tree amplitudes of a planar state inside `Ω`. -/
theorem hopLead_dirEval_treeResidue {Ω : Finset Site} {A : Finset (ℤ × ℤ)}
    (hA : A.map hopLead_lift ⊆ Ω) (z : ℂ) :
    hopLead_dirEval (treeResidue (bonds Ω) z (A.map hopLead_lift)) = hopLead_treePoly z A := by
  classical
  rw [treeResidue, filter_isOddSpanTree_bonds_eq hA, map_sum, hopLead_treePoly, hopLead_trees]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [hopLead_dirEval_monomial, dirDeg_bondExp]

end Ising3D
