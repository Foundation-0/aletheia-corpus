module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialRepresentations
public import AbcConjecture.Foundations.WittJets.WittPolynomials.WronskianStep.Wronskian

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.WronskianStep
open MvPolynomial

section theta
variable {σ K : Type} [DecidableEq σ] [CommRing K]

variable (K) in
abbrev Off (y : σ) : Subalgebra K (MvPolynomial σ K) := supported K {u | u ≠ y}

omit [DecidableEq σ] in
theorem X_mem_off {y u : σ} (h : u ≠ y) : (X u : MvPolynomial σ K) ∈ Off K y :=
  Algebra.subset_adjoin ⟨u, h, rfl⟩

variable (K) in
def θ (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (Off K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, X_mem_off h⟩

variable (K) in
def ε (y : σ) : Polynomial (Off K y) →ₐ[Off K y] MvPolynomial σ K := Polynomial.aeval (X y)

variable {y : σ}

theorem θ_X : θ K y (X y) = Polynomial.X := by simp [θ]

theorem θ_X_of_ne {u : σ} (h : u ≠ y) : θ K y (X u) = Polynomial.C ⟨X u, X_mem_off h⟩ := by simp [θ, h]

theorem θ_coe (a : Off K y) : θ K y a = Polynomial.C a := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, hu, rfl⟩ := ha; exact θ_X_of_ne hu
  | algebraMap c => rw [AlgHom.commutes]; rfl
  | add a b ha hb iha ihb => rw [map_add, iha, ihb, ← map_add]; rfl
  | mul a b ha hb iha ihb => rw [map_mul, iha, ihb, ← map_mul]; rfl

omit [DecidableEq σ] in
theorem ε_X : ε K y Polynomial.X = X y := Polynomial.aeval_X _

omit [DecidableEq σ] in
theorem ε_C (a : Off K y) : ε K y (Polynomial.C a) = a := Polynomial.aeval_C _ _

theorem ε_θ (Q : MvPolynomial σ K) : ε K y (θ K y Q) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact (congrArg (ε K y) (θ_coe (algebraMap K (Off K y) c))).trans (ε_C _)
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, map_mul, hP]
    by_cases h : u = y
    · rw [h, θ_X, ε_X]
    · rw [θ_X_of_ne h, ε_C]

theorem θ_ε (f : Polynomial (Off K y)) : θ K y (ε K y f) = f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, ε_C, ε_X, θ_coe, θ_X]

theorem θ_pderiv (Q : MvPolynomial σ K) : θ K y (pderiv y Q) = Polynomial.derivative (θ K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have : θ K y (C c) = Polynomial.C (algebraMap K (Off K y) c) := θ_coe (algebraMap K (Off K y) c)
    rw [pderiv_C, map_zero, this, Polynomial.derivative_C]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P u hP =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, hP, Polynomial.derivative_mul]
    by_cases h : u = y
    · rw [h, θ_X, pderiv_X_self, map_one, Polynomial.derivative_X]
    · rw [θ_X_of_ne h, pderiv_X_of_ne h, map_zero, Polynomial.derivative_C]

theorem monomial_erase_mem (a : σ →₀ ℕ) (c : K) : monomial (a.erase y) c ∈ Off K y := by
  rw [monomial_eq]
  refine mul_mem (Subalgebra.algebraMap_mem _ c) (prod_mem fun u hu => pow_mem (X_mem_off ?_) _)
  rw [Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1

theorem θ_monomial (a : σ →₀ ℕ) (c : K) :
    θ K y (monomial a c) = Polynomial.monomial (a y) ⟨monomial (a.erase y) c, monomial_erase_mem a c⟩ := by
  have : monomial a c = monomial (a.erase y) c * X y ^ a y := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
  rw [this, map_mul, map_pow, θ_X, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  exact θ_coe ⟨_, monomial_erase_mem a c⟩
end theta

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}

omit [Fact p.Prime] [DecidableEq ι] in
theorem deg_single (v : Var dep) (k : ℕ) : deg p ω (Finsupp.single v k) = k * (ω v.1.1 * dv p v) := by
  rw [deg, Finsupp.weight_single, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem monomial_mem_dEq {a : Mon dep} {γ : ℝ} (h : deg p ω a = γ) (c : K) : monomial a c ∈ dEq p dep K ω γ := by
  classical
  refine mem_dEq.2 fun b hb => ?_
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]

omit [DecidableEq ι] in
theorem prod_mem_dEq {κ : Type} (s : Finset κ) {f : κ → O K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ dEq p dep K ω (g i)) : ∏ i ∈ s, f i ∈ dEq p dep K ω (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact monomial_mem_dEq (a := 0) (map_zero _) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact dEq_mul (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [DecidableEq ι] in
theorem det_mem_dEq {n : ℕ} {M : Matrix (Fin n) (Fin n) (O K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ dEq p dep K ω (r i - c k)) : M.det ∈ dEq p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs : ∑ i, (r i - c i) = ∑ i, (r (s i) - c i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp s r]
  rw [hs, Units.smul_def]
  exact zsmul_mem (prod_mem_dEq _ fun i _ => h (s i) i) _

theorem coeff_θ_mem_dEq {y : Var dep} {Q : O K dep} {γ : ℝ} (h : Q ∈ dEq p dep K ω γ) (k : ℕ) :
    ((θ K y Q).coeff k : O K dep) ∈ dEq p dep K ω (γ - k * (ω y.1.1 * dv p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [θ_monomial, Polynomial.coeff_monomial]
  split_ifs with hk
  · refine monomial_mem_dEq ?_ _
    rw [← mem_dEq.1 h a ha, ← hk, ← deg_single, eq_sub_iff_add_eq, ← deg_add, Finsupp.erase_add_single]
  · exact zero_mem _
end degree

end AbcFoundations.WittJets.WittPolynomials.WronskianStep
