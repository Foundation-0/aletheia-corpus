import Ising.Shared.Arithmetic.Independence.Definitions

/-!
# Box filtrations of finitely generated algebras (the Hilbert bound behind Lemma 7.2)

For a family `y : Fin k → A` in a `ℚ`-algebra, `artIndep_box y D` is the `ℚ`-span of the
monomials `y^α` with every exponent `αᵢ ≤ D` (the image of `MvPolynomial.restrictDegree`).

* `artIndep_box_finrank_le` (the dimension bound): if `y₀, …, yₙ` are algebraically dependent,
  then `dim artIndep_box y D = O((D + 1)ⁿ)`, one power less than the number of variables. A
  relation `Q ≠ 0` of degree `q` kills the image of `Q · (box of size D - q)`, so the dimension
  is at most `(D + 1)^{n+1} - (D - q + 1)^{n+1} ≤ (n + 1) q (D + 1)ⁿ`.
* Multiplicativity, monotonicity and exhaustion of the box filtration.
* `artIndep_box_deriv`: if a derivation `d` satisfies `S · d(yᵢ) ∈ box(c₀)` for all `i`, then
  `S · d(box(D)) ⊆ box(D + c₀)` (chain rule `artIndep_derivation_aeval`).
-/

noncomputable section

open PowerSeries

namespace Ising3D

/-- Membership in `restrictDegree` in terms of the individual degrees. -/
theorem artIndep_mem_restrictDegree_iff {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R)
    (D : ℕ) : p ∈ MvPolynomial.restrictDegree σ R D ↔ ∀ i, p.degreeOf i ≤ D := by
  simp only [MvPolynomial.mem_restrictDegree, MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  exact ⟨fun h i s hs ↦ h s hs i, fun h s hs i ↦ h i s hs⟩

/-- `restrictDegree` is monotone in the degree bound. -/
theorem artIndep_restrictDegree_mono {σ R : Type*} [CommSemiring R] {D D' : ℕ} (h : D ≤ D')
    {p : MvPolynomial σ R} (hp : p ∈ MvPolynomial.restrictDegree σ R D) :
    p ∈ MvPolynomial.restrictDegree σ R D' := by
  rw [artIndep_mem_restrictDegree_iff] at hp ⊢
  exact fun i ↦ (hp i).trans h

/-- Products of polynomials of individual degrees `≤ D` and `≤ D'` have individual degrees
`≤ D + D'`. -/
theorem artIndep_restrictDegree_mul {σ R : Type*} [CommSemiring R] {D D' : ℕ}
    {p q : MvPolynomial σ R} (hp : p ∈ MvPolynomial.restrictDegree σ R D)
    (hq : q ∈ MvPolynomial.restrictDegree σ R D') :
    p * q ∈ MvPolynomial.restrictDegree σ R (D + D') := by
  rw [artIndep_mem_restrictDegree_iff] at hp hq ⊢
  exact fun i ↦ (MvPolynomial.degreeOf_mul_le i p q).trans (add_le_add (hp i) (hq i))

/-- Partial derivatives do not increase individual degrees. -/
theorem artIndep_pderiv_mem_restrictDegree {σ R : Type*} [CommSemiring R] {D : ℕ}
    {p : MvPolynomial σ R} (hp : p ∈ MvPolynomial.restrictDegree σ R D) (i : σ) :
    MvPolynomial.pderiv i p ∈ MvPolynomial.restrictDegree σ R D := by
  classical
  rw [MvPolynomial.mem_restrictDegree] at hp ⊢
  intro s hs j
  have hs' : s + Finsupp.single i 1 ∈ p.support := by
    rw [MvPolynomial.mem_support_iff] at hs ⊢
    rw [MvPolynomial.coeff_pderiv] at hs
    exact left_ne_zero_of_mul hs
  have := hp _ hs' j
  rw [Finsupp.add_apply] at this
  omega

/-- The polynomials in `k` variables of individual degrees `≤ D` form a space of dimension
`(D + 1)^k`. -/
theorem artIndep_finrank_restrictDegree (K : Type*) [Field K] (k D : ℕ) :
    Module.finrank K (MvPolynomial.restrictDegree (Fin k) K D) = (D + 1) ^ k := by
  have h := Module.finrank_eq_nat_card_basis
    (MvPolynomial.basisRestrictSupport K {n : Fin k →₀ ℕ | ∀ i, n i ≤ D})
  refine h.trans ?_
  let e : {n : Fin k →₀ ℕ | ∀ i, n i ≤ D} ≃ (Fin k → Fin (D + 1)) :=
    { toFun := fun s i ↦ ⟨s.1 i, Nat.lt_succ_of_le (s.2 i)⟩
      invFun := fun f ↦ ⟨Finsupp.equivFunOnFinite.symm fun i ↦ (f i : ℕ), fun i ↦ by
        simpa using Nat.lt_succ_iff.mp (f i).2⟩
      left_inv := fun s ↦ by ext i; simp
      right_inv := fun f ↦ by ext i; simp }
  rw [Nat.card_congr e]
  simp

/-- `(b + t)^{k+1} ≤ b^{k+1} + (k + 1) t (b + t)^k`. -/
theorem artIndep_pow_succ_le (b t k : ℕ) :
    (b + t) ^ (k + 1) ≤ b ^ (k + 1) + (k + 1) * t * (b + t) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : b ^ (k + 1) ≤ (b + t) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_add_right b t) _
    calc (b + t) ^ (k + 1 + 1) = (b + t) * (b + t) ^ (k + 1) := by ring
      _ ≤ (b + t) * (b ^ (k + 1) + (k + 1) * t * (b + t) ^ k) := Nat.mul_le_mul_left _ ih
      _ = b * b ^ (k + 1) + t * b ^ (k + 1) + (k + 1) * t * (b + t) ^ (k + 1) := by ring
      _ ≤ b * b ^ (k + 1) + t * (b + t) ^ (k + 1) + (k + 1) * t * (b + t) ^ (k + 1) := by
        gcongr
      _ = b ^ (k + 1 + 1) + (k + 1 + 1) * t * (b + t) ^ (k + 1) := by ring

/-- The box filtration: the `ℚ`-span of the monomials `y^α` with all exponents `αᵢ ≤ D`. -/
def artIndep_box {A : Type*} [CommRing A] [Algebra ℚ A] {k : ℕ} (y : Fin k → A) (D : ℕ) :
    Submodule ℚ A :=
  Submodule.map (MvPolynomial.aeval y).toLinearMap (MvPolynomial.restrictDegree (Fin k) ℚ D)

section Box

variable {A : Type*} [CommRing A] [Algebra ℚ A] {k : ℕ} (y : Fin k → A)

/-- The pieces of the box filtration are finite-dimensional. -/
instance artIndep_box_finite (D : ℕ) : Module.Finite ℚ (artIndep_box y D) := by
  unfold artIndep_box
  infer_instance

/-- The box filtration is monotone. -/
theorem artIndep_box_mono {D D' : ℕ} (h : D ≤ D') : artIndep_box y D ≤ artIndep_box y D' := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, artIndep_restrictDegree_mono h hp, rfl⟩

/-- The box filtration is multiplicative. -/
theorem artIndep_box_mul {D D' : ℕ} {a b : A} (ha : a ∈ artIndep_box y D)
    (hb : b ∈ artIndep_box y D') : a * b ∈ artIndep_box y (D + D') := by
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨q, hq, rfl⟩ := hb
  exact ⟨p * q, artIndep_restrictDegree_mul hp hq, by simp⟩

/-- `1` lies in the zeroth piece. -/
theorem artIndep_one_mem_box : (1 : A) ∈ artIndep_box y 0 := by
  refine ⟨1, ?_, by simp⟩
  rw [SetLike.mem_coe, artIndep_mem_restrictDegree_iff]
  intro i
  rw [MvPolynomial.degreeOf_one]

/-- The generators lie in the first piece. -/
theorem artIndep_mem_box_var (i : Fin k) : y i ∈ artIndep_box y 1 := by
  refine ⟨MvPolynomial.X i, ?_, by simp⟩
  rw [SetLike.mem_coe, artIndep_mem_restrictDegree_iff]
  intro j
  classical
  rw [MvPolynomial.degreeOf_X]
  split_ifs <;> omega

/-- Every element of `ℚ[y]` lies in some piece of the box filtration. -/
theorem artIndep_exists_mem_box {a : A} (ha : a ∈ Algebra.adjoin ℚ (Set.range y)) :
    ∃ D, a ∈ artIndep_box y D := by
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  obtain ⟨p, rfl⟩ := ha
  refine ⟨p.totalDegree, p, ?_, rfl⟩
  exact MvPolynomial.restrictTotalDegree_le_restrictDegree _ _ _
    ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl)

/-- **Chain rule.** `d(p(y)) = Σᵢ (∂ᵢ p)(y) · d(yᵢ)` for a derivation `d`. -/
theorem artIndep_derivation_aeval (d : Derivation ℚ A A) (p : MvPolynomial (Fin k) ℚ) :
    d (MvPolynomial.aeval y p) =
      ∑ i, MvPolynomial.aeval y (MvPolynomial.pderiv i p) * d (y i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p j hp =>
    have hs : ∑ i, MvPolynomial.aeval y
        (MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial (Fin k) ℚ)) * d (y i) =
          d (y j) := by
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hij)]; simp) (by simp)]
      simp
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, ← hs,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      MvPolynomial.aeval_X]
    ring

/-- **Derivatives in the box filtration.** If `S · d(yᵢ) ∈ box(c₀)` for every `i`, then
`S · d(a) ∈ box(D + c₀)` for every `a ∈ box(D)`. -/
theorem artIndep_box_deriv (d : Derivation ℚ A A) (S : A) (c₀ : ℕ)
    (hS : ∀ i, S * d (y i) ∈ artIndep_box y c₀) {D : ℕ} {a : A} (ha : a ∈ artIndep_box y D) :
    S * d a ∈ artIndep_box y (D + c₀) := by
  obtain ⟨p, hp, rfl⟩ := ha
  change S * d (MvPolynomial.aeval y p) ∈ _
  rw [artIndep_derivation_aeval, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [mul_left_comm]
  exact artIndep_box_mul y ⟨_, artIndep_pderiv_mem_restrictDegree hp i, rfl⟩ (hS i)

/-- **The Hilbert bound.** If `y₀, …, yₙ` are algebraically dependent over `ℚ`, the pieces of
the box filtration have dimension `O((D + 1)ⁿ)`. -/
theorem artIndep_box_finrank_le {n : ℕ} (y : Fin (n + 1) → A)
    (hy : ¬ AlgebraicIndependent ℚ y) :
    ∃ K : ℕ, ∀ D : ℕ, Module.finrank ℚ (artIndep_box y D) ≤ K * (D + 1) ^ n := by
  classical
  obtain ⟨Q, hQ, hQ0⟩ : ∃ Q : MvPolynomial (Fin (n + 1)) ℚ,
      MvPolynomial.aeval y Q = 0 ∧ Q ≠ 0 := by
    rw [algebraicIndependent_iff] at hy
    push Not at hy
    exact hy
  set q := Q.totalDegree with hq
  have hQq : Q ∈ MvPolynomial.restrictDegree (Fin (n + 1)) ℚ q :=
    MvPolynomial.restrictTotalDegree_le_restrictDegree _ _ _
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl)
  refine ⟨(n + 2) * q, fun D ↦ ?_⟩
  set V := MvPolynomial.restrictDegree (Fin (n + 1)) ℚ D with hV
  let φ : V →ₗ[ℚ] A := (MvPolynomial.aeval y).toLinearMap ∘ₗ V.subtype
  have hrange : LinearMap.range φ = artIndep_box y D := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  rw [← hrange]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [artIndep_finrank_restrictDegree] at hrk
  have hmono : (n + 1) * q * (D + 1) ^ n ≤ (n + 2) * q * (D + 1) ^ n :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  by_cases hqD : q ≤ D
  · set W := MvPolynomial.restrictDegree (Fin (n + 1)) ℚ (D - q)
    let ψ : W →ₗ[ℚ] V := LinearMap.codRestrict V
      (LinearMap.mulLeft ℚ Q ∘ₗ W.subtype) fun p ↦ by
        have := artIndep_restrictDegree_mul hQq p.2
        rwa [Nat.add_sub_cancel' hqD] at this
    have hψ : Function.Injective ψ := by
      intro p p' h
      have h' : Q * (p : MvPolynomial (Fin (n + 1)) ℚ) = Q * p' := congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel₀ hQ0 h')
    have hψker : LinearMap.range ψ ≤ LinearMap.ker φ := by
      rintro _ ⟨p, rfl⟩
      rw [LinearMap.mem_ker]
      change MvPolynomial.aeval y (Q * (p : MvPolynomial (Fin (n + 1)) ℚ)) = 0
      rw [map_mul, hQ, zero_mul]
    have h1 : Module.finrank ℚ (LinearMap.range ψ) = (D - q + 1) ^ (n + 1) := by
      rw [LinearMap.finrank_range_of_inj hψ, artIndep_finrank_restrictDegree]
    have h2 := Submodule.finrank_mono hψker
    have h3 := artIndep_pow_succ_le (D - q + 1) q n
    rw [show D - q + 1 + q = D + 1 by omega] at h3
    rw [h1] at h2
    generalize Module.finrank ℚ (LinearMap.range φ) = a at hrk ⊢
    generalize Module.finrank ℚ (LinearMap.ker φ) = b at hrk h2
    generalize (n + 1) * q * (D + 1) ^ n = c at h3 hmono
    omega
  · have h4 : (D + 1) ^ (n + 1) ≤ (n + 2) * q * (D + 1) ^ n := by
      calc (D + 1) ^ (n + 1) = (D + 1) * (D + 1) ^ n := by ring
        _ ≤ q * (D + 1) ^ n := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (n + 2) * q * (D + 1) ^ n := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _
          (by omega))
    omega

end Box

end Ising3D
