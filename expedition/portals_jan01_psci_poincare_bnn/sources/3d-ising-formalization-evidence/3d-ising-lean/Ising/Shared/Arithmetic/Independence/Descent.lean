import Ising.Shared.Arithmetic.Independence.Definitions

/-!
# Constant-field descent and transcendence tools (Lemma 7.1 of the article)

* `artIndep_descent` (stage Z0, Lemma 7.1): algebraic independence over `ℚ` of rational power
  series passes to their images in `ℂ⟦z⟧` (apply `ℚ`-linear functionals `ℂ → ℚ` to the
  coefficients of a complex relation).
* `artIndep_of_isAlgebraic`: if `x₁, …, xₙ` are algebraically independent and each `xᵢ` is
  algebraic over `R[y₁, …, yₙ]`, then `y₁, …, yₙ` are algebraically independent (rank count in
  Mathlib's algebraic-independence matroid). This gives the transfers between `H, u` and
  `F, P` in Theorem 1.3.
* `artIndep_snoc_iff`: independence of `(x, a)` is independence of `x` plus transcendence of `a`
  over `R[x]`.
* `artIndep_isAlgebraic_of_mul_mem`, `artIndep_exists_simple_root`: elementary algebraicity
  facts (division by a nonzero element; a simple root of an annihilating polynomial).
-/

noncomputable section

open PowerSeries

namespace Ising3D

/-- Formal differentiation commutes with a change of coefficients. -/
theorem artIndep_derivative_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : R⟦X⟧) : PowerSeries.derivative (map φ f) = map φ (PowerSeries.derivative f) := by
  ext n
  simp [PowerSeries.coeff_derivative]

/-- **Stage Z0 (Lemma 7.1, constant-field descent).** Algebraic independence over `ℚ` of a
family of rational series passes to their images over `ℂ`. -/
theorem artIndep_descent {ι : Type*} (f : ι → ℚ⟦X⟧) (hf : AlgebraicIndependent ℚ f) :
    AlgebraicIndependent ℂ fun i ↦ map (algebraMap ℚ ℂ) (f i) := by
  classical
  rw [algebraicIndependent_iff] at hf ⊢
  intro P hP
  refine MvPolynomial.ext _ _ fun s ↦ ?_
  change P.coeff s = 0
  refine (Module.forall_dual_apply_eq_zero_iff ℚ (P.coeff s)).mp fun lam ↦ ?_
  set Q : MvPolynomial ι ℚ :=
    ∑ t ∈ P.support, MvPolynomial.monomial t (lam (P.coeff t)) with hQ
  have hQc : Q.coeff s = lam (P.coeff s) := by
    rw [hQ, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hs
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hs, map_zero]
  -- the monomials `M_t = Π_i f_i^{t_i}`
  set M : (ι →₀ ℕ) → ℚ⟦X⟧ := fun t ↦ t.prod fun i k ↦ f i ^ k with hM
  have hmonC : ∀ (t : ι →₀ ℕ) (a : ℂ),
      MvPolynomial.aeval (fun i ↦ map (algebraMap ℚ ℂ) (f i)) (MvPolynomial.monomial t a) =
        a • map (algebraMap ℚ ℂ) (M t) := by
    intro t a
    rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def, hM, map_finsuppProd]
    simp only [map_pow]
  have hmonQ : ∀ (t : ι →₀ ℕ) (a : ℚ),
      MvPolynomial.aeval f (MvPolynomial.monomial t a) = a • M t := by
    intro t a
    rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  have hQ0 : MvPolynomial.aeval f Q = 0 := by
    ext n
    have h1 := congrArg (fun F : ℂ⟦X⟧ ↦ lam (PowerSeries.coeff n F)) hP
    simp only [map_zero] at h1
    rw [map_zero, ← h1, hQ, map_sum, map_sum]
    conv_rhs => rw [P.as_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hmonQ, hmonC, PowerSeries.coeff_smul, PowerSeries.coeff_smul, PowerSeries.coeff_map,
      eq_ratCast, smul_eq_mul, smul_eq_mul, mul_comm (P.coeff t), ← Rat.smul_def, map_smul,
      smul_eq_mul, mul_comm]
  rw [← hQc, hf Q hQ0]
  rfl

/-- Independence of a family extended by one element: `(x, a)` is algebraically independent iff
`x` is and `a` is transcendental over `R[x]`. -/
theorem artIndep_snoc_iff {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ}
    (x : Fin n → A) (a : A) :
    AlgebraicIndependent R (Fin.snoc x a : Fin (n + 1) → A) ↔
      AlgebraicIndependent R x ∧ Transcendental (Algebra.adjoin R (Set.range x)) a := by
  rw [← AlgebraicIndependent.option_iff]
  refine algebraicIndependent_equiv' finSuccEquivLast ?_
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [finSuccEquivLast_last]
  · simp [finSuccEquivLast_castSucc]

/-- If `c ∈ B` is nonzero and `c a ∈ B` (in a domain), then `a` is algebraic over `B`. -/
theorem artIndep_isAlgebraic_of_mul_mem {R A : Type*} [CommRing R] [CommRing A] [IsDomain A]
    [Algebra R A] (B : Subalgebra R A) {c a : A} (hc : c ∈ B) (hc0 : c ≠ 0) (hca : c * a ∈ B) :
    IsAlgebraic B a := by
  refine ⟨Polynomial.C (⟨c, hc⟩ : B) * Polynomial.X - Polynomial.C (⟨c * a, hca⟩ : B), ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun P : Polynomial B ↦ P.coeff 1) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C, one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h1
    exact hc0 (congrArg Subtype.val h1)
  · simp [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_mul]

/-- An element algebraic over a subalgebra `B` of a `ℚ`-algebra domain is a simple root of some
polynomial over `B` (take an annihilating polynomial of minimal degree). -/
theorem artIndep_exists_simple_root {A : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A]
    (B : Subalgebra ℚ A) {a : A} (h : IsAlgebraic B a) :
    ∃ P : Polynomial B, Polynomial.aeval a P = 0 ∧
      Polynomial.aeval a (Polynomial.derivative P) ≠ 0 := by
  classical
  have : HasUniqueDiv B := .of_module_rat B
  have hex : ∃ d : ℕ, ∃ G : Polynomial B, G ≠ 0 ∧ Polynomial.aeval a G = 0 ∧
      G.natDegree = d := by
    obtain ⟨G, hG0, hG⟩ := h
    exact ⟨_, G, hG0, hG, rfl⟩
  obtain ⟨G, hG0, hG, hGd⟩ := Nat.find_spec hex
  refine ⟨G, hG, fun hD ↦ ?_⟩
  by_cases hG' : Polynomial.derivative G = 0
  · have hC := Polynomial.eq_C_of_derivative_eq_zero hG'
    rw [hC, Polynomial.aeval_C] at hG
    have h0 : G.coeff 0 = 0 := Subtype.val_injective (by simpa using hG)
    exact hG0 (by rw [hC, h0, map_zero])
  · have hlt : (Polynomial.derivative G).natDegree < G.natDegree :=
      Polynomial.natDegree_derivative_lt fun h0 ↦ hG' (Polynomial.derivative_of_natDegree_zero h0)
    have := Nat.find_min' hex ⟨_, hG', hD, rfl⟩
    omega

/-- **Transfer of algebraic independence.** If `x₁, …, xₙ` are algebraically independent over
a field `R` in a domain `A` and every `xᵢ` is algebraic over `R[y₁, …, yₙ]`, then
`y₁, …, yₙ` are algebraically independent (their rank in the algebraic-independence matroid is
at least that of the `xᵢ`, namely `n`). -/
theorem artIndep_of_isAlgebraic {R A : Type*} [Field R] [CommRing A] [IsDomain A] [Algebra R A]
    {n : ℕ} {x y : Fin n → A} (hx : AlgebraicIndependent R x)
    (hxy : ∀ i, IsAlgebraic (Algebra.adjoin R (Set.range y)) (x i)) :
    AlgebraicIndependent R y := by
  classical
  set M := AlgebraicIndependent.matroid R A
  have hI : M.Indep (Set.range x) :=
    AlgebraicIndependent.matroid_indep_iff.mpr hx.to_subtype_range
  have hsub : Set.range x ⊆ M.closure (Set.range y) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    exact hxy i
  have h1 : (Set.range x).encard = ENat.card (Fin n) := hx.injective.encard_range
  have h2 : (Set.range x).encard ≤ M.eRk (Set.range y) := by
    rw [← Matroid.eRk_closure_eq]
    exact hI.encard_le_eRk_of_subset hsub
  have h3 : M.eRk (Set.range y) ≤ (Set.range y).encard := M.eRk_le_encard _
  have h4 : (Set.range y).encard ≤ (Set.univ : Set (Fin n)).encard := by
    rw [← Set.image_univ]
    exact Set.encard_image_le _ _
  have h5 : (Set.univ : Set (Fin n)).encard = ENat.card (Fin n) := Set.encard_univ _
  have hinj : Function.Injective y := by
    rw [← Set.injOn_univ]
    refine Set.finite_univ.injOn_of_encard_image_eq ?_
    rw [Set.image_univ]
    exact le_antisymm h4 (by rw [h5, ← h1]; exact h2.trans h3)
  have hIy : M.Indep (Set.range y) := by
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range y)]
    exact le_antisymm h3 (by rw [h1, ← h5] at h2; exact h4.trans h2)
  exact (algebraicIndependent_subtype_range hinj).mp
    (AlgebraicIndependent.matroid_indep_iff.mp hIy)

end Ising3D
