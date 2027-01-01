import Ising.Shared.Anisotropic.Reduction.Triangular
import Ising.Shared.Consequences.DifferentialEquations.BivariateObstruction

/-!
# Spreading out: the reduction steps shared by C27 and C28

* `spread_reduce`: a non-trivial algebraic differential equation for a power series `g₀` over the
  fraction field `K` of a domain `R` gives a non-zero polynomial in the Euler jets `θ^k g₀` with
  coefficients in `R[X]` (Euler derivatives by `spread_theta_of_deriv`, then clearing of
  denominators);
* `spread_descent_complex`, `spread_exists_embedding`: lemma A for an embedding `ℚ(X) → ℂ`
  given by a transcendental number;
* `spread_transfer`: transport of a polynomial relation along ring homomorphisms;
* `spread_mixedJet`: the jets `δ^a ∂_q^b G` of a two-variable series over an arbitrary
  commutative ring, and `spread_no_relation_rat`, the form of C23 over `ℚ`: no non-zero
  polynomial with coefficients in `ℚ[q, u]` vanishes on the jets of the equal-transverse germ;
* `spread_no_relation_delta`: in particular no non-zero polynomial vanishes on the `δ^k F`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-- **Reduction to Euler jets with polynomial coefficients.** Let `K` be the fraction field of
the domain `R` and `g₀` a power series over `K`. If a non-zero polynomial with coefficients in
`K[X]` vanishes on the derivatives `g₀^{(k)}`, then a non-zero polynomial with coefficients in
`R[X]` vanishes on the Euler derivatives `θ^k g₀`. -/
theorem spread_reduce {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (g₀ : K⟦X⟧) (P₀ : MvPolynomial ℕ K[X]) (hP₀ : P₀ ≠ 0)
    (h : MvPolynomial.aeval (fun k ↦ spread_iterDeriv k g₀) P₀ = 0) :
    ∃ P₁ : MvPolynomial ℕ R[X], P₁ ≠ 0 ∧
      MvPolynomial.eval₂
        ((algebraMap K[X] K⟦X⟧).comp (Polynomial.mapRingHom (algebraMap R K)))
        (fun k ↦ spread_iterTheta k g₀) P₁ = 0 := by
  obtain ⟨P', hP', hθ⟩ := spread_theta_of_deriv g₀ P₀ hP₀ h
  obtain ⟨d, P₁, hd, hP₁⟩ := spread_clear_denominators (R := R) P'
  refine ⟨P₁, ?_, ?_⟩
  · intro h0
    rw [h0, map_zero] at hP₁
    have hd' : algebraMap R K d ≠ 0 := fun hz ↦
      hd (IsFractionRing.injective R K (hz.trans (map_zero _).symm))
    have hC : (MvPolynomial.C (Polynomial.C (algebraMap R K d)) : MvPolynomial ℕ K[X]) ≠ 0 := by
      intro hz
      exact hd' (Polynomial.C_eq_zero.mp (MvPolynomial.C_eq_zero.mp hz))
    exact mul_ne_zero hC hP' hP₁.symm
  · rw [← MvPolynomial.eval₂_map, hP₁, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      ← MvPolynomial.aeval_def, hθ, mul_zero]

/-- **Transport of a relation.** Given a commutative square of coefficient rings
`α ∘ f ∘ ρ = β ∘ g` and families with `α (JA k) = β (JB k)`, `β` injective: a polynomial `P`
whose image under `ρ` vanishes on `JA` vanishes on `JB`. -/
theorem spread_transfer {σ R S A B C : Type*} [CommRing R] [CommRing S] [CommRing A]
    [CommRing B] [CommRing C] (f : S →+* A) (g : R →+* B) (ρ : R →+* S) (α : A →+* C)
    (β : B →+* C) (hβ : Function.Injective β) (hcoef : α.comp (f.comp ρ) = β.comp g)
    (JA : σ → A) (JB : σ → B) (hJ : ∀ k, α (JA k) = β (JB k)) (P : MvPolynomial σ R)
    (h : MvPolynomial.eval₂ f JA (MvPolynomial.map ρ P) = 0) :
    MvPolynomial.eval₂ g JB P = 0 := by
  apply hβ
  rw [map_zero, MvPolynomial.eval₂_comp_left, ← hcoef]
  have hJ' : (⇑β ∘ JB) = (⇑α ∘ JA) := funext fun k ↦ (hJ k).symm
  rw [hJ', ← MvPolynomial.eval₂_comp_left, ← MvPolynomial.eval₂_map, h, map_zero]

/-- **Lemma A for an embedding into `ℂ`.** If the base change along a field embedding
`φ : K → ℂ` of a power series `g₀` over `K` satisfies an algebraic differential equation over
`ℂ[X]`, then `g₀` satisfies one over `K[X]`. -/
theorem spread_descent_complex {K : Type*} [Field K] (φ : K →+* ℂ) (g₀ : K⟦X⟧)
    (h : SatisfiesADE (PowerSeries.map φ g₀)) :
    ∃ P₀ : MvPolynomial ℕ K[X], P₀ ≠ 0 ∧
      MvPolynomial.aeval (fun k ↦ spread_iterDeriv k g₀) P₀ = 0 := by
  obtain ⟨P, hP0, hP⟩ := h
  let _ : Algebra K ℂ := φ.toAlgebra
  refine spread_descent (fun k ↦ spread_iterDeriv k g₀) P hP0 ?_
  have hJ : (fun k ↦ PowerSeries.map (algebraMap K ℂ) (spread_iterDeriv k g₀)) =
      fun k ↦ iterDeriv k (PowerSeries.map φ g₀) := by
    funext k
    rw [← spread_iterDeriv_complex, ← spread_iterDeriv_map]
    rfl
  rw [hJ]
  exact hP

/-- **Spreading out a transcendental number.** For transcendental `x ∈ ℂ` the evaluation
`ℚ[X] → ℂ`, `X ↦ x`, extends to a field embedding `φ : ℚ(X) → ℂ`, and `RatFunc.eval` at `x` is
that embedding. -/
theorem spread_exists_embedding (x : ℂ) (hx : Transcendental ℚ x) :
    ∃ φ : RatFunc ℚ →+* ℂ,
      (∀ p : ℚ[X], φ (algebraMap ℚ[X] (RatFunc ℚ) p) = Polynomial.aeval x p) ∧
      ∀ r : RatFunc ℚ, RatFunc.eval (algebraMap ℚ ℂ) x r = φ r := by
  have hinj : Function.Injective (Polynomial.aeval (R := ℚ) x).toRingHom :=
    transcendental_iff_injective.mp hx
  refine ⟨RatFunc.liftRingHom (Polynomial.aeval (R := ℚ) x).toRingHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj), fun p ↦ ?_, fun r ↦ ?_⟩
  · rw [RatFunc.liftRingHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one,
      div_one]
    rfl
  · rw [RatFunc.liftRingHom_apply]
    rfl

variable {A : Type*} [CommRing A]

/-- The structure map `A[q, u] → A⟦q, u⟧` is the coercion of polynomials to power series. -/
theorem spread_algebraMap_mvCoe {σ : Type*} (c : MvPolynomial σ A) :
    algebraMap (MvPolynomial σ A) (MvPowerSeries σ A) c = (c : MvPowerSeries σ A) := by
  rw [MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self, MvPowerSeries.map_id]
  rfl

/-- The jet `δ^a ∂_q^b G`, `δ = u ∂_u`, of a two-variable series over a commutative ring (the
library's `mixedJet` is the case of complex coefficients). -/
def spread_mixedJet (G : MvPowerSeries (Fin 2) A) (a b : ℕ) : MvPowerSeries (Fin 2) A :=
  (fun H ↦ MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 H)^[a] ((⇑(MvPowerSeries.pderiv 0))^[b] G)

/-- Over `ℂ`, `spread_mixedJet` is `mixedJet`. -/
theorem spread_mixedJet_complex (G : MvPowerSeries (Fin 2) ℂ) (a b : ℕ) :
    spread_mixedJet G a b = mixedJet G a b :=
  rfl

/-- One more `δ`. -/
theorem spread_mixedJet_succ_left (G : MvPowerSeries (Fin 2) A) (a b : ℕ) :
    spread_mixedJet G (a + 1) b =
      MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 (spread_mixedJet G a b) := by
  rw [spread_mixedJet, Function.iterate_succ_apply', ← spread_mixedJet]

variable {B : Type*} [CommRing B]

/-- Partial derivatives commute with a change of the coefficient ring. -/
theorem spread_map_pderiv (ψ : A →+* B) (i : Fin 2) (G : MvPowerSeries (Fin 2) A) :
    MvPowerSeries.map ψ (MvPowerSeries.pderiv i G) =
      MvPowerSeries.pderiv i (MvPowerSeries.map ψ G) := by
  ext m
  simp [MvPowerSeries.coeff_pderiv]

/-- The jets commute with a change of the coefficient ring. -/
theorem spread_mixedJet_map (ψ : A →+* B) (G : MvPowerSeries (Fin 2) A) (a b : ℕ) :
    spread_mixedJet (MvPowerSeries.map ψ G) a b =
      MvPowerSeries.map ψ (spread_mixedJet G a b) := by
  induction a with
  | zero =>
    induction b with
    | zero => rfl
    | succ b ih =>
      have h : ∀ H : MvPowerSeries (Fin 2) A, spread_mixedJet H 0 (b + 1) =
          MvPowerSeries.pderiv 0 (spread_mixedJet H 0 b) := fun H ↦ by
        simp only [spread_mixedJet, Function.iterate_zero, id_eq]
        rw [Function.iterate_succ_apply']
      have h' : ∀ H : MvPowerSeries (Fin 2) B, spread_mixedJet H 0 (b + 1) =
          MvPowerSeries.pderiv 0 (spread_mixedJet H 0 b) := fun H ↦ by
        simp only [spread_mixedJet, Function.iterate_zero, id_eq]
        rw [Function.iterate_succ_apply']
      rw [h, h', ih, spread_map_pderiv]
  | succ a ih =>
    rw [spread_mixedJet_succ_left, spread_mixedJet_succ_left, ih, map_mul, spread_map_pderiv,
      MvPowerSeries.map_X]

/-- **C23 over `ℚ`.** No non-zero polynomial with coefficients in `ℚ[q, u]` vanishes on the jets
`δ^a ∂_q^b F` of the equal-transverse germ. -/
theorem spread_no_relation_rat (Q : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) ℚ))
    (hQ : MvPolynomial.aeval
      (fun ab : ℕ × ℕ ↦ spread_mixedJet equalTransverse ab.1 ab.2) Q = 0) : Q = 0 := by
  by_contra hne
  have hinj : Function.Injective
      (MvPolynomial.map (σ := ℕ × ℕ) (MvPolynomial.map (σ := Fin 2) (algebraMap ℚ ℂ))) :=
    MvPolynomial.map_injective _ (MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective)
  refine equalTransverse_no_ADE
    ⟨MvPolynomial.map (MvPolynomial.map (algebraMap ℚ ℂ)) Q, fun h0 ↦ hne (hinj ?_), ?_⟩
  · rw [h0, map_zero]
  have hcoef : (algebraMap (MvPolynomial (Fin 2) ℂ) (MvPowerSeries (Fin 2) ℂ)).comp
      (MvPolynomial.map (algebraMap ℚ ℂ)) =
      (MvPowerSeries.map (algebraMap ℚ ℂ)).comp
        (algebraMap (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_rat
        (((algebraMap (MvPolynomial (Fin 2) ℂ) (MvPowerSeries (Fin 2) ℂ)).comp
          (MvPolynomial.map (algebraMap ℚ ℂ))).comp MvPolynomial.C)
        (((MvPowerSeries.map (algebraMap ℚ ℂ)).comp
          (algebraMap (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ))).comp
            MvPolynomial.C)) r
    · intro i
      simp [spread_algebraMap_mvCoe]
  have hjet : (fun ab : ℕ × ℕ ↦
      mixedJet (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse) ab.1 ab.2) =
      ⇑(MvPowerSeries.map (algebraMap ℚ ℂ)) ∘
        fun ab : ℕ × ℕ ↦ spread_mixedJet equalTransverse ab.1 ab.2 := by
    funext ab
    rw [Function.comp_apply, ← spread_mixedJet_map, spread_mixedJet_complex]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcoef, hjet,
    ← MvPolynomial.eval₂_comp_left, ← MvPolynomial.aeval_def, hQ, map_zero]

/-- No non-zero polynomial with coefficients in `ℚ[q, u]` vanishes on the Euler jets `δ^k F`,
`δ = u ∂_u`, of the equal-transverse germ. -/
theorem spread_no_relation_delta (P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℚ))
    (hP : MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ))
      (fun k ↦ spread_mixedJet equalTransverse k 0) P = 0) : P = 0 := by
  have hinj : Function.Injective (fun k : ℕ ↦ ((k, 0) : ℕ × ℕ)) := fun a b h ↦ by
    simpa using h
  apply MvPolynomial.rename_injective _ hinj
  rw [map_zero]
  apply spread_no_relation_rat
  rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_def]
  exact hP

end

end Ising3D
