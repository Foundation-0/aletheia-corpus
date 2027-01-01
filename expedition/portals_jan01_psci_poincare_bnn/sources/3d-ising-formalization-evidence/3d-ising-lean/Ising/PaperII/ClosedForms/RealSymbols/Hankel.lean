import Ising.PaperII.ClosedForms.RealSymbols.Definitions

/-!
# Stage NoGoG, part 2: the moments of a self-adjoint Laurent polynomial

The map `a(z) ↦ conj(a)(z⁻¹)` on Laurent polynomials in the angles (`noGoG_conj`: conjugate the
coefficients and negate the exponents) is a ring endomorphism; on the torus it is the complex
conjugation of the values. A Laurent polynomial is self-adjoint (`noGoG_SelfAdjoint`) exactly
when it is fixed by this map (`noGoG_selfAdjoint_iff`), so the self-adjoint elements are closed
under powers, sums and multiplication by real numbers.

For a self-adjoint `b` the constant term of `b · b` is `Σ_β b_β b_{-β} = Σ_β |b_β|²`
(`noGoG_coeff_mul_self`). Applied to `b = Σ_i ξ_i a^{i+1}` with real `ξ_i` this gives the
positivity of the Hankel form of the moments `⟨a^{k+2}⟩` (`noGoG_hankel_nonneg`):

`Σ_{i,j ≤ K} ξ_i ξ_j ⟨a^{i+j+2}⟩ = ⟨b · b⟩ ≥ 0`.

All of this is algebra of Laurent polynomials; no integral is used.
-/

set_option autoImplicit false

namespace Ising3D

/-- The ring endomorphism `a(z) ↦ conj(a)(z⁻¹)` of the Laurent polynomials in `m` angles: the
coefficients are conjugated and the exponents negated. On the torus it conjugates the
values. -/
noncomputable def noGoG_conj (m : ℕ) : onsager_Angle m →+* onsager_Angle m :=
  (AddMonoidAlgebra.mapRingHom (Fin m →₀ ℤ) (starRingEnd ℂ)).comp
    (AddMonoidAlgebra.mapDomainRingEquiv ℂ (AddEquiv.neg (Fin m →₀ ℤ))).toRingHom

/-- The coefficient of `z^b` in `noGoG_conj m x` is the conjugate of the coefficient of
`z^{-b}` in `x`. -/
theorem noGoG_coeff_conj {m : ℕ} (x : onsager_Angle m) (b : Fin m →₀ ℤ) :
    (noGoG_conj m x).coeff b = (starRingEnd ℂ) (x.coeff (-b)) := by
  rw [noGoG_conj, RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom]
  congr 1
  change ((AddMonoidAlgebra.mapDomainRingEquiv ℂ (AddEquiv.neg (Fin m →₀ ℤ))) x).coeff b = _
  rw [AddMonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]
  rfl

/-- A Laurent polynomial is self-adjoint if and only if it is fixed by `noGoG_conj`. -/
theorem noGoG_selfAdjoint_iff {m : ℕ} (a : onsager_Angle m) :
    noGoG_SelfAdjoint a ↔ noGoG_conj m a = a := by
  constructor
  · intro h
    ext b
    rw [noGoG_coeff_conj, h b, Complex.conj_conj]
  · intro h b
    have h2 := noGoG_coeff_conj a (-b)
    rwa [h, neg_neg] at h2

/-- The map `noGoG_conj` is an involution. -/
theorem noGoG_conj_conj {m : ℕ} (x : onsager_Angle m) :
    noGoG_conj m (noGoG_conj m x) = x := by
  ext b
  rw [noGoG_coeff_conj, noGoG_coeff_conj, neg_neg, Complex.conj_conj]

/-- Examples of self-adjoint Laurent polynomials: for every `x` the "real part"
`x + conj(x)(z⁻¹)`, which is `2 Re x` on the torus, is self-adjoint. For `x = z_j` this is
`2 cos θ_j`. -/
theorem noGoG_selfAdjoint_add_conj {m : ℕ} (x : onsager_Angle m) :
    noGoG_SelfAdjoint (x + noGoG_conj m x) := by
  rw [noGoG_selfAdjoint_iff, map_add, noGoG_conj_conj, add_comm]

/-- Examples of self-adjoint Laurent polynomials: for every `x` the product
`x · conj(x)(z⁻¹)`, which is `|x|²` on the torus, is self-adjoint. -/
theorem noGoG_selfAdjoint_mul_conj {m : ℕ} (x : onsager_Angle m) :
    noGoG_SelfAdjoint (x * noGoG_conj m x) := by
  rw [noGoG_selfAdjoint_iff, map_mul, noGoG_conj_conj, mul_comm]

/-- The zero Laurent polynomial is self-adjoint. -/
theorem noGoG_selfAdjoint_zero (m : ℕ) : noGoG_SelfAdjoint (0 : onsager_Angle m) := by
  rw [noGoG_selfAdjoint_iff, map_zero]

/-- Powers of a self-adjoint Laurent polynomial are self-adjoint. -/
theorem noGoG_selfAdjoint_pow {m : ℕ} {a : onsager_Angle m} (ha : noGoG_SelfAdjoint a)
    (n : ℕ) : noGoG_SelfAdjoint (a ^ n) := by
  rw [noGoG_selfAdjoint_iff] at ha ⊢
  rw [map_pow, ha]

/-- Finite sums of self-adjoint Laurent polynomials are self-adjoint. -/
theorem noGoG_selfAdjoint_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → onsager_Angle m)
    (hf : ∀ i ∈ s, noGoG_SelfAdjoint (f i)) : noGoG_SelfAdjoint (∑ i ∈ s, f i) := by
  rw [noGoG_selfAdjoint_iff, map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (noGoG_selfAdjoint_iff _).1 (hf i hi)

/-- A real multiple of a self-adjoint Laurent polynomial is self-adjoint. -/
theorem noGoG_selfAdjoint_smul {m : ℕ} {a : onsager_Angle m} (ha : noGoG_SelfAdjoint a)
    (r : ℝ) : noGoG_SelfAdjoint ((r : ℂ) • a) := by
  intro b
  rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, ha b, smul_eq_mul,
    smul_eq_mul, map_mul, Complex.conj_ofReal]

/-- **The constant term of the square of a self-adjoint Laurent polynomial** is the sum of the
squared moduli of its coefficients: `⟨b · b⟩ = Σ_β b_β b_{-β} = Σ_β |b_β|²`. -/
theorem noGoG_coeff_mul_self {m : ℕ} {b : onsager_Angle m} (hb : noGoG_SelfAdjoint b) :
    (b * b).coeff 0 =
      ((∑ h ∈ b.coeff.support, Complex.normSq (b.coeff h) : ℝ) : ℂ) := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [add_zero, hb h, Complex.mul_conj]

/-- **Positivity of the Hankel form of the moments.** For a self-adjoint Laurent polynomial `a`
in any number of angles, every `K` and every real `ξ_0, …, ξ_K`, the complex number
`Σ_{i,j ≤ K} ξ_i ξ_j ⟨a^{i+j+2}⟩` is a nonnegative real number: it is the constant term of
`b · b` for the self-adjoint `b = Σ_i ξ_i a^{i+1}`. -/
theorem noGoG_hankel_nonneg {m : ℕ} {a : onsager_Angle m} (ha : noGoG_SelfAdjoint a) (K : ℕ)
    (ξ : ℕ → ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧
      ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
        ((ξ i * ξ j : ℝ) : ℂ) * (a ^ (i + j + 2)).coeff 0 = (r : ℂ) := by
  set b : onsager_Angle m := ∑ i ∈ Finset.range (K + 1), (ξ i : ℂ) • a ^ (i + 1) with hb
  have hsa : noGoG_SelfAdjoint b :=
    noGoG_selfAdjoint_sum _ _ fun i _ ↦ noGoG_selfAdjoint_smul (noGoG_selfAdjoint_pow ha _) _
  have hbb : b * b = ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
      ((ξ i * ξ j : ℝ) : ℂ) • a ^ (i + j + 2) := by
    rw [hb, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_smul_comm, ← pow_add, Complex.ofReal_mul]
    congr 2
    omega
  refine ⟨∑ h ∈ b.coeff.support, Complex.normSq (b.coeff h),
    Finset.sum_nonneg fun h _ ↦ Complex.normSq_nonneg _, ?_⟩
  rw [← noGoG_coeff_mul_self hsa, hbb, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

end Ising3D
