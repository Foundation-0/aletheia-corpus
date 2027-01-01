import Ising.Shared.Arithmetic.Integrality.EisensteinSubring
import Ising.Shared.Arithmetic.Integrality.ExpCongruence
import Ising.Shared.Analysis.PowerSeries.ExpSubstAux
import Ising.Shared.Arithmetic.Integrality.IntegralSubringAux

/-!
# An algebraic power series whose exponential has algebraic-integer coefficients vanishes
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The subring `{x ∈ ℂ | s x ∈ A for some natural number s prime to ℓ}` of `ℓ`-integral
elements over a subring `A ⊆ ℂ`. -/
def primeLocalSubring (A : Subring ℂ) (ℓ : ℕ) (hℓ : ℓ.Prime) : Subring ℂ where
  carrier := {x | ∃ s : ℕ, ¬ ℓ ∣ s ∧ (s : ℂ) * x ∈ A}
  mul_mem' := by
    rintro x y ⟨s, hs, hsx⟩ ⟨t, ht, hty⟩
    refine ⟨s * t, fun h ↦ (hℓ.dvd_mul.mp h).elim hs ht, ?_⟩
    convert A.mul_mem hsx hty using 1
    push_cast
    ring
  one_mem' := ⟨1, hℓ.not_dvd_one, by simp⟩
  add_mem' := by
    rintro x y ⟨s, hs, hsx⟩ ⟨t, ht, hty⟩
    refine ⟨s * t, fun h ↦ (hℓ.dvd_mul.mp h).elim hs ht, ?_⟩
    convert A.add_mem (A.mul_mem (natCast_mem A t) hsx) (A.mul_mem (natCast_mem A s) hty)
      using 1
    push_cast
    ring
  zero_mem' := ⟨1, hℓ.not_dvd_one, by simp⟩
  neg_mem' := by
    rintro x ⟨s, hs, hsx⟩
    exact ⟨s, hs, by simpa using A.neg_mem hsx⟩

/-- The subring `primeLocalSubring A ℓ hℓ` is closed under division by naturals prime
to `ℓ`. -/
theorem div_natCast_mem_primeLocalSubring (A : Subring ℂ) (ℓ : ℕ) (hℓ : ℓ.Prime) (s : ℕ)
    (hs : ¬ ℓ ∣ s) (x : ℂ) (hx : x ∈ primeLocalSubring A ℓ hℓ) :
    x / (s : ℂ) ∈ primeLocalSubring A ℓ hℓ := by
  obtain ⟨t, ht, htx⟩ := hx
  have hs0 : (s : ℂ) ≠ 0 := by
    intro h
    exact hs (by rw [Nat.cast_eq_zero.mp h]; exact dvd_zero ℓ)
  refine ⟨t * s, fun h ↦ (hℓ.dvd_mul.mp h).elim ht hs, ?_⟩
  convert htx using 1
  push_cast
  field_simp

/-- A nonzero algebraic integer in a subring `A` divides a nonzero natural number in `A`. -/
theorem exists_mul_eq_natCast_of_isIntegral (A : Subring ℂ) {x : ℂ} (hx : x ∈ A)
    (hint : IsIntegral ℤ x) (hx0 : x ≠ 0) :
    ∃ y ∈ A, ∃ N : ℕ, N ≠ 0 ∧ x * y = (N : ℂ) := by
  obtain ⟨y, hy, k, hk0, hxy⟩ := exists_mul_eq_intCast_of_isIntegral A hx hint hx0
  refine ⟨y * k, A.mul_mem hy (intCast_mem A k), k.natAbs ^ 2,
    pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hk0), ?_⟩
  have h : ((k.natAbs ^ 2 : ℕ) : ℤ) = k ^ 2 := by
    rw [Nat.cast_pow]
    exact Int.natAbs_sq k
  have h' : ((k.natAbs ^ 2 : ℕ) : ℂ) = (k : ℂ) ^ 2 := by
    rw [← Int.cast_natCast, h, Int.cast_pow]
  rw [h', ← mul_assoc, hxy, sq]

/-- Eisenstein's theorem with a natural denominator: the coefficients of an algebraic power
series with coefficients in `ℚ · A` lie in `A[1/D]` for a single nonzero natural `D`. -/
theorem exists_natCast_pow_mul_coeff_mem (A : Subring ℂ) (hA : ∀ x ∈ A, IsIntegral ℤ x)
    (P : ℂ⟦X⟧) (hP : ∀ n : ℕ, ∃ N : ℕ, N ≠ 0 ∧ (N : ℂ) * PowerSeries.coeff n P ∈ A)
    (halg : IsAlgebraic ℂ[X] P) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ n : ℕ, ∃ m : ℕ, (D : ℂ) ^ m * PowerSeries.coeff n P ∈ A := by
  obtain ⟨c, hc, hc0, hcP⟩ := exists_pow_mul_coeff_mem_subring A P (fun n ↦ by
    obtain ⟨N, hN0, hN⟩ := hP n
    exact ⟨N, natCast_mem A N, Nat.cast_ne_zero.mpr hN0, hN⟩) halg
  obtain ⟨y, hy, D, hD0, hcy⟩ := exists_mul_eq_natCast_of_isIntegral A hc (hA c hc) hc0
  refine ⟨D, hD0, fun n ↦ ?_⟩
  obtain ⟨m, hm⟩ := hcP n
  refine ⟨m, ?_⟩
  rw [← hcy, mul_pow, mul_comm (c ^ m), mul_assoc]
  exact A.mul_mem (A.pow_mem hy m) hm

/-- Reduction modulo a maximal ideal `𝔪` containing the prime `ℓ`: if `F` has constant
coefficient `1` and every positive-degree coefficient of `F ^ ℓ` lies in `𝔪`, then so does
every positive-degree coefficient of `F`. -/
theorem coeff_mem_of_coeff_pow_mem {R : Type*} [CommRing R] (𝔪 : Ideal R) [𝔪.IsMaximal]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ𝔪 : (ℓ : R) ∈ 𝔪) (F : R⟦X⟧)
    (hF0 : PowerSeries.constantCoeff F = 1)
    (hF : ∀ n : ℕ, n ≠ 0 → PowerSeries.coeff n (F ^ ℓ) ∈ 𝔪) (n : ℕ) (hn : n ≠ 0) :
    PowerSeries.coeff n F ∈ 𝔪 := by
  let := Ideal.Quotient.field 𝔪
  have := Fact.mk hℓ
  have : CharP (R ⧸ 𝔪) ℓ := (CharP.charP_iff_prime_eq_zero hℓ).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔪), Ideal.Quotient.eq_zero_iff_mem]
    exact hℓ𝔪)
  have h1 : (PowerSeries.map (Ideal.Quotient.mk 𝔪) F) ^ ℓ = 1 := by
    rw [← map_pow]
    ext k
    rw [PowerSeries.coeff_map, PowerSeries.coeff_one]
    split_ifs with hk
    · subst hk
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hF0, one_pow, map_one]
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (hF k hk)
  have h2 := congrArg (PowerSeries.coeff n) (eq_one_of_pow_char_eq_one ℓ _ h1)
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_one, hn, ite_false] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.mp h2

/-- Let `A ⊆ ℂ` be a subring of algebraic integers. If `P ∈ t ℂ⟦t⟧` has coefficients in
`ℚ · A`, its exponential has coefficients in `A`, and `P` is algebraic over `ℂ[t]`, then
`P = 0`. -/
theorem eq_zero_of_isAlgebraic_of_exp_mem_subring (A : Subring ℂ)
    (hA : ∀ x ∈ A, IsIntegral ℤ x) (P : ℂ⟦X⟧) (hP0 : PowerSeries.constantCoeff P = 0)
    (hP : ∀ n : ℕ, ∃ N : ℕ, N ≠ 0 ∧ (N : ℂ) * PowerSeries.coeff n P ∈ A)
    (hE : ∀ n : ℕ, PowerSeries.coeff n ((PowerSeries.exp ℂ).subst P) ∈ A)
    (halg : IsAlgebraic ℂ[X] P) : P = 0 := by
  by_contra hPne
  set E := (PowerSeries.exp ℂ).subst P with hEdef
  obtain ⟨D, hD0, hDP⟩ := exists_natCast_pow_mul_coeff_mem A hA P hP halg
  obtain ⟨n₁, hn₁, he₁⟩ := exists_coeff_exp_subst_ne_zero P hP0 hPne
  obtain ⟨y₁, hy₁, K, hK0, hK⟩ :=
    exists_mul_eq_natCast_of_isIntegral A (hE n₁) (hA _ (hE n₁)) he₁
  obtain ⟨ℓ, hℓbig, hℓ⟩ := Nat.exists_infinite_primes (D * K + 1)
  have hDK : D ≤ D * K := Nat.le_mul_of_pos_right D (Nat.pos_of_ne_zero hK0)
  have hKD : K ≤ D * K := Nat.le_mul_of_pos_left K (Nat.pos_of_ne_zero hD0)
  have hℓD : ¬ ℓ ∣ D := fun h ↦ by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) h
    omega
  have hℓK : ¬ ℓ ∣ K := fun h ↦ by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hK0) h
    omega
  obtain ⟨𝔪, h𝔪, hℓ𝔪⟩ := exists_isMaximal_natCast_mem A hA ℓ hℓ
  have hnot : ∀ s : ℕ, ¬ ℓ ∣ s → (s : A) ∉ 𝔪 := fun s hs ↦ by
    have := intCast_notMem_of_not_dvd A 𝔪 h𝔪.ne_top ℓ hℓ hℓ𝔪 s (by exact_mod_cast hs)
    simpa using this
  have hPB : ∀ n, PowerSeries.coeff n P ∈ primeLocalSubring A ℓ hℓ := fun n ↦ by
    obtain ⟨m, hm⟩ := hDP n
    exact ⟨D ^ m, fun h ↦ hℓD (hℓ.dvd_of_dvd_pow h), by push_cast; exact hm⟩
  let EA : A⟦X⟧ := PowerSeries.mk fun n ↦ ⟨PowerSeries.coeff n E, hE n⟩
  have hEA : PowerSeries.map A.subtype EA = E := by
    ext n
    simp [EA]
  have hEA0 : PowerSeries.constantCoeff EA = 1 := by
    apply Subtype.ext
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [EA, PowerSeries.coeff_mk, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hEdef, constantCoeff_exp_subst P hP0]
    rfl
  have hpow : ∀ n : ℕ, n ≠ 0 → PowerSeries.coeff n (EA ^ ℓ) ∈ 𝔪 := by
    intro n hn
    obtain ⟨y, ⟨s, hs, hsy⟩, hy⟩ := exists_coeff_exp_subst_pow_eq_natCast_mul
      (primeLocalSubring A ℓ hℓ) ℓ hℓ (div_natCast_mem_primeLocalSubring A ℓ hℓ) P hP0 hPB n hn
    have hc : ((PowerSeries.coeff n (EA ^ ℓ) : A) : ℂ) = PowerSeries.coeff n (E ^ ℓ) := by
      rw [← hEA, ← map_pow, PowerSeries.coeff_map]
      rfl
    have heq : (s : A) * PowerSeries.coeff n (EA ^ ℓ) = (ℓ : A) * ⟨_, hsy⟩ := by
      apply Subtype.ext
      push_cast
      rw [hc, hy]
      ring
    have hmem : (s : A) * PowerSeries.coeff n (EA ^ ℓ) ∈ 𝔪 := heq ▸ 𝔪.mul_mem_right _ hℓ𝔪
    exact (h𝔪.isPrime.mem_or_mem hmem).resolve_left (hnot s hs)
  have h₁ := coeff_mem_of_coeff_pow_mem 𝔪 ℓ hℓ hℓ𝔪 EA hEA0 hpow n₁ hn₁
  have hKmem : (K : A) ∈ 𝔪 := by
    have : (K : A) = PowerSeries.coeff n₁ EA * ⟨y₁, hy₁⟩ := by
      apply Subtype.ext
      simp [EA, hK]
    rw [this]
    exact 𝔪.mul_mem_right _ h₁
  exact hnot K hℓK hKmem

end Ising3D
