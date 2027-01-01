import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.Definitions

/-!
# Chudnovsky's theorem over `ℚ`: basic vocabulary

Definitions shared by all files of the proof of `chudnovsky_galochkin`:

* `chudIntPoly` — the subring of `ℚ[X]` of polynomials with integer coefficients;
* `chudL1` — the `ℓ¹` norm of a rational polynomial (a rational number);
* `ChudGVec` — the G-bounds (sizes and common denominators) for a vector of power series;
* `ChudPade` — the type-II Padé condition `X ^ K ∣ Q f_i - P_i`.

The action of `ℚ[X]` on `PowerSeries ℚ` is written `•`, as in the rest of the library; it is
definitionally multiplication by the coerced polynomial (`chud_smul_eq_coe_mul`).
-/

open Polynomial

namespace Ising3D

/-! ### The action of polynomials on power series -/

/-- The action of a polynomial on a power series is multiplication by its coercion. -/
theorem chud_smul_eq_coe_mul (p : ℚ[X]) (f : PowerSeries ℚ) :
    p • f = (p : PowerSeries ℚ) * f := rfl

/-- Coefficients of `p • f` for a polynomial `p` and a power series `f`. -/
theorem chud_coeff_smul (p : ℚ[X]) (f : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (p • f) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, p.coeff x.1 * PowerSeries.coeff x.2 f := by
  rw [chud_smul_eq_coe_mul, PowerSeries.coeff_mul]
  simp only [Polynomial.coeff_coe]

/-- The iterated derivative in the library's format, one step. -/
theorem chud_iterate_derivative_succ (P : PowerSeries ℚ) (i : ℕ) :
    (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i + 1] P =
      PowerSeries.derivative ((fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P) :=
  Function.iterate_succ_apply' _ _ _

/-! ### Integrality -/

/-- The subring of `ℚ[X]` of polynomials all of whose coefficients are integers. -/
noncomputable def chudIntPoly : Subring ℚ[X] := (Polynomial.mapRingHom (Int.castRingHom ℚ)).range

/-- A rational polynomial is integral iff each coefficient is an integer. -/
theorem chudIntPoly_mem_iff (p : ℚ[X]) : p ∈ chudIntPoly ↔ ∀ k, ∃ z : ℤ, p.coeff k = z := by
  unfold chudIntPoly
  rw [Polynomial.mem_map_range]
  refine forall_congr' fun k ↦ ?_
  simp only [RingHom.mem_range, eq_intCast]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩, fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩⟩

/-- The image of an integer polynomial is integral. -/
theorem chudIntPoly_map_mem (w : ℤ[X]) : w.map (Int.castRingHom ℚ) ∈ chudIntPoly :=
  ⟨w, rfl⟩

/-- An integral rational polynomial is the image of an integer polynomial. -/
theorem chudIntPoly_exists_map {p : ℚ[X]} (hp : p ∈ chudIntPoly) :
    ∃ w : ℤ[X], w.map (Int.castRingHom ℚ) = p := hp

/-- Integer multiples of integral polynomials are integral (rational scalar action). -/
theorem chudIntPoly_int_smul_mem (z : ℤ) {p : ℚ[X]} (hp : p ∈ chudIntPoly) :
    (z : ℚ) • p ∈ chudIntPoly := by
  rw [chudIntPoly_mem_iff] at hp ⊢
  intro k
  obtain ⟨w, hw⟩ := hp k
  exact ⟨z * w, by rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hw]; push_cast; rfl⟩

/-- Natural multiples of integral polynomials are integral (rational scalar action). -/
theorem chudIntPoly_nat_smul_mem (m : ℕ) {p : ℚ[X]} (hp : p ∈ chudIntPoly) :
    (m : ℚ) • p ∈ chudIntPoly := by
  simpa using chudIntPoly_int_smul_mem (m : ℤ) hp

/-- The derivative of an integral polynomial is integral. -/
theorem chudIntPoly_derivative_mem {p : ℚ[X]} (hp : p ∈ chudIntPoly) :
    derivative p ∈ chudIntPoly := by
  obtain ⟨w, rfl⟩ := hp
  exact ⟨derivative w, by simp [Polynomial.derivative_map]⟩

/-- Hasse derivatives of an integral polynomial are integral. -/
theorem chudIntPoly_hasseDeriv_mem (k : ℕ) {p : ℚ[X]} (hp : p ∈ chudIntPoly) :
    hasseDeriv k p ∈ chudIntPoly := by
  obtain ⟨w, rfl⟩ := hp
  exact ⟨hasseDeriv k w, by simp [Polynomial.hasseDeriv_map]⟩

/-! ### The `ℓ¹` norm -/

/-- The `ℓ¹` norm `|p|₁ = Σ_k |coeff_k p|` of a rational polynomial. -/
noncomputable def chudL1 (p : ℚ[X]) : ℚ := ∑ k ∈ p.support, |p.coeff k|

/-- The `ℓ¹` norm is nonnegative. -/
theorem chudL1_nonneg (p : ℚ[X]) : 0 ≤ chudL1 p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The `ℓ¹` norm as a sum over any finite set containing the support. -/
theorem chudL1_eq_sum_of_subset {p : ℚ[X]} {S : Finset ℕ} (h : p.support ⊆ S) :
    chudL1 p = ∑ k ∈ S, |p.coeff k| := by
  unfold chudL1
  refine Finset.sum_subset h fun k _ hk ↦ ?_
  rw [Polynomial.notMem_support_iff.mp hk, abs_zero]

/-- The `ℓ¹` norm as a sum over an initial segment containing all degrees. -/
theorem chudL1_eq_sum_range {p : ℚ[X]} {N : ℕ} (h : p.natDegree < N) :
    chudL1 p = ∑ k ∈ Finset.range N, |p.coeff k| :=
  chudL1_eq_sum_of_subset fun k hk ↦
    Finset.mem_range.mpr ((Polynomial.le_natDegree_of_mem_supp k hk).trans_lt h)

/-- Each coefficient is bounded by the `ℓ¹` norm. -/
theorem chud_abs_coeff_le_chudL1 (p : ℚ[X]) (k : ℕ) : |p.coeff k| ≤ chudL1 p := by
  by_cases hk : k ∈ p.support
  · exact Finset.single_le_sum (f := fun k ↦ |p.coeff k|) (fun _ _ ↦ abs_nonneg _) hk
  · rw [Polynomial.notMem_support_iff.mp hk, abs_zero]
    exact chudL1_nonneg p

/-- The `ℓ¹` norm of the zero polynomial. -/
@[simp] theorem chudL1_zero : chudL1 0 = 0 := by simp [chudL1]

/-- A polynomial of degree at most `N` with coefficients bounded by `b` has `ℓ¹` norm at most
`(N + 1) b`. -/
theorem chudL1_le_of_coeff_le {p : ℚ[X]} {N : ℕ} {b : ℚ} (hdeg : p.natDegree ≤ N)
    (hb : ∀ k, |p.coeff k| ≤ b) : chudL1 p ≤ (N + 1) * b := by
  rw [chudL1_eq_sum_range (Nat.lt_succ_of_le hdeg)]
  calc ∑ k ∈ Finset.range (N + 1), |p.coeff k| ≤ ∑ _k ∈ Finset.range (N + 1), b :=
        Finset.sum_le_sum fun k _ ↦ hb k
    _ = (N + 1) * b := by simp

/-- The `ℓ¹` norm is absolutely homogeneous. -/
theorem chudL1_smul (r : ℚ) (p : ℚ[X]) : chudL1 (r • p) = |r| * chudL1 p := by
  have hsub : (r • p).support ⊆ p.support := Polynomial.support_smul r p
  rw [chudL1_eq_sum_of_subset hsub]
  unfold chudL1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, abs_mul]

/-- The `ℓ¹` norm of a truncated power series. -/
theorem chudL1_trunc (K : ℕ) (F : PowerSeries ℚ) :
    chudL1 (PowerSeries.trunc K F) = ∑ k ∈ Finset.range K, |PowerSeries.coeff k F| := by
  have hsub : (PowerSeries.trunc K F).support ⊆ Finset.range K := by
    intro k hk
    rw [Polynomial.mem_support_iff, PowerSeries.coeff_trunc] at hk
    by_contra hk'
    rw [Finset.mem_range] at hk'
    simp only [hk', ↓reduceIte, ne_eq, not_true_eq_false] at hk
  rw [chudL1_eq_sum_of_subset hsub]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [PowerSeries.coeff_trunc]
  simp only [Finset.mem_range.mp hk, ↓reduceIte]

/-- A nonzero integral polynomial has `ℓ¹` norm at least `1`. -/
theorem chudL1_one_le {p : ℚ[X]} (hp : p ∈ chudIntPoly) (hp0 : p ≠ 0) : 1 ≤ chudL1 p := by
  obtain ⟨k, hk⟩ : ∃ k, p.coeff k ≠ 0 := by
    by_contra h
    push Not at h
    exact hp0 (by ext k; simpa using h k)
  obtain ⟨z, hz⟩ := (chudIntPoly_mem_iff p).mp hp k
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hk (by simpa using hz)
  calc (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs hz0
    _ = |p.coeff k| := by rw [hz]
    _ ≤ chudL1 p := chud_abs_coeff_le_chudL1 p k

/-! ### G-bounds for vectors of power series -/

/-- The G-bounds for a vector `f` of power series with constant `C ≥ 1`:
`|coeff_k f_i| ≤ C ^ (k + 1)`, and for every `K` the coefficients of index `≤ K` of all the
`f_i` have a common denominator `d` with `1 ≤ d ≤ C ^ (K + 1)`. -/
def ChudGVec {n : ℕ} (f : Fin n → PowerSeries ℚ) (C : ℝ) : Prop :=
  1 ≤ C ∧ (∀ i k, |((PowerSeries.coeff k (f i) : ℚ) : ℝ)| ≤ C ^ (k + 1)) ∧
    ∀ K : ℕ, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ C ^ (K + 1) ∧
      ∀ i, ∀ k ≤ K, ∃ z : ℤ, (d : ℚ) * PowerSeries.coeff k (f i) = z

/-! ### The Padé condition -/

/-- The type-II Padé condition of order `K`: `X ^ K` divides `Q f_i - P_i` for every `i`. -/
def ChudPade {n : ℕ} (f : Fin n → PowerSeries ℚ) (K : ℕ) (Q : ℚ[X]) (P : Fin n → ℚ[X]) :
    Prop :=
  ∀ i, (PowerSeries.X : PowerSeries ℚ) ^ K ∣ Q • f i - (P i : PowerSeries ℚ)

/-- The Padé condition, coefficientwise: `Q f_i` and `P_i` agree below degree `K`. -/
theorem chudPade_iff_coeff {n : ℕ} (f : Fin n → PowerSeries ℚ) (K : ℕ) (Q : ℚ[X])
    (P : Fin n → ℚ[X]) :
    ChudPade f K Q P ↔ ∀ i, ∀ k < K, PowerSeries.coeff k (Q • f i) = (P i).coeff k := by
  unfold ChudPade
  refine forall_congr' fun i ↦ ?_
  rw [PowerSeries.X_pow_dvd_iff]
  refine forall_congr' fun k ↦ forall_congr' fun _ ↦ ?_
  rw [map_sub, Polynomial.coeff_coe, sub_eq_zero]

/-- The Padé condition is monotone in the order. -/
theorem chudPade_mono {n : ℕ} {f : Fin n → PowerSeries ℚ} {K K' : ℕ} {Q : ℚ[X]}
    {P : Fin n → ℚ[X]} (h : ChudPade f K Q P) (hK : K' ≤ K) : ChudPade f K' Q P :=
  fun i ↦ (pow_dvd_pow _ hK).trans (h i)

end Ising3D
