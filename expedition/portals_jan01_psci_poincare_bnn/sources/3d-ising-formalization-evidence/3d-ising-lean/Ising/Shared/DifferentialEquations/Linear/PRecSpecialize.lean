import Ising.Shared.DifferentialEquations.Linear.PRecBasic

/-!
# Specialising a parameter to `1` in a polynomial recurrence

Let `F : ℕ → ℕ → K` be a double sequence (think of `F h k` as the coefficient of `y^h u^k` of a
series `Φ(y, u) ∈ K[u]⟦y⟧`) which satisfies a non-trivial linear recurrence whose coefficients
are polynomials in the first index and which involves backward shifts in both indices (i.e.
`Φ` is annihilated by a non-zero operator `∑ p_{a,c}(θ_y) y^a u^c`).  If every row `F h ·` is
finitely supported, the row sums `f h = ∑_k F h k = Φ(y, 1)_h` form a P-recursive sequence.

The proof divides the operator by the largest power of `u - 1` that divides all its coefficients
(this is harmless because `K[u]` is a domain) and then evaluates at `u = 1`.
-/

noncomputable section

open scoped Polynomial

namespace Ising3D

variable {K : Type*} [Field K]

/-- The coefficients of the generating polynomial `∑_{j < B} g_j u^j` of a sequence `g` which
vanishes from `B` on are the `g k`, for every `k`. -/
theorem prec_spec_coeff_row (g : ℕ → K) (B : ℕ) (hB : ∀ k : ℕ, B ≤ k → g k = 0) (k : ℕ) :
    (∑ j ∈ Finset.range B, Polynomial.C (g j) * Polynomial.X ^ j : K[X]).coeff k = g k := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · exact (hB k (by simpa using hk)).symm

/-- The value at `u = 1` of the generating polynomial `∑_{j < B} g_j u^j` is `∑_{j < B} g_j`. -/
theorem prec_spec_eval_row (g : ℕ → K) (B : ℕ) :
    (∑ j ∈ Finset.range B, Polynomial.C (g j) * Polynomial.X ^ j : K[X]).eval 1 =
      ∑ j ∈ Finset.range B, g j := by
  simp [Polynomial.eval_finsetSum]

/-- **Coefficient extraction.** If `Φ h ∈ K[u]` has coefficients `F h ·`, the two-index
recurrence for `F` is the identity `∑_{a ≤ h} P_a(h - a) Φ_{h - a} = 0` in `K[u]`, where
`P_a(x) = ∑_c p_{a,c}(x) u^c`. -/
theorem prec_spec_poly_rel (F : ℕ → ℕ → K) (N : ℕ) (p : Fin (N + 1) → Fin (N + 1) → K[X])
    (hrel : ∀ h k : ℕ, ∑ a : Fin (N + 1), ∑ c : Fin (N + 1),
      (if (a : ℕ) ≤ h ∧ (c : ℕ) ≤ k then
        (p a c).eval ((h - a : ℕ) : K) * F (h - a) (k - c) else 0) = 0)
    (Φ : ℕ → K[X]) (hΦ : ∀ h k : ℕ, (Φ h).coeff k = F h k) (h : ℕ) :
    ∑ a : Fin (N + 1), (if (a : ℕ) ≤ h then
      (∑ c : Fin (N + 1),
        Polynomial.C ((p a c).eval ((h - a : ℕ) : K)) * Polynomial.X ^ (c : ℕ)) * Φ (h - a)
      else 0) = 0 := by
  ext k
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero, ← hrel h k]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : (a : ℕ) ≤ h
  · simp only [ha, ↓reduceIte, true_and, Finset.sum_mul, Polynomial.finsetSum_coeff, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', hΦ, mul_ite, mul_zero]
  · simp [ha]

/-- **Division by a power of `u - 1`.** For a non-zero family `p`, the polynomials
`P_a(x) = ∑_c p_{a,c}(x) u^c` have a common factor `(u - 1)^j` whose cofactors are the
specialisations of one polynomial `QQ` over `Fin (N + 1) → K[X]` with `QQ(1) ≠ 0`. -/
theorem prec_spec_divide (N : ℕ) (p : Fin (N + 1) → Fin (N + 1) → K[X]) (hp : p ≠ 0) :
    ∃ (j : ℕ) (QQ : (Fin (N + 1) → K[X])[X]), QQ.eval 1 ≠ 0 ∧
      ∀ (a : Fin (N + 1)) (x : K),
        (∑ c : Fin (N + 1), Polynomial.C ((p a c).eval x) * Polynomial.X ^ (c : ℕ) : K[X]) =
          (Polynomial.X - Polynomial.C 1) ^ j *
            QQ.map ((Polynomial.evalRingHom x).comp (Pi.evalRingHom (fun _ ↦ K[X]) a)) := by
  set PP : (Fin (N + 1) → K[X])[X] :=
    ∑ c : Fin (N + 1), Polynomial.C (fun a ↦ p a c) * Polynomial.X ^ (c : ℕ) with hPP
  have hcoeff : ∀ c : Fin (N + 1), PP.coeff c = fun a ↦ p a c := by
    intro c
    rw [hPP, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Fin.val_inj]
    rw [Finset.sum_ite_eq]
    simp
  have hPP0 : PP ≠ 0 := by
    intro h0
    apply hp
    funext a c
    have h1 := congrFun (hcoeff c) a
    rw [h0] at h1
    simpa using h1.symm
  obtain ⟨QQ, hQQ, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd PP hPP0 1
  refine ⟨PP.rootMultiplicity 1, QQ, fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0), ?_⟩
  intro a x
  have h1 := congrArg
    (Polynomial.map ((Polynomial.evalRingHom x).comp (Pi.evalRingHom (fun _ ↦ K[X]) a))) hQQ
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, map_one] at h1
  rw [← h1, hPP]
  simp [Polynomial.map_sum]

/-- **Specialisation at `u = 1`.** A double sequence `F` with finitely supported rows which
satisfies a non-trivial recurrence `∑_{a,c} p_{a,c}(h - a) F(h - a, k - c) = 0` (all `h, k`,
terms with `a > h` or `c > k` omitted) has P-recursive row sums. -/
theorem prec_specialize_one (F : ℕ → ℕ → K) (N : ℕ) (p : Fin (N + 1) → Fin (N + 1) → K[X])
    (hp : p ≠ 0)
    (hrel : ∀ h k : ℕ, ∑ a : Fin (N + 1), ∑ c : Fin (N + 1),
      (if (a : ℕ) ≤ h ∧ (c : ℕ) ≤ k then
        (p a c).eval ((h - a : ℕ) : K) * F (h - a) (k - c) else 0) = 0)
    (f : ℕ → K)
    (hf : ∀ h : ℕ, ∃ B : ℕ, (∀ k : ℕ, B ≤ k → F h k = 0) ∧
      f h = ∑ k ∈ Finset.range B, F h k) :
    IsPRecursive f := by
  choose B hB hfB using hf
  set Φ : ℕ → K[X] :=
    fun h ↦ ∑ k ∈ Finset.range (B h), Polynomial.C (F h k) * Polynomial.X ^ k with hΦ
  have hΦc : ∀ h k : ℕ, (Φ h).coeff k = F h k :=
    fun h k ↦ prec_spec_coeff_row (F h) (B h) (hB h) k
  have hΦe : ∀ h : ℕ, (Φ h).eval 1 = f h := fun h ↦ by
    rw [hfB h]
    exact prec_spec_eval_row (F h) (B h)
  obtain ⟨j, QQ, hQ1, hQQ⟩ := prec_spec_divide N p hp
  refine isPRecursive_of_backward f N (QQ.eval 1) hQ1 fun n ↦ ?_
  have h1 := prec_spec_poly_rel F N p hrel Φ hΦc n
  have h2 : (Polynomial.X - Polynomial.C 1 : K[X]) ^ j * ∑ a : Fin (N + 1),
      (if (a : ℕ) ≤ n then
        QQ.map ((Polynomial.evalRingHom ((n - a : ℕ) : K)).comp
          (Pi.evalRingHom (fun _ ↦ K[X]) a)) * Φ (n - a)
      else 0) = 0 := by
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun a _ ↦ ?_) h1
    split_ifs
    · rw [hQQ, mul_assoc]
    · rw [mul_zero]
  have h3 := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 1))
  have h4 := congrArg (Polynomial.eval 1) h3
  rw [Polynomial.eval_finsetSum, Polynomial.eval_zero] at h4
  refine Eq.trans (Finset.sum_congr rfl fun a _ ↦ ?_) h4
  split_ifs
  · rw [Polynomial.eval_mul, Polynomial.eval_one_map, hΦe]
    rfl
  · rw [Polynomial.eval_zero]

end Ising3D
