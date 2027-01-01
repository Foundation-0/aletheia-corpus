import Ising.PaperII.DifferentialAlgebra.Layers.Layers

set_option autoImplicit false

/-!
# Paper II, Appendix I: the degree of `𝓛 C` and the convexity step

Two ingredients of the proof of lem:degreegap that do not involve the series `g`.

**The operator degree (App. I l.121-138, eq:degreeL).** For polynomials `A_j ∈ k[t]`, not all
zero, and `𝓛 = Σ_j A_j ∂_t^j`, put `e = max_{A_j ≠ 0} (deg A_j - j)`. The coefficient of
`t^{d+e}` in `𝓛 C`, `d = deg C`, is `lc(C) · Σ_{deg A_j - j = e} lc(A_j) (d)_j`
(`p2Q_operator_coeff`), a nonzero polynomial in `d` (`p2Q_operator_indicial_ne_zero`), so
`deg(𝓛 C) = deg C + e` for all `C` of large enough degree (`p2Q_degreeL`). To avoid negative
exponents the first two statements are written for `t^r 𝓛` with `r ≥ j` for all `j`.

**Convexity (App. I l.146-152).** For a sequence `φ : ℕ → ℝ` with `φ 0 = 0` and
nondecreasing increments, the capped weight
`F_a(σ) = φ(σ)` for `σ ≤ a`, `F_a(σ) = φ(a) + φ(σ - a)` for `σ > a`,
is superadditive on `i + j ≤ 2a` (`p2Q_cap_superadd`). This is the statement "transferring
one unit from a smaller positive index to a larger one can only increase the sum of the
convex bounds, up to the cap; concentrating the indices leaves at most two positive entries".
-/

open scoped Polynomial

namespace Ising3D

noncomputable section

/-! ## The operator degree -/

section Operator

variable {k : Type*} [Field k]

/-- The coefficient of `t^d` in `t^i C^{(i)}`, `d = deg C`, is `(d)_i · lc(C)`:
differentiation `i` times lowers the degree by `i` (App. I l.122-123). -/
theorem p2Q_coeff_X_pow_mul_iterate_derivative (C : k[X]) (i : ℕ) :
    (Polynomial.X ^ i * Polynomial.derivative^[i] C).coeff C.natDegree =
      (C.natDegree.descFactorial i : k) * C.leadingCoeff := by
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with h
  · rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel h, nsmul_eq_mul]
    rfl
  · rw [Nat.descFactorial_of_lt (not_le.mp h), Nat.cast_zero, zero_mul]

/-- `t^i C^{(i)}` has degree at most `deg C`. -/
theorem p2Q_natDegree_X_pow_mul_iterate_derivative (C : k[X]) (i : ℕ) :
    (Polynomial.X ^ i * Polynomial.derivative^[i] C).natDegree ≤ C.natDegree := by
  rcases le_or_gt i C.natDegree with h | h
  · refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 := Polynomial.natDegree_X_pow_le (R := k) i
    have h2 := Polynomial.natDegree_iterate_derivative C i
    omega
  · rw [Polynomial.iterate_derivative_eq_zero h, mul_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _

/-- `t^r 𝓛 C = Σ_i (t^{r-i} A_i) (t^i C^{(i)})`. -/
theorem p2Q_operator_shift (V : Finset ℕ) (a : ℕ → k[X]) (r : ℕ) (hr : ∀ i ∈ V, i ≤ r)
    (C : k[X]) :
    Polynomial.X ^ r * ∑ i ∈ V, a i * Polynomial.derivative^[i] C =
      ∑ i ∈ V, (Polynomial.X ^ (r - i) * a i) *
        (Polynomial.X ^ i * Polynomial.derivative^[i] C) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h1 : (Polynomial.X : k[X]) ^ r = Polynomial.X ^ (r - i) * Polynomial.X ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (hr i hi)]
  rw [h1]
  ring

/-- `t^r 𝓛 C` has degree at most `deg C + E`, `E = max_i deg(t^{r-i} A_i)`
("in the sum over `j` the largest possible degree is `d + e`"). -/
theorem p2Q_operator_natDegree_le (V : Finset ℕ) (a : ℕ → k[X]) (r E : ℕ)
    (hr : ∀ i ∈ V, i ≤ r) (hE : ∀ i ∈ V, (Polynomial.X ^ (r - i) * a i).natDegree ≤ E)
    (C : k[X]) :
    (Polynomial.X ^ r * ∑ i ∈ V, a i * Polynomial.derivative^[i] C).natDegree ≤
      C.natDegree + E := by
  rw [p2Q_operator_shift V a r hr C]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 := hE i hi
  have h2 := p2Q_natDegree_X_pow_mul_iterate_derivative C i
  omega

/-- **The coefficient of the largest possible degree in `𝓛 C`** (App. I, display after
eq:truncate): the coefficient of `t^{d+E}` in `t^r 𝓛 C` is
`lc(C) · Σ_i [t^E](t^{r-i} A_i) · (d)_i`, where `d = deg C` and `(d)_i` is the falling
factorial. The terms with `deg A_i + r - i = E` contribute `lc(A_i) (d)_i`, the others
nothing. -/
theorem p2Q_operator_coeff (V : Finset ℕ) (a : ℕ → k[X]) (r E : ℕ)
    (hr : ∀ i ∈ V, i ≤ r) (hE : ∀ i ∈ V, (Polynomial.X ^ (r - i) * a i).natDegree ≤ E)
    (C : k[X]) :
    (Polynomial.X ^ r * ∑ i ∈ V, a i * Polynomial.derivative^[i] C).coeff
        (C.natDegree + E) =
      C.leadingCoeff * ∑ i ∈ V, (Polynomial.X ^ (r - i) * a i).coeff E *
        (C.natDegree.descFactorial i : k) := by
  rw [p2Q_operator_shift V a r hr C, Polynomial.finsetSum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [add_comm C.natDegree E, Polynomial.coeff_mul_add_eq_of_natDegree_le (hE i hi)
    (p2Q_natDegree_X_pow_mul_iterate_derivative C i),
    p2Q_coeff_X_pow_mul_iterate_derivative]
  ring

/-- **The falling factorials are monic of distinct degrees, so the sum is a nonzero
polynomial in `d`** (App. I l.133-134). -/
theorem p2Q_operator_indicial_ne_zero [CharZero k] (V : Finset ℕ) (c : ℕ → k)
    (hc : ∃ i ∈ V, c i ≠ 0) :
    ∑ i ∈ V, Polynomial.C (c i) * descPochhammer k i ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀, hci₀⟩ := hc
  have hne : (V.filter fun i ↦ c i ≠ 0).Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hci₀⟩⟩
  obtain ⟨i₁, hi₁, hmax⟩ := Finset.exists_max_image _ id hne
  rw [Finset.mem_filter] at hi₁
  intro h0
  have hcoeff := congrArg (fun q : k[X] ↦ q.coeff i₁) h0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero]
    at hcoeff
  rw [Finset.sum_eq_single i₁] at hcoeff
  · have h1 : (descPochhammer k i₁).coeff i₁ = 1 := by
      have := (monic_descPochhammer k i₁).leadingCoeff
      rwa [Polynomial.leadingCoeff, descPochhammer_natDegree] at this
    rw [h1, mul_one] at hcoeff
    exact hi₁.2 hcoeff
  · intro i hi hne'
    by_cases hci : c i = 0
    · rw [hci, zero_mul]
    · have hle : i ≤ i₁ := hmax i (Finset.mem_filter.mpr ⟨hi, hci⟩)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
      rw [descPochhammer_natDegree]
      omega
  · intro h
    exact absurd hi₁.1 h

/-- A nonzero polynomial has only finitely many natural numbers among its roots
("it has at most finitely many integer roots"). -/
theorem p2Q_exists_forall_eval_natCast_ne_zero [CharZero k] (Q : k[X]) (hQ : Q ≠ 0) :
    ∃ N₀ : ℕ, ∀ d : ℕ, N₀ ≤ d → Q.eval (d : k) ≠ 0 := by
  classical
  have hfin : Set.Finite {d : ℕ | Q.eval (d : k) = 0} := by
    refine Set.Finite.subset
      ((Q.roots.toFinset.finite_toSet).preimage (Nat.cast_injective (R := k)).injOn) ?_
    intro d hd
    rw [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ]
    exact hd
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun d hd h0 ↦ ?_⟩
  have := hN h0
  omega

/-- **Degree of `𝓛 C`, shifted form.** Let `A_i ∈ k[t]` (`i ∈ V`) be not all zero and
`r ≥ i` for all `i ∈ V`. There are `E` and `N₀` such that `E = max_{A_i ≠ 0} deg(t^{r-i} A_i)`
and `deg(t^r 𝓛 C) = deg C + E` for every polynomial `C` of degree at least `N₀`. -/
theorem p2Q_operator_natDegree [CharZero k] (V : Finset ℕ) (a : ℕ → k[X])
    (ha : ∃ i ∈ V, a i ≠ 0) (r : ℕ) (hr : ∀ i ∈ V, i ≤ r) :
    ∃ E N₀ : ℕ, (∀ i ∈ V, (Polynomial.X ^ (r - i) * a i).natDegree ≤ E) ∧
      (∃ i ∈ V, a i ≠ 0 ∧ (Polynomial.X ^ (r - i) * a i).natDegree = E) ∧
      ∀ C : k[X], N₀ ≤ C.natDegree →
        (Polynomial.X ^ r * ∑ i ∈ V, a i * Polynomial.derivative^[i] C).natDegree =
          C.natDegree + E := by
  classical
  obtain ⟨i₀, hi₀, hai₀⟩ := ha
  have hne : (V.filter fun i ↦ a i ≠ 0).Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hai₀⟩⟩
  obtain ⟨i₁, hi₁, hmax⟩ := Finset.exists_max_image _
    (fun i ↦ (Polynomial.X ^ (r - i) * a i).natDegree) hne
  rw [Finset.mem_filter] at hi₁
  set E := (Polynomial.X ^ (r - i₁) * a i₁).natDegree with hEdef
  have hE : ∀ i ∈ V, (Polynomial.X ^ (r - i) * a i).natDegree ≤ E := by
    intro i hi
    by_cases hai : a i = 0
    · rw [hai, mul_zero, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · exact hmax i (Finset.mem_filter.mpr ⟨hi, hai⟩)
  have hQ : ∑ i ∈ V, Polynomial.C ((Polynomial.X ^ (r - i) * a i).coeff E) *
      descPochhammer k i ≠ 0 := by
    refine p2Q_operator_indicial_ne_zero V _ ⟨i₁, hi₁.1, ?_⟩
    have hb : Polynomial.X ^ (r - i₁) * a i₁ ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hi₁.2
    exact Polynomial.leadingCoeff_ne_zero.mpr hb
  obtain ⟨N, hN⟩ := p2Q_exists_forall_eval_natCast_ne_zero _ hQ
  refine ⟨E, N + 1, hE, ⟨i₁, hi₁.1, hi₁.2, rfl⟩, fun C hC ↦ ?_⟩
  refine le_antisymm (p2Q_operator_natDegree_le V a r E hr hE C)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [p2Q_operator_coeff V a r E hr hE C]
  have hC0 : C ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hC
    omega
  refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hC0) ?_
  have h1 := hN C.natDegree (by omega)
  rw [Polynomial.eval_finsetSum] at h1
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial]
    using h1

/-- **eq:degreeL** (App. I l.121-138). Let `A_i ∈ k[t]` (`i ∈ V`) be not all zero, and
`e = max_{A_i ≠ 0} (deg A_i - i)`. Then `deg(𝓛 C) = deg C + e` for every polynomial `C` of
sufficiently large degree, where `𝓛 C = Σ_i A_i C^{(i)}`. -/
theorem p2Q_degreeL {k : Type*} [Field k] [CharZero k] (V : Finset ℕ) (a : ℕ → k[X])
    (ha : ∃ i ∈ V, a i ≠ 0) :
    ∃ (e : ℤ) (N₀ : ℕ), (∀ i ∈ V, a i ≠ 0 → ((a i).natDegree : ℤ) - i ≤ e) ∧
      (∃ i ∈ V, a i ≠ 0 ∧ ((a i).natDegree : ℤ) - i = e) ∧
      ∀ C : k[X], N₀ ≤ C.natDegree →
        ((∑ i ∈ V, a i * Polynomial.derivative^[i] C).natDegree : ℤ) = C.natDegree + e := by
  classical
  set r := V.sup id with hrdef
  have hr : ∀ i ∈ V, i ≤ r := fun i hi ↦ Finset.le_sup (f := id) hi
  obtain ⟨E, N₀, hE, ⟨i₁, hi₁V, hi₁a, hi₁E⟩, hdeg⟩ := p2Q_operator_natDegree V a ha r hr
  have hshift : ∀ i ∈ V, a i ≠ 0 →
      (Polynomial.X ^ (r - i) * a i).natDegree = (a i).natDegree + (r - i) := by
    intro i _ hai
    rw [Polynomial.natDegree_X_pow_mul _ hai]
  refine ⟨(E : ℤ) - r, N₀ + r + 1, ?_, ⟨i₁, hi₁V, hi₁a, ?_⟩, fun C hC ↦ ?_⟩
  · intro i hi hai
    have h1 := hE i hi
    rw [hshift i hi hai] at h1
    have h2 := hr i hi
    omega
  · rw [hshift i₁ hi₁V hi₁a] at hi₁E
    have h2 := hr i₁ hi₁V
    omega
  · have h1 := hdeg C (by omega)
    have hne : ∑ i ∈ V, a i * Polynomial.derivative^[i] C ≠ 0 := by
      intro h0
      rw [h0, mul_zero, Polynomial.natDegree_zero] at h1
      omega
    rw [Polynomial.natDegree_X_pow_mul _ hne] at h1
    omega

end Operator

/-! ## Convexity -/

section Convex

variable (φ : ℕ → ℝ)

/-- The increments of a discretely convex sequence are nondecreasing. -/
theorem p2Q_convex_gap_mono (hconv : ∀ s, φ (s + 1) - φ s ≤ φ (s + 2) - φ (s + 1)) :
    Monotone fun s ↦ φ (s + 1) - φ s :=
  monotone_nat_of_le_succ hconv

/-- **Increasing differences.** For a discretely convex sequence and `p ≤ q`:
`φ(p + m) - φ(p) ≤ φ(q + m) - φ(q)`. -/
theorem p2Q_convex_shift (hconv : ∀ s, φ (s + 1) - φ s ≤ φ (s + 2) - φ (s + 1))
    (p q m : ℕ) (hpq : p ≤ q) : φ (p + m) - φ p ≤ φ (q + m) - φ q := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := p2Q_convex_gap_mono φ hconv (Nat.add_le_add_right hpq m)
    simp only at h1
    rw [← add_assoc, ← add_assoc]
    linarith

/-- A discretely convex sequence with `φ 0 = 0` is superadditive. -/
theorem p2Q_convex_superadd (hφ0 : φ 0 = 0)
    (hconv : ∀ s, φ (s + 1) - φ s ≤ φ (s + 2) - φ (s + 1)) (i j : ℕ) :
    φ i + φ j ≤ φ (i + j) := by
  have h := p2Q_convex_shift φ hconv 0 j i (Nat.zero_le j)
  rw [zero_add, hφ0, add_comm j i] at h
  linarith

/-- The capped weight `F_a`: `F_a(σ) = φ(σ)` for `σ ≤ a` and `φ(a) + φ(σ - a)` beyond. -/
def p2Q_cap (a σ : ℕ) : ℝ :=
  if σ ≤ a then φ σ else φ a + φ (σ - a)

/-- The capped weight is nonnegative when `φ` is. -/
theorem p2Q_cap_nonneg (hφ : ∀ s, 0 ≤ φ s) (a σ : ℕ) : 0 ≤ p2Q_cap φ a σ := by
  unfold p2Q_cap
  split_ifs
  · exact hφ σ
  · exact add_nonneg (hφ a) (hφ _)

/-- **Concentrating the indices** (App. I l.146-152). For a discretely convex sequence with
`φ 0 = 0`, the capped weight `F_a` is superadditive on `i + j ≤ 2a`. Consequently a product
of terms of `y`-degrees `s_i ≤ a` with `Σ s_i = σ ≤ 2a` has weight
`Σ φ(s_i) ≤ φ(a) + φ(σ - a)`; this consequence is stated in `p2X_convex_transfer`. -/
theorem p2Q_cap_superadd (hφ0 : φ 0 = 0)
    (hconv : ∀ s, φ (s + 1) - φ s ≤ φ (s + 2) - φ (s + 1)) (a i j : ℕ)
    (hij : i + j ≤ 2 * a) : p2Q_cap φ a i + p2Q_cap φ a j ≤ p2Q_cap φ a (i + j) := by
  unfold p2Q_cap
  by_cases hi : i ≤ a
  · by_cases hj : j ≤ a
    · by_cases hs : i + j ≤ a
      · simp only [hi, hj, hs, ↓reduceIte]
        exact p2Q_convex_superadd φ hφ0 hconv i j
      · simp only [hi, hj, hs, ↓reduceIte]
        have h := p2Q_convex_shift φ hconv (i + j - a) j (a - j) (by omega)
        have e1 : i + j - a + (a - j) = i := by omega
        have e2 : j + (a - j) = a := by omega
        rw [e1, e2] at h
        linarith
    · have hs : ¬ i + j ≤ a := by omega
      simp only [hi, hj, hs, ↓reduceIte]
      have h := p2Q_convex_superadd φ hφ0 hconv i (j - a)
      have e1 : i + (j - a) = i + j - a := by omega
      rw [e1] at h
      linarith
  · have hj : j ≤ a := by omega
    have hs : ¬ i + j ≤ a := by omega
    simp only [hi, hj, hs, ↓reduceIte]
    have h := p2Q_convex_superadd φ hφ0 hconv (i - a) j
    have e1 : i - a + j = i + j - a := by omega
    rw [e1] at h
    linarith

/-- The capped weight beyond the cap. -/
theorem p2Q_cap_of_lt {a σ : ℕ} (h : a < σ) : p2Q_cap φ a σ = φ a + φ (σ - a) := by
  unfold p2Q_cap
  simp only [not_le.mpr h, ↓reduceIte]

/-- The capped weight up to the cap. -/
theorem p2Q_cap_of_le {a σ : ℕ} (h : σ ≤ a) : p2Q_cap φ a σ = φ σ := by
  unfold p2Q_cap
  simp only [h, ↓reduceIte]

end Convex

end

end Ising3D
