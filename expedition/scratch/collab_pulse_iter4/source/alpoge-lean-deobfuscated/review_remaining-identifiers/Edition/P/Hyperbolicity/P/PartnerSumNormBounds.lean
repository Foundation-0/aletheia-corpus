/- Reading edition
Each partner pairing sums the products y a * columnMinor vectorFamily α with
coefficients c i a α. If the vectors were dependent, the Gram identity would force
the sum of squared minor norms to vanish. Every minor and hence every pairing
would then be zero.

For n + 1 vectors, the sum of squared minor norms is (n + 1)! times the Gram
determinant. Summing the bounds on the individual products bounds normSq2 y times
the Gram determinant by a multiple of the sum of squared pairing norms. Applying
Cauchy–Schwarz to each pairing gives the reverse bound. Since v 0 = 1, the zeroth
pairing is z and the sum of squared pairing norms is ‖z‖² * normSq2 v.
-/

import P.Hyperbolicity.P.ProjectiveHyperbolicityAndValuativeForms

noncomputable section

namespace ArithmeticCore.Hyperbolic2.TerminalPointwiseAssembly

open ArithmeticCore.Hyperbolic2

theorem norm_sq_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem minor_pairing_eq_sum_prod {k N : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) (y : Fin N → ℂ)
    (B : Fin k → Fin N → ℂ) :
    partner_orientation_spec l y B = ∑ p : Fin N × (Fin k → Fin N), l p.1 p.2 * (y p.1 * columnMinor B p.2) := by
  simp only [partner_orientation_spec, Fintype.sum_prod_type]

theorem norm_sq_mul_minor_norm_sq_eq_sum {k N : ℕ} (y : Fin N → ℂ) (B : Fin k → Fin N → ℂ) :
    normSq2 y * normSq2 (columnMinor B) = ∑ p : Fin N × (Fin k → Fin N), ‖y p.1 * columnMinor B p.2‖ ^ 2 := by
  simp only [normSq2, Fintype.sum_prod_type, Finset.sum_mul_sum, norm_mul, mul_pow]

theorem norm_minor_pairing_sq_le {k N : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) (y : Fin N → ℂ)
    (B : Fin k → Fin N → ℂ) :
    ‖partner_orientation_spec l y B‖ ^ 2 ≤
      (∑ p : Fin N × (Fin k → Fin N), ‖l p.1 p.2‖ ^ 2) * (normSq2 y * normSq2 (columnMinor B)) := by
  rw [minor_pairing_eq_sum_prod, norm_sq_mul_minor_norm_sq_eq_sum]
  calc ‖∑ p : Fin N × (Fin k → Fin N), l p.1 p.2 * (y p.1 * columnMinor B p.2)‖ ^ 2
      ≤ (∑ p : Fin N × (Fin k → Fin N), ‖l p.1 p.2‖ * ‖y p.1 * columnMinor B p.2‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem linear_independent_of_minor_pairing_ne_zero (hG : GramExistenceAndDeterminantChange) {n M : ℕ}
    {c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ} {y : ComplexVec (M + 1)}
    {vectorFamily : Fin (n + 1) → ComplexVec (M + 1)}
    (h : partner_orientation_spec c y vectorFamily ≠ 0) : LinearIndependent ℂ vectorFamily := by
  obtain ⟨hfac, hli, -⟩ := (hG (M + 1) (n + 1)).1 vectorFamily
  by_contra hind
  have hg : blockMinGram vectorFamily ≤ 0 := not_lt.mp fun h' => hind (hli.mp h')
  have hm : normSq2 (columnMinor vectorFamily) = 0 := by
    refine le_antisymm ?_ (norm_sq_nonneg _)
    rw [← hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hg
  have hz : ∀ α, columnMinor vectorFamily α = 0 := by
    intro α
    unfold normSq2 at hm
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hm α
      (Finset.mem_univ _)
    simpa using this
  exact h (by simp [partner_orientation_spec, hz])

theorem exists_two_sided_gram_pairing_bound (hG : GramExistenceAndDeterminantChange) {n M : ℕ}
    (c : Fin (n + 1) → Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ)
    (B : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℝ) :
    ∃ B' : ℝ, ∀ (y : ComplexVec (M + 1)) (vectorFamily : Fin (n + 1) → ComplexVec (M + 1)) (v : ComplexVec (n + 1))
      (z : ℂ),
      v 0 = 1 → (∀ i, partner_orientation_spec (c i) y vectorFamily = v i * z) →
      (∀ a α, ‖y a * columnMinor vectorFamily α‖ ^ 2 ≤ B a α * normSq2 fun i => v i * z) →
      normSq2 y * blockMinGram vectorFamily ≤ B' * (‖partner_orientation_spec (c 0) y vectorFamily‖ ^ 2 * normSq2 v) ∧
        ‖partner_orientation_spec (c 0) y vectorFamily‖ ^ 2 * normSq2 v ≤ B' * (normSq2 y * blockMinGram vectorFamily) := by
  refine ⟨max (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), |B p.1 p.2|)
    ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖ ^ 2) *
      ((n + 1).factorial : ℝ)), ?_⟩
  intro y vectorFamily v z hz2 hc hB
  obtain ⟨hfac, -, -⟩ := (hG (M + 1) (n + 1)).1 vectorFamily
  have hK : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hz : partner_orientation_spec (c 0) y vectorFamily = z := by rw [hc 0, hz2, one_mul]
  have hNormSqSmul : normSq2 (fun i => v i * z) = ‖z‖ ^ 2 * normSq2 v := by
    simp only [normSq2, norm_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hS : normSq2 y * normSq2 (columnMinor vectorFamily) = ((n + 1).factorial : ℝ) * (normSq2 y * blockMinGram vectorFamily) := by
    rw [← hfac]; ring
  have hy := norm_sq_nonneg y
  have hNonneg : 0 ≤ blockMinGram vectorFamily := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))
      (not_le.mp hneg)
    rw [hfac] at this
    linarith [norm_sq_nonneg (columnMinor vectorFamily)]
  have hX : 0 ≤ ‖z‖ ^ 2 * normSq2 v := mul_nonneg (by positivity) (norm_sq_nonneg v)
  rw [hz]
  constructor
  · have h1 : normSq2 y * normSq2 (columnMinor vectorFamily) ≤
        (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), |B p.1 p.2|) * (‖z‖ ^ 2 * normSq2 v) := by
      rw [norm_sq_mul_minor_norm_sq_eq_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => (hB p.1 p.2).trans ?_
      rw [hNormSqSmul]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hX
    calc normSq2 y * blockMinGram vectorFamily ≤ ((n + 1).factorial : ℝ) * (normSq2 y * blockMinGram vectorFamily) :=
          le_mul_of_one_le_left (mul_nonneg hy hNonneg) hK
      _ = normSq2 y * normSq2 (columnMinor vectorFamily) := hS.symm
      _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
  · have hsum : normSq2 (fun i => v i * z) = ∑ i, ‖partner_orientation_spec (c i) y vectorFamily‖ ^ 2 := by simp only [normSq2, hc]
    have h2 : ‖z‖ ^ 2 * normSq2 v ≤
        (∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖ ^ 2)      *
          (normSq2 y * normSq2 (columnMinor vectorFamily)) := by
      rw [← hNormSqSmul, hsum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => norm_minor_pairing_sq_le (c i) y vectorFamily
    calc ‖z‖ ^ 2 * normSq2 v ≤ _ := h2
      _ = ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖        ^ 2) *
            ((n + 1).factorial : ℝ)) * (normSq2 y * blockMinGram vectorFamily) := by
          rw [hS]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hy hNonneg)

end ArithmeticCore.Hyperbolic2.TerminalPointwiseAssembly
