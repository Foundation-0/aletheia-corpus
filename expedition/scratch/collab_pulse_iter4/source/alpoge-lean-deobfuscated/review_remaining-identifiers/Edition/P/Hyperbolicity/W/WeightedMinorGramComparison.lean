/- Reading edition
In the comparison, each vector in vectorFamily has Q coordinates, while y has
M + 1. A nonzero weighted sum of the products y a * columnMinor vectorFamily α
requires a nonzero minor. The Gram determinant is then positive, so the vectors
are linearly independent.

By the Gram identity, the squared norms of these products sum to
(n + 1)! * normSq2 y * blockMinGram vectorFamily. Summing the individual bounds
bounds normSq2 y times the Gram determinant by a multiple of ‖z‖² * normSq2 v.
Since v 0 = 1, the zeroth pairing is z. Cauchy–Schwarz on each pairing gives
the reverse bound. The last lemma extends row representations to their span.
-/

import P.Hyperbolicity.H.HyperbolicProofDependencyChain

noncomputable section

namespace ArithmeticCore.Hyperbolic2.Log2.TerminalPointwiseAssembly

theorem normSq_nonneg11 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem partnerOrientation_eq_sum {r N Q : ℕ} (l : Fin N → (Fin r → Fin Q) → ℂ) (y : Fin N → ℂ)
    (B : Fin r → Fin Q → ℂ) :
    partner_orientation_spec l y B = ∑ p : Fin N × (Fin r → Fin Q), l p.1 p.2 * (y p.1 * columnMinor B p.2) := by
  simp only [partner_orientation_spec, Fintype.sum_prod_type]

theorem sq_norm_mul_minor_sq_norm {r N Q : ℕ} (y : Fin N → ℂ) (B : Fin r → Fin Q → ℂ) :
    normSq2 y * normSq2 (columnMinor B) = ∑ p : Fin N × (Fin r → Fin Q), ‖y p.1 * columnMinor B p.2‖ ^ 2 := by
  simp only [normSq2, Fintype.sum_prod_type, Finset.sum_mul_sum, norm_mul, mul_pow]

theorem norm_sq_weighted_minor_sum_le {r N Q : ℕ} (l : Fin N → (Fin r → Fin Q) → ℂ) (y : Fin N → ℂ)
    (B : Fin r → Fin Q → ℂ) :
    ‖partner_orientation_spec l y B‖ ^ 2 ≤
      (∑ p : Fin N × (Fin r → Fin Q), ‖l p.1 p.2‖ ^ 2) * (normSq2 y * normSq2 (columnMinor B)) := by
  rw [partnerOrientation_eq_sum, sq_norm_mul_minor_sq_norm]
  calc ‖∑ p : Fin N × (Fin r → Fin Q), l p.1 p.2 * (y p.1 * columnMinor B p.2)‖ ^ 2
      ≤ (∑ p : Fin N × (Fin r → Fin Q), ‖l p.1 p.2‖ * ‖y p.1 * columnMinor B p.2‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem linearIndependent_of_minor_ne_zero (hG : GramExistenceAndDeterminantChange) {r Q : ℕ} {B : Fin r → ComplexVec Q}
    {α : Fin r → Fin Q} (h : columnMinor B α ≠ 0) : LinearIndependent ℂ B := by
  obtain ⟨hfac, hli, -⟩ := (hG Q r).1 B
  refine hli.1 ?_
  have hpos : 0 < normSq2 (columnMinor B) :=
    lt_of_lt_of_le (pow_pos (norm_pos_iff.2 h) 2)
      (Finset.single_le_sum (f := fun β => ‖columnMinor B β‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ α))
  rw [← hfac] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

theorem independent_of_weighted_sum_ne_zero (hG : GramExistenceAndDeterminantChange) {r N Q : ℕ}
    {c : Fin N → (Fin r → Fin Q) → ℂ} {y : ComplexVec N} {B : Fin r → ComplexVec Q}
    (h : partner_orientation_spec c y B ≠ 0) : LinearIndependent ℂ B := by
  by_contra hind
  have hz : ∀ α, columnMinor B α = 0 := fun α =>
    by_contra fun hα => hind (linearIndependent_of_minor_ne_zero hG hα)
  exact h (by simp [partner_orientation_spec, hz])

theorem exists_two_sided_gram_bound (hG : GramExistenceAndDeterminantChange) {n M Q : ℕ}
    (c : Fin (n + 1) → Fin (M + 1) → (Fin (n + 1) → Fin Q) → ℂ)
    (B : Fin (M + 1) → (Fin (n + 1) → Fin Q) → ℝ) :
    ∃ B' : ℝ, ∀ (y : ComplexVec (M + 1)) (vectorFamily : Fin (n + 1) → ComplexVec Q) (v : ComplexVec (n + 1)) (z : ℂ),
      v 0 = 1 → (∀ i, partner_orientation_spec (c i) y vectorFamily = v i * z) →
      (∀ a α, ‖y a * columnMinor vectorFamily α‖ ^ 2 ≤ B a α * normSq2 fun i => v i * z) →
      normSq2 y * blockMinGram vectorFamily ≤ B' * (‖partner_orientation_spec (c 0) y vectorFamily‖ ^ 2 * normSq2 v) ∧
        ‖partner_orientation_spec (c 0) y vectorFamily‖ ^ 2 * normSq2 v ≤ B' * (normSq2 y * blockMinGram vectorFamily) := by
  refine ⟨max (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), |B p.1 p.2|)
    ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), ‖c i p.1 p.2‖ ^ 2) *
      ((n + 1).factorial : ℝ)), ?_⟩
  intro y vectorFamily v z hzProp hc hB
  obtain ⟨hfac, -, -⟩ := (hG Q (n + 1)).1 vectorFamily
  have hK : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hz : partner_orientation_spec (c 0) y vectorFamily = z := by rw [hc 0, hzProp, one_mul]
  have hNormSqSmul : normSq2 (fun i => v i * z) = ‖z‖ ^ 2 * normSq2 v := by
    simp only [normSq2, norm_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hS : normSq2 y * normSq2 (columnMinor vectorFamily) = ((n + 1).factorial : ℝ) * (normSq2 y * blockMinGram vectorFamily) := by
    rw [← hfac]; ring
  have hy := normSq_nonneg11 y
  have hNonneg : 0 ≤ blockMinGram vectorFamily := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))
      (not_le.mp hneg)
    rw [hfac] at this
    linarith [normSq_nonneg11 (columnMinor vectorFamily)]
  have hX : 0 ≤ ‖z‖ ^ 2 * normSq2 v := mul_nonneg (by positivity) (normSq_nonneg11 v)
  rw [hz]
  constructor
  · have h1 : normSq2 y * normSq2 (columnMinor vectorFamily) ≤
        (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), |B p.1 p.2|) * (‖z‖ ^ 2 * normSq2 v) := by
      rw [sq_norm_mul_minor_sq_norm, Finset.sum_mul]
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
        (∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), ‖c i p.1 p.2‖ ^ 2) *
          (normSq2 y * normSq2 (columnMinor vectorFamily)) := by
      rw [← hNormSqSmul, hsum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => norm_sq_weighted_minor_sum_le (c i) y vectorFamily
    calc ‖z‖ ^ 2 * normSq2 v ≤ _ := h2
      _ = ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), ‖c i p.1 p.2‖ ^ 2) *
            ((n + 1).factorial : ℝ)) * (normSq2 y * blockMinGram vectorFamily) := by
          rw [hS]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hy hNonneg)

theorem exists_coeffs_of_mem_row_span {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (y : ComplexVec N) {ι : Type} (B : ι → ComplexVec N) (hB : ∀ a, ∃ c, evalFieldCombination σ y c = B a) {V : ComplexVec N}
    (hV : V ∈ Submodule.span ℂ (Set.range B)) : ∃ c, evalFieldCombination σ y c = V := by
  induction hV using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact hB a
  | zero => exact ⟨0, funext fun l => by simp [evalFieldCombination]⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hx'
    exact ⟨c + c', funext fun l => by simp [evalFieldCombination, add_mul, Finset.sum_add_distrib]⟩
  | smul a x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨a • c, funext fun l => by simp [evalFieldCombination, Finset.mul_sum, mul_assoc]⟩

end ArithmeticCore.Hyperbolic2.Log2.TerminalPointwiseAssembly
