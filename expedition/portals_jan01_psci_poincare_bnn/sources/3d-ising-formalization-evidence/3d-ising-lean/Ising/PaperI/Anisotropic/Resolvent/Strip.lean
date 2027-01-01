import Ising.Shared.Anisotropic.Domain.SlopeDefinitions

/-!
# The complex transfer matrix of a strip

Combined manuscript, proof of Lemma `aniso:rationality`: "`Z_{N,L,M} = ⟨∅|T^N|∅⟩`" and "for a
fixed transverse section, `T` converges at `(q, y₁, y₂) = 0` to the rank-one projection onto the
empty state".

`combRZ_T W W' p` is the matrix of the library's transfer recursion
`stripVec (L + 1) S' = Σ_S transferKernel S' S · stripVec L S` evaluated at the complex point
`p = (x, y, z)` (library variables, `q = x²`):

* `combRZ_T_pow_apply`: `(T^N) S ∅` is the value at `p` of `stripVec W W' N S`; in particular
  `Z_N = (T^N) ∅ ∅` is the value of the partition polynomial of the strip of length `N`;
* `combRZ_T_zero`: at `p = 0` the matrix is the rank-one projection `|∅⟩⟨∅|`;
* `combRZ_T_differentiable`: along every complex line the entries are entire functions;
* `combRZ_exists_radius`: on a closed polydisc `|p_i| ≤ ε` the matrix is within `1/64` of
  `|∅⟩⟨∅|` in the `ℓ∞` operator norm, which is the hypothesis of the perturbation lemmas.

Relation with the paper's `T = D ∏_e (1 + w_e X_e)`: the library's kernel is
`sourcePoly (S ∆ S') · x^{|S|}`, the transpose of the paper's matrix (whose weight is
`q^{|S'|/2}`); both have the same spectrum and the same `⟨∅|T^N|∅⟩`. The library keeps all
subsets `S` of the cross-section as states; the odd subsets form an invariant block which is
never reached from `∅` and which vanishes at `p = 0`.
-/

set_option autoImplicit false

namespace Ising3D

/-- `(T^N) S ∅` is the value at `p` of the strip vector `stripVec W W' N S`. -/
theorem combRZ_T_pow_apply (W W' : ℕ) (p : Fin 3 → ℂ) (N : ℕ) (S : combRZ_idx W W') :
    (combRZ_T W W' p ^ N) S (combRZ_vac W W') = MvPolynomial.aeval p (stripVec W W' N S.1) := by
  induction N generalizing S with
  | zero =>
    by_cases h : S = combRZ_vac W W'
    · subst h
      rw [pow_zero, Matrix.one_apply_eq]
      simp [stripVec, combRZ_vac]
    · have h' : S.1 ≠ ∅ := fun h' ↦ h (Subtype.ext h')
      rw [pow_zero, Matrix.one_apply_ne h]
      simp [stripVec, h']
  | succ N ih =>
    rw [pow_succ', Matrix.mul_apply, stripVec_succ_eq_sum, map_sum,
      ← Finset.sum_coe_sort (crossSection W W').powerset]
    refine Finset.sum_congr rfl fun S' _ ↦ ?_
    rw [ih, map_mul, combRZ_T_apply]

/-- At the origin the source polynomial of the cross-section is `1` for `D = ∅` (the empty bond
set) and `0` otherwise. -/
theorem combRZ_aeval_zero_sourcePoly (W W' : ℕ) (D : Finset Site) :
    MvPolynomial.aeval (0 : Fin 3 → ℂ) (sourcePoly W W' D) = if D = ∅ then 1 else 0 := by
  classical
  rw [sourcePoly, map_sum]
  have hterm : ∀ B ∈ (bonds (crossSection W W')).powerset.filter (fun B ↦ oddSites B = D),
      MvPolynomial.aeval (0 : Fin 3 → ℂ)
        (∏ b ∈ B, (MvPolynomial.X b.2 : MvPolynomial (Fin 3) ℤ)) = if B = ∅ then 1 else 0 := by
    intro B _
    rw [map_prod]
    by_cases h : B = ∅
    · subst h
      simp
    · obtain ⟨b, hb⟩ := Finset.ne_empty_iff_nonempty.mp h
      rw [Finset.prod_eq_zero hb (by simp)]
      simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have h0 : oddSites (∅ : Finset Bond) = ∅ := by simp [oddSites, sitesOf]
  by_cases hD : D = ∅
  · simp [hD, h0]
  · simp [hD, h0, Ne.symm hD]

/-- At `p = 0` the transfer matrix is the rank-one projection onto the empty state. -/
theorem combRZ_T_zero (W W' : ℕ) :
    combRZ_T W W' 0 = Matrix.single (combRZ_vac W W') (combRZ_vac W W') 1 := by
  ext S' S
  rw [combRZ_T_apply, transferKernel, map_mul, map_pow, MvPolynomial.aeval_X, Pi.zero_apply,
    combRZ_aeval_zero_sourcePoly, Matrix.single_apply]
  by_cases hS : S = combRZ_vac W W'
  · subst hS
    by_cases hS' : S' = combRZ_vac W W'
    · subst hS'
      simp [combRZ_vac]
    · have h1 : S'.1 ≠ ∅ := fun h ↦ hS' (Subtype.ext h)
      simp [combRZ_vac, h1]
      exact fun h ↦ hS' h.symm
  · have h1 : S.1 ≠ ∅ := fun h ↦ hS (Subtype.ext h)
    have hc : S.1.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp h1)
    rw [zero_pow hc, mul_zero]
    simp [Ne.symm hS]

/-- Along a complex line `t ↦ t p` the value of an integer polynomial is an entire function. -/
theorem combRZ_differentiable_aeval_line (K : MvPolynomial (Fin 3) ℤ) (p : Fin 3 → ℂ) :
    Differentiable ℂ fun t : ℂ ↦ MvPolynomial.aeval (t • p) K := by
  induction K using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact differentiable_const _
  | add f g hf hg =>
    simp only [map_add]
    exact hf.add hg
  | mul_X f i hf =>
    simp only [map_mul, MvPolynomial.aeval_X, Pi.smul_apply, smul_eq_mul]
    exact hf.mul (differentiable_id.mul_const _)

/-- Along a complex line `t ↦ t p` every entry of the transfer matrix is an entire function
(a polynomial in `t`). -/
theorem combRZ_T_differentiable (W W' : ℕ) (p : Fin 3 → ℂ) (S' S : combRZ_idx W W') :
    Differentiable ℂ fun t : ℂ ↦ combRZ_T W W' (t • p) S' S :=
  combRZ_differentiable_aeval_line _ p

/-- The value of an integer polynomial is a continuous function of the point. -/
theorem combRZ_continuous_aeval (K : MvPolynomial (Fin 3) ℤ) :
    Continuous fun p : Fin 3 → ℂ ↦ MvPolynomial.aeval p K := by
  induction K using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact continuous_const
  | add f g hf hg =>
    simp only [map_add]
    exact hf.add hg
  | mul_X f i hf =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hf.mul (continuous_apply i)

/-- **The polydisc.** There is `ε > 0` such that for every `p` with `|p_i| ≤ ε` the transfer
matrix is within `1/64` of the projection `|∅⟩⟨∅|` in the `ℓ∞` operator norm
(`combRZ_good`). -/
theorem combRZ_exists_radius (W W' : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : Fin 3 → ℂ, (∀ i, ‖p i‖ ≤ ε) → combRZ_good W W' p := by
  set F : (Fin 3 → ℂ) → ℝ := fun p ↦ ∑ S' : combRZ_idx W W', ∑ S : combRZ_idx W W',
    ‖combRZ_T W W' p S' S -
      Matrix.single (combRZ_vac W W') (combRZ_vac W W') (1 : ℂ) S' S‖ with hF
  have hcont : Continuous F := by
    refine continuous_finsetSum _ fun S' _ ↦ continuous_finsetSum _ fun S _ ↦ ?_
    refine Continuous.norm ?_
    simp only [combRZ_T_apply]
    exact (combRZ_continuous_aeval _).sub continuous_const
  have hF0 : F 0 = 0 := by
    simp only [hF, combRZ_T_zero, sub_self, norm_zero, Finset.sum_const_zero]
  have hnhds : ∀ᶠ p in nhds (0 : Fin 3 → ℂ), F p < 1 / 64 :=
    hcont.continuousAt.eventually_lt (continuousAt_const (y := (1 / 64 : ℝ)))
      (by rw [hF0]; norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  refine ⟨δ / 2, by positivity, fun p hp ↦ ?_⟩
  have hpn : dist p 0 < δ := by
    rw [dist_zero_right]
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).mpr hp) (by linarith)
  have hlt := hball hpn
  rw [combRZ_good, combRZ_opNorm_le_iff _ (by norm_num)]
  intro S'
  have h1 : ∑ S : combRZ_idx W W', ‖combRZ_T W W' p S' S -
      Matrix.single (combRZ_vac W W') (combRZ_vac W W') (1 : ℂ) S' S‖ ≤ F p :=
    Finset.single_le_sum (f := fun S' : combRZ_idx W W' ↦ ∑ S : combRZ_idx W W',
      ‖combRZ_T W W' p S' S - Matrix.single (combRZ_vac W W') (combRZ_vac W W') (1 : ℂ) S' S‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ S')
  simp only [Matrix.sub_apply]
  linarith

end Ising3D
