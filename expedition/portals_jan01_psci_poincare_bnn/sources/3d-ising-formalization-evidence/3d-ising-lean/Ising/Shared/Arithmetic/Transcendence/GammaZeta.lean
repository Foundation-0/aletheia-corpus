import Ising.Shared.Arithmetic.MeromorphicFunctions.Conditional

/-!
# Transcendence over `ℂ(z)⟨Γ, ζ⟩` (Theorem `thm:mer`, "in particular" clause)

Theorem `thm:mer` of `manuscript/ising_obstructions_combined.tex` ends with: each of the germs
`F, H, G, P, u, 𝒵` is algebraically transcendental over the differential field
`ℂ(z)⟨Γ(z), ζ(z)⟩`. Every element of that field is a quotient of two polynomial expressions in
`z` and the derivatives `Γ^{(k)}`, `ζ^{(k)}`; such expressions are meromorphic on `ℂ`, so
transcendence over `Mer(ℂ)` (`artMerTranscendental`) implies it.

* `comb_gammaZetaEval`: the value of a polynomial in `z, Γ^{(k)}, ζ^{(k)}`.
* `comb_riemannZeta_meromorphicOn`: `ζ` is meromorphic on `ℂ` (from
  `ζ(s) = (Λ₀(s) - 1/s - 1/(1 - s)) / Γ_ℝ(s)` for `s ≠ 0`, with `Λ₀` and `1/Γ_ℝ` entire).
* `comb_transcendental_gamma_zeta_of_mer`: transcendence over `Mer(ℂ)` gives no relation with
  polynomial coefficients; `combGZ_transcendental_frac_of_mer` is the same with quotient
  (field) coefficients.
* `comb_gamma_zeta_of_algebraization`: conditional on Proposition 9.3
  (`artMer_algebraizationStatement`), the six germs satisfy that conclusion.

The three `comb_` declarations are copied verbatim from the audit skeleton (section C); the
meromorphy of `ζ` is placed before its use.
-/

open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology

namespace Ising3D

noncomputable section

/-- The value at `z` of a polynomial in `z` and the derivatives `Γ^{(k)}`, `ζ^{(k)}`: the
variable `none` is `z`, `some (false, k)` is `Γ^{(k)}` and `some (true, k)` is `ζ^{(k)}`. -/
def comb_gammaZetaEval (P : MvPolynomial (Option (Bool × ℕ)) ℂ) (z : ℂ) : ℂ :=
  MvPolynomial.eval (fun v ↦ match v with
    | none => z
    | some (false, k) => (deriv^[k] Complex.Gamma) z
    | some (true, k) => (deriv^[k] riemannZeta) z) P

/-- Every point `x` has a punctured neighbourhood avoiding `0`. -/
theorem combGZ_eventually_ne_zero (x : ℂ) : ∀ᶠ s in 𝓝[≠] x, s ≠ 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact self_mem_nhdsWithin
  · exact (eventually_ne_nhds hx).filter_mono nhdsWithin_le_nhds

/-- **C6 (input of C5).** The Riemann zeta function is meromorphic on `ℂ` (Mathlib has the
statement for `Γ`, `MeromorphicOn.Gamma`, but not for `ζ`). -/
theorem comb_riemannZeta_meromorphicOn : MeromorphicOn riemannZeta Set.univ := by
  intro x _
  have hΛ : MeromorphicAt completedRiemannZeta₀ x :=
    (differentiable_completedZeta₀.analyticAt x).meromorphicAt
  have hG : MeromorphicAt (fun s ↦ (Complex.Gammaℝ s)⁻¹) x :=
    (Complex.differentiable_Gammaℝ_inv.analyticAt x).meromorphicAt
  have hid : MeromorphicAt (fun s : ℂ ↦ s) x := MeromorphicAt.id x
  have hg : MeromorphicAt
      (fun s ↦ (completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)) * (Complex.Gammaℝ s)⁻¹) x :=
    ((hΛ.sub ((MeromorphicAt.const 1 x).div hid)).sub
      ((MeromorphicAt.const 1 x).div ((MeromorphicAt.const 1 x).sub hid))).mul hG
  refine hg.congr ?_
  filter_upwards [combGZ_eventually_ne_zero x] with s hs
  rw [riemannZeta_def_of_ne_zero hs, completedRiemannZeta_eq]
  exact (div_eq_mul_inv _ _).symm

/-- The value of a constant polynomial is that constant. -/
theorem combGZ_eval_C (a : ℂ) : comb_gammaZetaEval (MvPolynomial.C a) = fun _ ↦ a := by
  funext z
  simp [comb_gammaZetaEval]

/-- The evaluation is additive in the polynomial. -/
theorem combGZ_eval_add (p q : MvPolynomial (Option (Bool × ℕ)) ℂ) :
    comb_gammaZetaEval (p + q) = comb_gammaZetaEval p + comb_gammaZetaEval q := by
  funext z
  simp [comb_gammaZetaEval]

/-- The evaluation is multiplicative in the polynomial. -/
theorem combGZ_eval_mul (p q : MvPolynomial (Option (Bool × ℕ)) ℂ) :
    comb_gammaZetaEval (p * q) = comb_gammaZetaEval p * comb_gammaZetaEval q := by
  funext z
  simp [comb_gammaZetaEval]

/-- Each generator `z`, `Γ^{(k)}`, `ζ^{(k)}` is meromorphic on `ℂ`. -/
theorem combGZ_eval_X_meromorphicOn (v : Option (Bool × ℕ)) :
    MeromorphicOn (comb_gammaZetaEval (MvPolynomial.X v)) Set.univ := by
  rcases v with _ | ⟨_ | _, k⟩
  · have h : comb_gammaZetaEval (MvPolynomial.X none) = fun z ↦ z := by
      funext z
      simp [comb_gammaZetaEval]
    rw [h]
    exact MeromorphicOn.id
  · have h : comb_gammaZetaEval (MvPolynomial.X (some (false, k))) =
        deriv^[k] Complex.Gamma := by
      funext z
      simp [comb_gammaZetaEval]
    rw [h]
    exact MeromorphicOn.Gamma.iterated_deriv
  · have h : comb_gammaZetaEval (MvPolynomial.X (some (true, k))) =
        deriv^[k] riemannZeta := by
      funext z
      simp [comb_gammaZetaEval]
    rw [h]
    exact comb_riemannZeta_meromorphicOn.iterated_deriv

/-- A polynomial expression in `z`, `Γ^{(k)}` and `ζ^{(k)}` is meromorphic on `ℂ`. -/
theorem combGZ_eval_meromorphicOn (P : MvPolynomial (Option (Bool × ℕ)) ℂ) :
    MeromorphicOn (comb_gammaZetaEval P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [combGZ_eval_C]
    exact MeromorphicOn.const a
  | add p q hp hq =>
    rw [combGZ_eval_add]
    exact hp.add hq
  | mul_X p v hp =>
    rw [combGZ_eval_mul]
    exact hp.mul (combGZ_eval_X_meromorphicOn v)

/-- **C5 (Theorem `thm:mer`, "in particular" clause).** A germ transcendental over `Mer(ℂ)` is
transcendental over the differential field `ℂ(z)⟨Γ, ζ⟩`: no relation
`Σ_i c_i h^i = 0` whose coefficients are polynomials in `z, Γ^{(k)}, ζ^{(k)}` not all vanishing
near `0` (denominators can be cleared). With `artMer_main_of_algebraization` this gives the
clause for `F, H, G, P, 𝒰, 𝒵`. -/
theorem comb_transcendental_gamma_zeta_of_mer (h : ℂ⟦X⟧) (hT : artMerTranscendental h)
    (n : ℕ) (P : Fin (n + 1) → MvPolynomial (Option (Bool × ℕ)) ℂ)
    (hP : ∃ i, ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), comb_gammaZetaEval (P i) z = 0) :
    ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ∑ i, comb_gammaZetaEval (P i) z * artMerSum h z ^ (i : ℕ) = 0 :=
  hT n (fun i ↦ comb_gammaZetaEval (P i)) (fun i ↦ combGZ_eval_meromorphicOn (P i)) hP

/-- The field form of C5: coefficients `p_i / q_i` in `ℂ(z)⟨Γ, ζ⟩`, quotients of polynomial
expressions in `z, Γ^{(k)}, ζ^{(k)}` with every denominator `q_i` not identically zero near `0`
and some numerator `p_i` not identically zero near `0`, satisfy no relation
`Σ_i (p_i / q_i) h^i = 0` near `0` when `h` is transcendental over `Mer(ℂ)`. -/
theorem combGZ_transcendental_frac_of_mer (h : ℂ⟦X⟧) (hT : artMerTranscendental h)
    (n : ℕ) (P Q : Fin (n + 1) → MvPolynomial (Option (Bool × ℕ)) ℂ)
    (hQ : ∀ i, ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), comb_gammaZetaEval (Q i) z = 0)
    (hP : ∃ i, ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), comb_gammaZetaEval (P i) z = 0) :
    ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∑ i, comb_gammaZetaEval (P i) z / comb_gammaZetaEval (Q i) z *
      artMerSum h z ^ (i : ℕ) = 0 := by
  refine hT n (fun i z ↦ comb_gammaZetaEval (P i) z / comb_gammaZetaEval (Q i) z)
    (fun i ↦ (combGZ_eval_meromorphicOn (P i)).div (combGZ_eval_meromorphicOn (Q i))) ?_
  obtain ⟨i, hi⟩ := hP
  refine ⟨i, fun hzero ↦ hi ?_⟩
  have hQne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), comb_gammaZetaEval (Q i) z ≠ 0 :=
    ((combGZ_eval_meromorphicOn (Q i)) 0 (Set.mem_univ 0)
      ).eventually_eq_zero_or_eventually_ne_zero.resolve_left (hQ i)
  filter_upwards [hzero, hQne] with z hz hqz
  simpa [hqz] using hz

/-- `h` satisfies no nontrivial algebraic relation over `ℂ(z)⟨Γ, ζ⟩` with polynomial
coefficients (the conclusion of `comb_transcendental_gamma_zeta_of_mer`): for polynomials
`P_0, …, P_n` in `z, Γ^{(k)}, ζ^{(k)}`, not all vanishing identically near `0`, the germ
`Σ_i P_i(z) h(z)^i` is not identically zero on a punctured neighbourhood of `0`. -/
def combGZ_transcendentalGammaZeta (h : ℂ⟦X⟧) : Prop :=
  ∀ (n : ℕ) (P : Fin (n + 1) → MvPolynomial (Option (Bool × ℕ)) ℂ),
    (∃ i, ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), comb_gammaZetaEval (P i) z = 0) →
      ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∑ i, comb_gammaZetaEval (P i) z * artMerSum h z ^ (i : ℕ) = 0

/-- **Theorem `thm:mer`, "in particular" clause, conditional on Proposition 9.3.** Given the
arithmetic algebraisation statement `artMer_algebraizationStatement`, each of `F, H, G, P`, the
energy `u` (`J ≠ 0`) and every `𝒵` with `𝒵² (1 - z²)³ = 4 G²` satisfies no nontrivial algebraic
relation with coefficients polynomial in `z, Γ^{(k)}, ζ^{(k)}`. -/
theorem comb_gamma_zeta_of_algebraization (h93 : artMer_algebraizationStatement) :
    combGZ_transcendentalGammaZeta artMerF ∧ combGZ_transcendentalGammaZeta artMerH ∧
      combGZ_transcendentalGammaZeta artMerG ∧ combGZ_transcendentalGammaZeta artMerP ∧
      (∀ J : ℂ, J ≠ 0 → combGZ_transcendentalGammaZeta (artMerEnergy J)) ∧
      ∀ Zs : ℂ⟦X⟧, Zs ^ 2 * (1 - PowerSeries.X ^ 2) ^ 3 = 4 * artMerG ^ 2 →
        combGZ_transcendentalGammaZeta Zs := by
  obtain ⟨hF, hH, hG, hP, hu, hZ⟩ := artMer_main_of_algebraization h93
  exact ⟨comb_transcendental_gamma_zeta_of_mer _ hF,
    comb_transcendental_gamma_zeta_of_mer _ hH, comb_transcendental_gamma_zeta_of_mer _ hG,
    comb_transcendental_gamma_zeta_of_mer _ hP,
    fun J hJ ↦ comb_transcendental_gamma_zeta_of_mer _ (hu J hJ),
    fun Zs hZs ↦ comb_transcendental_gamma_zeta_of_mer _ (hZ Zs hZs)⟩

end

end Ising3D
