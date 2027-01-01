import Ising.Shared.Theta.HasseDerivatives.Sat
import Ising.Shared.DifferentialEquations.Linear.PRecOfODE
import Ising.Shared.DifferentialEquations.Linear.PRecToODE

/-!
# Closure properties of D-finite power series

Consequences of the saturation calculus of `HasseObsSat.lean` for the predicate `IsDFinite`
(annihilation by a nonzero differential operator with coefficients in `ℂ[X]`).

* `hasseObs_isDFinite_mul`: the product of two D-finite series is D-finite.
* `hasseObs_isDFinite_of_hyperexp`: a hyperexponential series (`q A' = r A` with polynomials
  `q ≠ 0`, `r`) is D-finite.
* `hasseObs_isDFinite_mul_iff`: for a nonzero hyperexponential `A`, the product `A G` is
  D-finite iff `G` is; `hasseObs_isDFinite_mul_iff_of_pow_eq` is the special case of an `n`-th
  root `A` of a nonzero polynomial (for instance `A² = (1 - z²)³ / 4`).
* `hasseObs_isDFinite_expand_two_iff`: `g(z²)` is D-finite in `z` iff `g` is D-finite
  (`PowerSeries.expand 2` is the substitution `z ↦ z²`); the implication from `g` to `g(z^d)`
  holds for every `d ≠ 0` (`hasseObs_isDFinite_expand`). The same statement with
  `PowerSeries.subst (X ^ 2)` is `hasseObs_isDFinite_subst_sq`, and in terms of coefficients
  `hasseObs_isDFinite_even_iff`.
-/

noncomputable section

open scoped Polynomial PowerSeries Pointwise

namespace Ising3D

/-- D-finiteness in terms of the library's notation for iterated derivatives. -/
theorem hasseObs_isDFinite_iff (G : ℂ⟦X⟧) :
    IsDFinite G ↔ ∃ a : ℕ →₀ ℂ[X], a ≠ 0 ∧
      (a.sum fun i c ↦ c • (fun H : ℂ⟦X⟧ ↦ PowerSeries.derivative H)^[i] G) = 0 :=
  Iff.rfl

/-- **D-finite series are closed under products.** -/
theorem hasseObs_isDFinite_mul {F G : ℂ⟦X⟧} (hF : IsDFinite F) (hG : IsDFinite G) :
    IsDFinite (F * G) := by
  obtain ⟨a, ha, hFa⟩ := hF
  obtain ⟨b, hb, hGb⟩ := hG
  obtain ⟨S, hFS, hS⟩ := hasseObs_exists_closed_of_annihilator F a ha hFa
  obtain ⟨T, hGT, hT⟩ := hasseObs_exists_closed_of_annihilator G b hb hGb
  have hspan : Submodule.span ℂ[X] ((S : Set ℂ⟦X⟧) * (T : Set ℂ⟦X⟧)) =
      Submodule.span ℂ[X] (S : Set ℂ⟦X⟧) * Submodule.span ℂ[X] (T : Set ℂ⟦X⟧) :=
    (Submodule.span_mul_span ℂ[X] _ _).symm
  have hU : ∀ w ∈ (S : Set ℂ⟦X⟧) * (T : Set ℂ⟦X⟧), PowerSeries.derivative w ∈
      hasseObsSat (Submodule.span ℂ[X] ((S : Set ℂ⟦X⟧) * (T : Set ℂ⟦X⟧))) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hspan]
    refine Submodule.add_mem _
      (hasseObsSat_mul_mem (hasseObsSat_le _ (Submodule.subset_span hx)) (hT y hy)) ?_
    rw [mul_comm y]
    exact hasseObsSat_mul_mem (hS x hx) (hasseObsSat_le _ (Submodule.subset_span hy))
  have hFG : F * G ∈ hasseObsSat (Submodule.span ℂ[X] ((S : Set ℂ⟦X⟧) * (T : Set ℂ⟦X⟧))) := by
    rw [hspan]
    exact hasseObsSat_mul_mem hFS hGT
  refine hasseObs_annihilator_of_sat 1 (F * G) one_ne_zero _
    (Submodule.fg_span (S.finite_toSet.mul T.finite_toSet)) fun n ↦ ?_
  rw [one_mul]
  exact hasseObsSat_iterate_derivative_mem _ hU hFG n

/-- A hyperexponential power series, `q · A' = r · A` with polynomials `q ≠ 0` and `r`, is
D-finite. -/
theorem hasseObs_isDFinite_of_hyperexp (A : ℂ⟦X⟧) (q r : ℂ[X]) (hq : q ≠ 0)
    (h : q • PowerSeries.derivative A = r • A) : IsDFinite A := by
  refine hasseObs_annihilator_of_sat 1 A one_ne_zero (Submodule.span ℂ[X] {A})
    (Submodule.fg_span_singleton A) fun n ↦ ?_
  rw [one_mul]
  refine hasseObsSat_iterate_derivative_mem {A} ?_
    (hasseObsSat_le _ (Submodule.mem_span_singleton_self A)) n
  intro w hw
  rw [Set.mem_singleton_iff] at hw
  subst hw
  refine ⟨q, hq, ?_⟩
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- **Removing a hyperexponential factor.** If `A ≠ 0` satisfies `q · A' = r · A` with
polynomials `q ≠ 0` and `r`, and `A · G` is D-finite, then `G` is D-finite. -/
theorem hasseObs_isDFinite_of_mul (A G : ℂ⟦X⟧) (q r : ℂ[X]) (hA : A ≠ 0) (hq : q ≠ 0)
    (h : q • PowerSeries.derivative A = r • A) (hAG : IsDFinite (A * G)) : IsDFinite G := by
  obtain ⟨a, ha, hsum⟩ := hAG
  obtain ⟨S, hmem, hS⟩ := hasseObs_exists_closed_of_annihilator (A * G) a ha hsum
  refine hasseObs_annihilator_of_sat A G hA (Submodule.span ℂ[X] (S : Set ℂ⟦X⟧)) ⟨S, rfl⟩
    fun n ↦ ?_
  induction n with
  | zero => exact hmem
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 := hasseObsSat_derivative_mem (S : Set ℂ⟦X⟧) hS ih
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    have h2 : (fun H : ℂ⟦X⟧ ↦ PowerSeries.derivative H)^[n] G * PowerSeries.derivative A ∈
        hasseObsSat (Submodule.span ℂ[X] (S : Set ℂ⟦X⟧)) := by
      refine hasseObsSat_of_smul hq ?_
      have h3 : q • ((fun H : ℂ⟦X⟧ ↦ PowerSeries.derivative H)^[n] G *
          PowerSeries.derivative A) =
          r • (A * (fun H : ℂ⟦X⟧ ↦ PowerSeries.derivative H)^[n] G) := by
        rw [← mul_smul_comm, h, mul_smul_comm, mul_comm]
      rw [h3]
      exact Submodule.smul_mem _ _ ih
    exact (Submodule.add_mem_iff_left _ h2).mp h1

/-- **Transfer along a hyperexponential factor** (statement (C)). If `A ≠ 0` satisfies
`q · A' = r · A` with polynomials `q ≠ 0` and `r`, then `A · G` is D-finite iff `G` is. -/
theorem hasseObs_isDFinite_mul_iff (A G : ℂ⟦X⟧) (q r : ℂ[X]) (hA : A ≠ 0) (hq : q ≠ 0)
    (h : q • PowerSeries.derivative A = r • A) : IsDFinite (A * G) ↔ IsDFinite G :=
  ⟨hasseObs_isDFinite_of_mul A G q r hA hq h, fun hG ↦
    hasseObs_isDFinite_mul (hasseObs_isDFinite_of_hyperexp A q r hq h) hG⟩

/-- Transfer along an algebraic factor of radical type: if `A^n` is a nonzero polynomial `P`
(`n ≠ 0`), then `n P · A' = P' · A`, and `A · G` is D-finite iff `G` is. For instance
`A = (1 - z²)^{3/2} / 2` with `A² = (1 - z²)³ / 4`. -/
theorem hasseObs_isDFinite_mul_iff_of_pow_eq (A G : ℂ⟦X⟧) (n : ℕ) (hn : n ≠ 0) (P : ℂ[X])
    (hP : P ≠ 0) (h : A ^ n = (P : ℂ⟦X⟧)) : IsDFinite (A * G) ↔ IsDFinite G := by
  have hA : A ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at h
    exact hP (Polynomial.coe_eq_zero_iff.mp h.symm)
  have hnP : (n : ℂ[X]) * P ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) hP
  refine hasseObs_isDFinite_mul_iff A G ((n : ℂ[X]) * P) (Polynomial.derivative P) hA hnP ?_
  have h1 := congrArg (fun H : ℂ⟦X⟧ ↦ PowerSeries.derivative H) h
  simp only [Derivation.leibniz_pow, PowerSeries.derivative_coe, smul_eq_mul, nsmul_eq_mul] at h1
  have hcast : ((n : ℂ[X]) : ℂ⟦X⟧) = (n : ℂ⟦X⟧) :=
    map_natCast (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) n
  rw [hasseObs_smul_eq_mul, hasseObs_smul_eq_mul, ← h1, Polynomial.coe_mul, ← h, hcast]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_sub_one, pow_succ]
  ring

/-- The substitution `z ↦ z^d` on a polynomial multiple: `(c • x)(z^d) = c(z^d) • x(z^d)`. -/
theorem hasseObs_expand_smul (d : ℕ) (hd : d ≠ 0) (c : ℂ[X]) (x : ℂ⟦X⟧) :
    PowerSeries.expand d hd (c • x) = Polynomial.expand ℂ d c • PowerSeries.expand d hd x := by
  have h1 : PowerSeries.expand d hd (c : ℂ⟦X⟧) = ((Polynomial.expand ℂ d c : ℂ[X]) : ℂ⟦X⟧) := by
    ext n
    rw [PowerSeries.coeff_expand, Polynomial.coeff_coe, Polynomial.coeff_coe,
      Polynomial.coeff_expand (Nat.pos_of_ne_zero hd)]
  rw [hasseObs_smul_eq_mul, hasseObs_smul_eq_mul, map_mul, h1]

/-- **Substitution `z ↦ z^d` preserves D-finiteness**: if `g` is D-finite then so is `g(z^d)`,
for every `d ≠ 0`. -/
theorem hasseObs_isDFinite_expand (d : ℕ) (hd : d ≠ 0) (g : ℂ⟦X⟧) (hg : IsDFinite g) :
    IsDFinite (PowerSeries.expand d hd g) := by
  obtain ⟨a, ha, hsum⟩ := hg
  obtain ⟨S, hmem, hS⟩ := hasseObs_exists_closed_of_annihilator g a ha hsum
  have hspan : ∀ x ∈ Submodule.span ℂ[X] (S : Set ℂ⟦X⟧), PowerSeries.expand d hd x ∈
      Submodule.span ℂ[X] (PowerSeries.expand d hd '' (S : Set ℂ⟦X⟧)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem w hw => exact Submodule.subset_span ⟨w, hw, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [hasseObs_expand_smul]; exact Submodule.smul_mem _ _ hx
  have hsat : ∀ x ∈ hasseObsSat (Submodule.span ℂ[X] (S : Set ℂ⟦X⟧)),
      PowerSeries.expand d hd x ∈
        hasseObsSat (Submodule.span ℂ[X] (PowerSeries.expand d hd '' (S : Set ℂ⟦X⟧))) := by
    rintro x ⟨e, he, hx⟩
    refine ⟨Polynomial.expand ℂ d e, ?_, ?_⟩
    · rwa [Ne, Polynomial.expand_eq_zero (Nat.pos_of_ne_zero hd)]
    · rw [← hasseObs_expand_smul]
      exact hspan _ hx
  refine hasseObs_annihilator_of_sat 1 _ one_ne_zero
    (Submodule.span ℂ[X] (PowerSeries.expand d hd '' (S : Set ℂ⟦X⟧)))
    (Submodule.fg_span (S.finite_toSet.image _)) fun n ↦ ?_
  rw [one_mul]
  refine hasseObsSat_iterate_derivative_mem _ ?_ (hsat g hmem) n
  rintro _ ⟨w, hw, rfl⟩
  have h1 : PowerSeries.derivative (PowerSeries.expand d hd w) =
      (Polynomial.C (d : ℂ) * Polynomial.X ^ (d - 1) : ℂ[X]) •
        PowerSeries.expand d hd (PowerSeries.derivative w) := by
    rw [PowerSeries.expand_apply, PowerSeries.derivative_subst (PowerSeries.HasSubst.X_pow hd),
      PowerSeries.derivative_X_pow, ← PowerSeries.expand_apply (hp := hd), hasseObs_smul_eq_mul,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, mul_comm]
  rw [h1]
  exact Submodule.smul_mem _ _ (hsat _ (hS w hw))

/-- If `g(z²)` is D-finite then `g` is D-finite: the coefficient sequence of `g` is the even
part of a P-recursive sequence vanishing at odd indices. -/
theorem hasseObs_isDFinite_of_expand_two (g : ℂ⟦X⟧)
    (h : IsDFinite (PowerSeries.expand 2 two_ne_zero g)) : IsDFinite g := by
  have h1 := isPRecursive_of_isDFinite _ h
  have h2 : IsPRecursive fun n ↦ PowerSeries.coeff n g :=
    isPRecursive_even_part h1 (fun j ↦ PowerSeries.coeff_expand_mul 2 two_ne_zero g j)
      (fun j ↦ PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero g (by omega))
  have h3 := isDFinite_of_isPRecursive _ h2
  have h4 : PowerSeries.mk (fun n ↦ PowerSeries.coeff n g) = g := by
    ext n
    rw [PowerSeries.coeff_mk]
  rwa [h4] at h3

/-- **Change of variable `z ↦ z²`** (statement (D)): `g(z²)` is D-finite iff `g` is. -/
theorem hasseObs_isDFinite_expand_two_iff (g : ℂ⟦X⟧) :
    IsDFinite (PowerSeries.expand 2 two_ne_zero g) ↔ IsDFinite g :=
  ⟨hasseObs_isDFinite_of_expand_two g, hasseObs_isDFinite_expand 2 two_ne_zero g⟩

/-- Statement (D) with the substitution written as `PowerSeries.subst`: `g(z²)` is D-finite iff
`g` is. -/
theorem hasseObs_isDFinite_subst_sq (g : ℂ⟦X⟧) :
    IsDFinite (PowerSeries.subst (PowerSeries.X ^ 2 : ℂ⟦X⟧) g) ↔ IsDFinite g := by
  rw [← PowerSeries.expand_apply 2 two_ne_zero g]
  exact hasseObs_isDFinite_expand_two_iff g

/-- Statement (D) in coefficient form: if `h_{2n} = g_n` and `h_{2n+1} = 0` for all `n`, then
`h` is D-finite iff `g` is. -/
theorem hasseObs_isDFinite_even_iff (g h : ℂ⟦X⟧)
    (heven : ∀ n, PowerSeries.coeff (2 * n) h = PowerSeries.coeff n g)
    (hodd : ∀ n, PowerSeries.coeff (2 * n + 1) h = 0) : IsDFinite h ↔ IsDFinite g := by
  have h1 : h = PowerSeries.expand 2 two_ne_zero g := by
    ext n
    rw [PowerSeries.coeff_expand]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · simp [heven]
    · have h2 : ¬ 2 ∣ 2 * m + 1 := by omega
      simp only [h2, ↓reduceIte, hodd]
  rw [h1]
  exact hasseObs_isDFinite_expand_two_iff g

end Ising3D
