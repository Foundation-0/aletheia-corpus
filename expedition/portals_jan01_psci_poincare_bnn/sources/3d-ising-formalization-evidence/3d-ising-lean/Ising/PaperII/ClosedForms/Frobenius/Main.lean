import Ising.PaperII.ClosedForms.Frobenius.Crit
import Ising.PaperII.ClosedForms.Frobenius.Closure
import Ising.PaperII.ClosedForms.Frobenius.ToFin

/-!
# Stage NoGoC: the general Frobenius criterion (leaf)

The Frobenius defect of a rational power series `F ∈ ℚ⟦t⟧` is `F(t²) - 2 F(t)`
(`noGoC_defect`). This stage proves a necessary condition for closed forms of Onsager type whose
symbols have integer coefficients; the multipliers and the constant are arbitrary complex
numbers.

Conventions (`NoGoCDefs.lean`): `ℤ_(2)` is `noGoC_Z2 = pLocal 2 Nat.prime_two`, the residue
modulo `2^k` is `noGoC_res k`, and `noGoC_AutoMod y` says that the rational sequence `y` is
`2`-integral and that its residues modulo every power of two have a finite binary kernel
(`cubAL_IsAuto`, stage AL). Only finite kernels are asserted, no explicit automaton.

Files of the stage:

* `NoGoCDefs`: the frozen definitions;
* `NoGoCRes` (C-a): residues of `ℤ_(2)`, closure of `noGoC_AutoMod`, shift, dilation, defect;
* `NoGoCLog` (C-b): `log(1 + 2c)` modulo `2^k` in one variable;
* `NoGoCFrob` (C-c, C-d): `Q(X²) = Q(X)² (1 + 2H)` and `(log Q)(X²) - 2 log Q = log(1 + 2H)` for
  ordinary integral polynomials in several variables, and the several-variable form of C-b;
* `NoGoCShift`, `NoGoCLift` (C-e): the ray `(n, dn, …, dn)` and the substitution
  `t = X_0 (X_1 ⋯ X_m)^d` that turns an integer symbol into an ordinary polynomial;
* `NoGoCSingle` (C-f): `noGoC_defect_single`, the defect of one torus mean;
* `NoGoCCrit` (C-g): `noGoC_criterion`, `noGoC_criterion_integral`, `noGoC_not_onsagerInt`;
* `NoGoCType`, `NoGoCClosure` (C-h): closure of `OnsagerType` and of `noGoC_OnsagerInt` under
  sums and scalar multiples, and the elementary members of the class;
* `NoGoCToFin`: the dictionary `noGoC_toFin` and its bridge to `noGoA_ofPS` of stage NoGoA.

The criterion does not decide anything by itself: it is a test. Whether a given series passes it
is a separate question (stages NoGoD to NoGoF treat the cubic lattice).
-/

set_option autoImplicit false

namespace Ising3D

/-- **Stage NoGoC, summary.**

1. One integer symbol in one coupling with `P(0, z) = 1`: the torus mean of `log P` is a rational
   series `T`; its Frobenius defect `T(t²) - 2 T(t)` lies in `2 ℤ_(2)⟦t⟧` and is `2`-automatic
   modulo every power of two.
2. The restricted criterion: if `c₀ + F₀`, `F₀ ∈ ℚ⟦t⟧`, is of Onsager type with integer symbols
   and arbitrary complex multipliers, then `2^e` times the defect of `F₀` is `2`-integral and
   `2`-automatic modulo every power of two, for some `e`.
3. If moreover the defect of `F₀` is `2`-integral, then its residues modulo every `2^k` have a
   finite binary kernel.
4. The classes `OnsagerType` and `noGoC_OnsagerInt` are closed under sums (formulas with
   different numbers of angles are put side by side) and under scalar multiples, and integer
   symbols are a special case of `OnsagerType`. -/
theorem noGoC_main :
    (∀ (m : ℕ) (P : MvPolynomial (Fin 1) (onsager_Angle m)),
      MvPolynomial.constantCoeff P = 1 → noGoC_IntSym P →
        ∃ T : PowerSeries ℚ, onsager_torusMean (onsager_log P) = noGoC_toFin T ∧
          (∀ n, noGoC_TwoDvd (PowerSeries.coeff n (noGoC_defect T))) ∧
          noGoC_AutoMod fun n ↦ PowerSeries.coeff n (noGoC_defect T)) ∧
    (∀ (F₀ : PowerSeries ℚ) (c₀ : ℂ),
      noGoC_OnsagerInt (MvPowerSeries.C c₀ + noGoC_toFin F₀) →
        ∃ e : ℕ, noGoC_AutoMod fun n ↦ 2 ^ e * PowerSeries.coeff n (noGoC_defect F₀)) ∧
    (∀ (F₀ : PowerSeries ℚ) (c₀ : ℂ),
      noGoC_OnsagerInt (MvPowerSeries.C c₀ + noGoC_toFin F₀) →
      (∀ n, PowerSeries.coeff n (noGoC_defect F₀) ∈ noGoC_Z2) →
        ∀ k : ℕ, cubAL_IsAuto
          (cubAL_ofSeq fun n ↦ noGoC_res k (PowerSeries.coeff n (noGoC_defect F₀)))) ∧
    (∀ (n : ℕ) (F G : MvPowerSeries (Fin n) ℂ),
      OnsagerType F → OnsagerType G → OnsagerType (F + G)) ∧
    (∀ (n : ℕ) (F : MvPowerSeries (Fin n) ℂ) (μ : ℂ), OnsagerType F → OnsagerType (μ • F)) ∧
    (∀ (n : ℕ) (F G : MvPowerSeries (Fin n) ℂ),
      noGoC_OnsagerInt F → noGoC_OnsagerInt G → noGoC_OnsagerInt (F + G)) ∧
    (∀ (n : ℕ) (F : MvPowerSeries (Fin n) ℂ) (μ : ℂ),
      noGoC_OnsagerInt F → noGoC_OnsagerInt (μ • F)) ∧
    (∀ (n : ℕ) (F : MvPowerSeries (Fin n) ℂ), noGoC_OnsagerInt F → OnsagerType F) :=
  ⟨fun _ P hP hInt ↦ noGoC_defect_single P hP hInt,
    fun F₀ c₀ h ↦ noGoC_criterion F₀ c₀ h,
    fun F₀ c₀ h hint ↦ (noGoC_criterion_integral F₀ c₀ h hint).2,
    fun _ _ _ hF hG ↦ noGoC_type_add hF hG,
    fun _ _ μ hF ↦ noGoC_type_smul hF μ,
    fun _ _ _ hF hG ↦ noGoC_int_add hF hG,
    fun _ _ μ hF ↦ noGoC_int_smul hF μ,
    fun _ _ hF ↦ noGoC_int_type hF⟩

/-- The criterion with the defect written on the Onsager side: for `G = noGoC_toFin F₀` the
series `G(t²) - 2 G(t)` (`onsager_sq`) is `noGoC_toFin` of the Frobenius defect of `F₀`, and if
`c₀ + G` is of Onsager type with integer symbols and the defect is `2`-integral, then the defect
is `2`-automatic modulo every power of two. -/
theorem noGoC_criterion_onsager (F₀ : PowerSeries ℚ) (c₀ : ℂ)
    (h : noGoC_OnsagerInt (MvPowerSeries.C c₀ + noGoC_toFin F₀))
    (hint : ∀ n, PowerSeries.coeff n (noGoC_defect F₀) ∈ noGoC_Z2) :
    onsager_sq (noGoC_toFin F₀) - 2 • noGoC_toFin F₀ = noGoC_toFin (noGoC_defect F₀) ∧
      noGoC_AutoMod fun n ↦ PowerSeries.coeff n (noGoC_defect F₀) :=
  ⟨(noGoC_toFin_defect F₀).symm, noGoC_criterion_integral F₀ c₀ h hint⟩

/-- **Halving.** If the torus mean of `log P`, `P` an integer symbol with `P(0, z) = 1`, is
`2 F` for a rational series `F` (a term `½ TM log P` of a closed form), then the Frobenius defect
of `F` is `2`-integral and `2`-automatic modulo every power of two: the defect of `2 F` lies in
`2 ℤ_(2)⟦t⟧`, so it can be divided by two exactly. -/
theorem noGoC_defect_half {m : ℕ} (P : MvPolynomial (Fin 1) (onsager_Angle m))
    (hP : MvPolynomial.constantCoeff P = 1) (hInt : noGoC_IntSym P) (F : PowerSeries ℚ)
    (h : onsager_torusMean (onsager_log P) = noGoC_toFin (2 • F)) :
    noGoC_AutoMod fun n ↦ PowerSeries.coeff n (noGoC_defect F) := by
  obtain ⟨T, hT, htwo, hauto⟩ := noGoC_defect_single P hP hInt
  have hTF : T = 2 • F := noGoC_toFin_injective (hT.symm.trans h)
  have hc : ∀ n, PowerSeries.coeff n (noGoC_defect T) =
      2 ^ 1 * PowerSeries.coeff n (noGoC_defect F) := by
    intro n
    rw [hTF, noGoC_coeff_defect, noGoC_coeff_defect, map_nsmul, map_nsmul, nsmul_eq_mul,
      nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have hint : ∀ n, PowerSeries.coeff n (noGoC_defect F) ∈ noGoC_Z2 := by
    intro n
    have h1 := htwo n
    rwa [hc, noGoC_TwoDvd, pow_one, mul_div_cancel_left₀ _ two_ne_zero] at h1
  refine noGoC_autoMod_of_two_pow_mul 1 hint ?_
  have e : (fun n ↦ 2 ^ 1 * PowerSeries.coeff n (noGoC_defect F)) =
      fun n ↦ PowerSeries.coeff n (noGoC_defect T) := by
    funext n
    exact (hc n).symm
  rw [e]
  exact hauto

end Ising3D
