import Verification.Statements.PaperI.PressureSeries
import Verification.Statements.PaperI.Spins
import Verification.Statements.PaperI.EqualTransverse
import Verification.Statements.PaperI.Regularity
import Verification.Statements.PaperI.MixedJets
import Verification.Statements.PaperI.HasseDerivatives
import Verification.Statements.PaperI.ModTwoJets
import Verification.Statements.PaperI.ThermodynamicJets
import Verification.Statements.PaperI.Growth
import Verification.Statements.PaperI.PlusBoundary
import Verification.Statements.PaperI.MeromorphicSeries
import Verification.Statements.PaperI.GeometricBounds
import Verification.Statements.PaperI.RationalPressure
import Verification.Statements.PaperI.LowTemperature
import Verification.Statements.PaperI.LowTemperatureAnalysis
import Verification.Statements.PaperI.LaurentAlgebra
import Verification.Statements.PaperI.SlitDomain
import Verification.Statements.PaperI.AnisotropicFunctions
import Verification.Statements.PaperI.OrdinaryDerivatives
import Verification.Statements.PaperI.PartitionFunction
import Verification.Statements.PaperI.MeromorphicField

noncomputable section

namespace Ising3D

/-! # Part II. Selected theorems

## A. Anisotropic high temperature · Theorem 2.1, Corollary 2.2 and Proposition A.1
-/

section
open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology

/-- **Theorem 2.1.**
Anisotropic high temperature. For each allowed radius, none of the four functions satisfies a
polynomial PDE in the indicated jets. -/
theorem combR_aniso_function_no_ADE {r : ℝ} (hr : 0 < r) (hr' : r ≤ 121 / 10000) :
    -- Check F, P, exp F and exp P separately for algebraic PDEs in the mixed jets.
    ¬ combR_ADE2On combR_anisoF r ∧ ¬ combR_ADE2On combR_anisoP r ∧
      ¬ combR_ADE2On combR_anisoG r ∧ ¬ combR_ADE2On combR_anisoZ r := by
  sorry

end

section
open scoped Polynomial PowerSeries LaurentSeries RatFunc

/-- **Corollary 2.2, formal part.**
Specialize the rational functions `T_n` at a transcendental `q₀`. The resulting
one-variable formal series satisfies no algebraic ODE. Proposition A.1 below
supplies the rational representatives required by `hT`. -/
theorem equalTransverse_specialization_no_ADE (T : ℕ → RatFunc ℚ)
    (hT : ∀ n, ((T n : RatFunc ℚ) : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩))
    (q₀ : ℂ) (hq₀ : Transcendental ℚ q₀) :
    ¬ SatisfiesADE (PowerSeries.mk fun n ↦ RatFunc.eval (algebraMap ℚ ℂ) q₀ (T n)) := by
  sorry

end

section
open scoped PowerSeries Polynomial LaurentSeries

/-- **Proposition A.1.**
One pair of rational families realizes all the slices and their antidiagonal sums.
At every primitive root of order `r ≥ 2`, each slice of total order below `2r − 1` is
regular, while the sum of order `2r − 1` has a simple pole. -/
theorem first_cyclotomic_pole :
    -- 1. Choose R and T once, before choosing a root of unity.
    ∃ (R : ℕ → ℕ → RatFunc ℚ) (T : ℕ → RatFunc ℚ),
      (∀ j k, (R j k : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) ∧
      (∀ n, (T n : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) ∧
      (∀ n, T n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, R p.1 p.2) ∧

      -- 2. For ζ of order r, every slice and sum below order 2r − 1 is regular at ζ.
      ∀ (r : ℕ), 2 ≤ r → ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
        (∀ j k, j + k < 2 * r - 1 → R j k ∈ regAt ζ) ∧
        (∀ n, n < 2 * r - 1 → T n ∈ regAt ζ) ∧

        -- 3. The pole of T_{2r−1} is simple. Multiplying by 1 − qʳ gives a nonzero value at ζ.
        T (2 * r - 1) ∉ regAt ζ ∧
        (1 - (RatFunc.X : RatFunc ℚ) ^ r) * T (2 * r - 1) ∈ regAt ζ ∧
        ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * T (2 * r - 1)) ≠ 0 := by
  sorry

end

section
open Filter Topology

/-! ## B. Low temperature · Theorem 3.1 and Corollary 3.2 -/

/-- **Theorem 3.1, formal part.**
The coefficientwise limit, support and extremal coefficients, and both transverse differential
obstructions. -/
theorem lowT_formal_main :
    -- 1. Fix a monomial and take the infinite-volume limit of its coefficient.
    (∀ e : Fin 2 →₀ ℕ, Tendsto
        (fun L : ℕ ↦ ((MvPowerSeries.coeff e (lowT_logXi L) / (L : ℚ) ^ 3 : ℚ) : ℝ)) atTop
        (𝓝 ((MvPowerSeries.coeff e lowT_freeEnergy : ℚ) : ℝ))) ∧

      -- 2. At transverse order m the largest allowed power of q is d(m) = ⌊m²/4⌋.
      (∀ a m : ℕ, MvPowerSeries.coeff (lowT_mono a m) lowT_freeEnergy ≠ 0 →
        2 ≤ m ∧ a ≤ lowT_d m) ∧
      -- That upper bound is attained for every m ≥ 2, with coefficient 1 or 2.
      (∀ m : ℕ, 2 ≤ m → MvPowerSeries.coeff (lowT_mono (lowT_d m) m) lowT_freeEnergy =
        if Even m then 1 else 2) ∧

      -- 3. Exclude an algebraic ODE for either choice of transverse derivative.
      ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) ∧
      ¬ lowT_SatisfiesADEuOrd (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) := by
  sorry

end

section
open Filter Topology

/-- **Theorem 3.1, analytic part.**
The holomorphic logarithms vanish at the origin and converge locally uniformly after
division by volume. Their limit sums the formal series, gives the physical pressure
for both couplings above six and satisfies neither transverse differential equation. -/
theorem low_temperature_analytic_limit :
    -- 1. Each finite cube has an analytic logarithm normalized to zero at the origin.
    (∀ L : ℕ, AnalyticOnNhd ℂ (lowTX_ell L) (lowTA_polydisc lowTA_rho) ∧
      lowTX_ell L (0, 0) = 0 ∧
      (∀ x ∈ lowTA_polydisc lowTA_rho, HasSum (fun e : Fin 2 →₀ ℕ ↦
        ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1)
        (lowTX_ell L x)) ∧
      ∀ x ∈ lowTA_polydisc lowTA_rho,
        Complex.exp (lowTX_ell L x) = MvPolynomial.aeval ![x.1, x.2] (lowT_Xi L)) ∧

    -- 2. The logarithms per site converge locally uniformly.
    TendstoLocallyUniformlyOn (fun (L : ℕ) (x : ℂ × ℂ) ↦ lowTX_ell L x / (L : ℂ) ^ 3)
      lowTA_F atTop (lowTA_polydisc lowTA_rho) ∧
    -- The limit sums the formal series and is analytic throughout the polydisc.
    (∀ x ∈ lowTA_polydisc lowTA_rho, HasSum (fun e : Fin 2 →₀ ℕ ↦
        ((MvPowerSeries.coeff e lowT_freeEnergy : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1) (lowTA_F x)) ∧
      AnalyticOnNhd ℂ lowTA_F (lowTA_polydisc lowTA_rho) ∧

      -- 3. When both couplings exceed six, the physical pressure is Kx + 2Kp + F.
      (∀ Kx Kp : ℝ, 6 < Kx → 6 < Kp →
        Tendsto (fun L : ℕ ↦ Real.log (lowT_Z L Kx Kp) / (L : ℝ) ^ 3) atTop
          (𝓝 (Kx + 2 * Kp +
            (lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ))).re)) ∧
        (lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ))).im = 0) ∧

      -- 4. Every allowed radius gives both differential obstructions.
      (∀ r : ℝ, 0 < r → r ≤ lowTA_rho → ¬ lowTA_ADEuOn lowTA_F r) ∧
      (∀ r : ℝ, 0 < r → r ≤ lowTA_rho → ¬ lowTA_ADEuOrdOn lowTA_F r) := by
  sorry

end

section
open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology

/-- **Corollary 3.2.**
Differential transcendence and non-D-finiteness in the transverse variable, for ordinary
and Euler derivatives. The full pressure and partition function use the principal branches.
The transverse response differentiates both transverse couplings together. -/
theorem low_temperature_differential_transcendence {r : ℝ} (hr : 0 < r) (hrρ : r ≤ lowTA_rho) :
    -- 1. The normalized functions and the response use the full polydisc.
    NoTransverseODE (fun x ↦ Complex.exp (lowTA_F x)) (lowTA_polydisc r) ∧
    (∀ j : ℕ, NoTransverseODE (lowTA_deltaU^[j] lowTA_F) (lowTA_polydisc r)) ∧
    NoTransverseODE (fun x ↦ 2 - 4 * lowTA_deltaU lowTA_F x) (lowTA_polydisc r) ∧

    -- 2. The full pressure and partition function use the slit domain.
    NoTransverseODE lowTX_pressure (lowTX_slit r) ∧
    NoTransverseODE lowTX_partitionZ (lowTX_slit r) ∧
    (∀ x ∈ lowTX_slit r, lowTX_partitionZ x =
      x.1 ^ (-(1 / 4) : ℂ) * x.2 ^ (-(1 / 2) : ℂ) * Complex.exp (lowTA_F x)) ∧

    -- 3. Vary both transverse couplings together. The derivative is 2 − 4δF.
    ∀ Kx Kp : ℝ, 6 < Kx → 6 < Kp →
      HasDerivAt (fun K : ℝ ↦
          lowTX_pressure ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * K) : ℂ)))
        (2 - 4 * lowTA_deltaU lowTA_F
          ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ))) Kp ∧
      -- Taking the real part gives the physical response.
      HasDerivAt (fun K : ℝ ↦ Kx + 2 * K +
          (lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * K) : ℂ))).re)
        (2 - 4 * (lowTA_deltaU lowTA_F
          ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ))).re) Kp := by
  sorry

end

section
open scoped PowerSeries Polynomial LaurentSeries

/-! ## C. Isotropic high temperature · Theorems 4.1, 4.4, 4.5 and 4.6 -/

/-- **Theorem 4.1.**
Infinite derivative spans for the normalized partition function and any power series
satisfying the displayed quadratic identity. -/
theorem comb_partition_span_not_finite :
    -- The derivatives of G span an infinite-dimensional space over ℂ(z).
    ¬ Module.Finite (RatFunc ℂ) (Submodule.span (RatFunc ℂ)
        (Set.range fun j : ℕ ↦ ((iterDeriv j artMerG : ℂ⟦X⟧) : LaurentSeries ℂ))) ∧

    -- The conclusion also holds for every Z satisfying the quadratic identity.
    ∀ Zs : ℂ⟦X⟧, Zs ^ 2 * (1 - PowerSeries.X ^ 2) ^ 3 = 4 * artMerG ^ 2 →
      ¬ Module.Finite (RatFunc ℂ) (Submodule.span (RatFunc ℂ)
        (Set.range fun j : ℕ ↦ ((iterDeriv j Zs : ℂ⟦X⟧) : LaurentSeries ℂ))) := by
  sorry

end

section
open PowerSeries
universe u v

/-- **Theorem 4.4.**
The two pairs of jets have transcendence degree two over ℂ(z). The two triples have
transcendence degree three. -/
theorem combQI_main_thm_indep :
    -- Pairs. H and H′ are independent. The analogous energy pair requires J ≠ 0.
    Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ artIndepH,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepH)} :
            Set (LaurentSeries ℂ))) = 2 ∧
      (∀ J : ℂ, J ≠ 0 → Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ (artIndepEnergy J),
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (artIndepEnergy J))} :
            Set (LaurentSeries ℂ))) = 2) ∧

      -- Triples. Test F, F′, F″ together and P, P′, P″ together in a separate clause.
      Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ artIndepF,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepF),
          HahnSeries.ofPowerSeries ℤ ℂ
            (PowerSeries.derivative (PowerSeries.derivative artIndepF))} :
            Set (LaurentSeries ℂ))) = 3 ∧
      Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ artIndepP,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepP),
          HahnSeries.ofPowerSeries ℤ ℂ
            (PowerSeries.derivative (PowerSeries.derivative artIndepP))} :
            Set (LaurentSeries ℂ))) = 3 := by
  sorry

end

section
open PowerSeries

/-- **Theorem 4.5.**
The weighted dimension of the normalized Hasse jets modulo two has no quadratic
upper bound. Unfold `artIndep_growthStatement` to see the quantifiers over `E`,
the bound `C` and the cutoff `N`. -/
theorem artTower_growthStatement_holds : artIndep_growthStatement := by
  sorry

end

section
open PowerSeries
universe u v

/-- **Theorem 4.6.**
Individual transcendence of the six germs over the field of Laurent expansions of globally
meromorphic functions. -/
theorem combQI_main_thm_mer :
    -- First identify the base field with the set of global meromorphic expansions.
    (combQI_merField : Set (LaurentSeries ℂ)) = combQI_merSet ∧

      -- Each of the six extensions adjoins one germ and has transcendence degree one.
      Algebra.trdeg ↥combQI_merField ↥(combQI_merAdjoin artMerF) = 1 ∧
      Algebra.trdeg ↥combQI_merField ↥(combQI_merAdjoin artMerH) = 1 ∧
      Algebra.trdeg ↥combQI_merField ↥(combQI_merAdjoin artMerG) = 1 ∧
      Algebra.trdeg ↥combQI_merField ↥(combQI_merAdjoin artMerP) = 1 ∧
      (∀ J : ℂ, J ≠ 0 →
        Algebra.trdeg ↥combQI_merField ↥(combQI_merAdjoin (artMerEnergy J)) = 1) ∧
      Algebra.trdeg ↥combQI_merField ↥(combQI_merAdjoin combQI_Z) = 1 := by
  sorry

end

end Ising3D

end
