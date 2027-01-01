import Verification.Statements.PaperII.Model
import Verification.Statements.PaperII.PressureGerm
import Verification.Statements.PaperII.ThreeTerms

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-! # Part II. Selected theorems

## A. Construct the coefficient rows · C8, C9
-/

/-- **C8 (Theorem 4.4).**
Exact divisibility gives a polynomial over the integers of degree at most 2n. -/
theorem divisibility_and_degree (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : ℤ[X], Cpoly n = (1 - X) ^ n * P.map (Int.castRingHom ℚ) ∧
      Bpoly n = P.map (Int.castRingHom ℚ) ∧ P.natDegree ≤ 2 * n := by
  sorry

/-- **C9 (Sections 2–3, Theorem 4.5 and equation (1.6)).**
Normalize the spin sum, reconstruct an entire row on one cube and extract any
coefficient in two ways. The spin identity holds for `L ≥ 3`. -/
theorem partition_function_and_coefficient_traces :
    -- 1. For L ≥ 3, prove degree six and rule out truncation in the natural exponent.
    (∀ (L : ℕ) [NeZero L], 3 ≤ L →
      (∀ v : Torus L, (torusGraph L).degree v = 6) ∧
      (∀ S : Finset (Torus L), edgesIn (torusGraph L) S ≤ 3 * S.card ∧
        ((3 * S.card - edgesIn (torusGraph L) S : ℕ) : ℤ) =
          3 * (S.card : ℤ) - (edgesIn (torusGraph L) S : ℤ)) ∧
      -- The constant term allows formal division. The all-plus factor restores Z.
      (QV L).coeff 0 = 1 ∧
      ∀ K h : ℝ, 0 < torusPartitionFn L K h ∧
        torusPartitionFn L K h =
          Real.exp ((3 * K + h) * (L : ℝ) ^ 3) *
            ((QV L).map (eval₂RingHom (Int.castRingHom ℝ) (Real.exp (-4 * K)))).eval
              (Real.exp (-2 * h))) ∧

    -- 2. Fix n. One cube of side L > 2n suffices for every order 1 ≤ m ≤ n.
    ∀ n : ℕ, 1 ≤ n →
      (∀ (L : ℕ) [NeZero L], 2 * n < L →
        -- The normalized Kummer trace is the full polynomial evaluated at (t,y).
        ((7 : KummerBaseField KummerBase (Torus L))⁻¹) ^ Fintype.card (Torus L) *
          Algebra.trace (KummerBaseField KummerBase (Torus L)) (KummerField KummerBase (Torus L))
            (incidenceProduct KummerBase (torusGraph L) kT kY) =
          algebraMap KummerBase (KummerBaseField KummerBase (Torus L)) (evalTY (QV L)) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ n → newtonSum L m = G m) ∧
        -- The cyclic norms are polynomials. Their diagonal coefficients give C_n.
        ∃ P : ℕ → Ey[X],
          (∀ m, 1 ≤ m → m ≤ n →
            algebraMap Ey[X] (RatFn Ey) (P m) = cycNorm (QE L) m ∧
            (P m).coeff 0 = 1 ∧ (P m).coeff m = -((L : Ey) ^ 3 * algebraMap ℚ[X] Ey (G m))) ∧
          algebraMap ℚ[X] Ey (Cpoly n) = ((Nat.choose (2 * n) n : ℕ) : Ey) / 2 -
            ((L : Ey) ^ 3)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
              ((Nat.choose (2 * n) (n + m) : ℕ) : Ey) * (P m).coeff m) ∧

      -- 3. Put q = 2n+1. The coefficient of y^k is Tr(B_n/y^k)/q over the field of y^q.
      ∀ k : ℕ, k ≤ 2 * n →
        ((2 * n + 1 : ℕ) : RatFn (CyclotomicField (2 * n + 1) ℚ))⁻¹ *
            (Algebra.trace
              (IntermediateField.adjoin (CyclotomicField (2 * n + 1) ℚ)
                {ratVar (CyclotomicField (2 * n + 1) ℚ) ^ (2 * n + 1)})
              (RatFn (CyclotomicField (2 * n + 1) ℚ))
              (algebraMap (CyclotomicField (2 * n + 1) ℚ)[X] (RatFn (CyclotomicField (2 * n + 1) ℚ))
                  ((Cpoly n).map (algebraMap ℚ (CyclotomicField (2 * n + 1) ℚ))) /
                (ratVar (CyclotomicField (2 * n + 1) ℚ) ^ k *
                  (1 - ratVar (CyclotomicField (2 * n + 1) ℚ)) ^ n)) :
              RatFn (CyclotomicField (2 * n + 1) ℚ)) =
          algebraMap ℚ (RatFn (CyclotomicField (2 * n + 1) ℚ)) ((Bpoly n).coeff k) ∧
        -- The equivalent finite average evaluates B_n directly, including at y = 1.
        ∀ ω : ℂ, IsPrimitiveRoot ω (2 * n + 1) →
          (((Bpoly n).coeff k : ℚ) : ℂ) = ((2 * n + 1 : ℕ) : ℂ)⁻¹ *
            ∑ j ∈ Finset.range (2 * n + 1), ((ω ^ j)⁻¹) ^ k * aeval (ω ^ j) (Bpoly n) := by
  sorry

/-! ## B. Pressure and its inverse problem · C13, C16 -/

/-- **C13 (Theorem 6.1).**
Thermodynamic limit, pressure expansion, absolute and uniform convergence, and a one-sided
truncation bound for all real fields. -/
theorem pressure_in_magnetic_field :
    -- 1. Take the limit over increasing cubes at fixed y and h.
    (∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ,
      Tendsto (fun L : ℕ ↦ finitePressure (L + 1) (couplingOf y) h) atTop
        (𝓝 (pressure3D y h))) ∧

    -- 2. Evaluate the limit by the row series for all real fields.
    (∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ,
      pressure3D y h = Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y -
        ∑' n : ℕ, Bval (n + 1) y / ((n : ℝ) + 1) * xiOf y h ^ (n + 1)) ∧

    -- 3. Absolute convergence holds at each point.
    (∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ, Summable fun n : ℕ ↦
      |Bval (n + 1) y / ((n : ℝ) + 1) * xiOf y h ^ (n + 1)|) ∧

    -- 4. Convergence is uniform on the full product (0,1] × ℝ.
    TendstoUniformlyOn
      (fun (N : ℕ) (p : ℝ × ℝ) ↦ ∑ n ∈ Finset.range N,
        Bval (n + 1) p.1 / ((n : ℝ) + 1) * xiOf p.1 p.2 ^ (n + 1))
      (fun p : ℝ × ℝ ↦ ∑' n : ℕ, Bval (n + 1) p.1 / ((n : ℝ) + 1) * xiOf p.1 p.2 ^ (n + 1))
      atTop (Set.Ioc 0 1 ×ˢ Set.univ) ∧

    -- 5. The finite truncation is an upper bound, with an explicit error.
    ∀ N : ℕ, 1 ≤ N → ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ,
      0 ≤ truncatedPressure N y h - pressure3D y h ∧
        truncatedPressure N y h - pressure3D y h ≤
          (1 / Real.cosh h ^ 2) ^ (N + 1) / Real.sqrt N := by
  sorry

/-- **C16 (Theorem 6.2).**
The pressure determines its germ, the germ determines row values and sufficiently
rich data determine the coefficients. The converse reconstructs the pressure.
Each of the seven steps below specifies its own domain. -/
theorem pressure_germ_and_recovery :
    -- 1. Sum the series and characterize its germ for 0 < y ≤ 1.
    (∀ y : ℝ, 0 < y → y ≤ 1 →
      (∀ t : ℂ, ‖t‖ < 1 →
        HasSum (fun m : ℕ ↦ -((aeval y (G (m + 1)) : ℝ) : ℂ) / (m + 1) * t ^ (m + 1))
          (fy y t)) ∧
      (∀ F : ℂ → ℂ, IsExactPressureGerm y F ↔ F =ᶠ[𝓝 0] fy y) ∧
      -- A holomorphic candidate extends this equality across the open disk.
      ∀ F : ℂ → ℂ, IsExactPressureGerm y F → DifferentiableOn ℂ F (ball 0 1) →
        Set.EqOn F (fy y) (ball 0 1)) ∧

    -- 2. Taylor data or pressure on a positive-field interval determine all fields.
    (∀ y : ℝ, 0 < y → y ≤ 1 →
      (AnalyticOnNhd ℂ (fy y) (ball 0 1) ∧ fy y 0 = 0 ∧
        ∀ h : ℝ, 0 < h → fy y ((Real.exp (-2 * h) : ℝ) : ℂ) =
          ((pressure3D y h - 3 * couplingOf y - h : ℝ) : ℂ)) ∧
      IsExactPressureGerm y (fy y) ∧
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) →
        (taylorAtZero F = taylorAtZero (fy y) ∨
          ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ ∀ h ∈ Set.Ioo a b,
            F ((Real.exp (-2 * h) : ℝ) : ℂ) =
              ((pressure3D y h - 3 * couplingOf y - h : ℝ) : ℂ)) →
        Set.EqOn F (fy y) (ball 0 1) ∧
        -- Use spin reversal for h < 0 and the radial limit t ↑ 1 for h = 0.
        (∀ h : ℝ, h ≠ 0 → F ((Real.exp (-2 * |h|) : ℝ) : ℂ) =
          ((pressure3D y h - 3 * couplingOf y - |h| : ℝ) : ℂ)) ∧
        Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1)
          (𝓝 ((pressure3D y 0 - 3 * couplingOf y : ℝ) : ℂ))) ∧

    -- 3. Formal inversion gives B_n(y). From here through clause 6, y < 1.
    (∀ y : ℝ, 0 < y → y < 1 →
      (∃! T : ℂ⟦X⟧, PowerSeries.constantCoeff T = 0 ∧
        PowerSeries.C ((1 - y : ℝ) : ℂ) * T = PowerSeries.X * (1 + T) ^ 2) ∧
      ∀ T : ℂ⟦X⟧, PowerSeries.constantCoeff T = 0 →
        PowerSeries.C ((1 - y : ℝ) : ℂ) * T = PowerSeries.X * (1 + T) ^ 2 →
        ∀ F : ℂ → ℂ, IsExactPressureGerm y F → ∀ n : ℕ, 1 ≤ n →
          (n : ℂ) * PowerSeries.coeff n
              (PowerSeries.logOf (1 + T) - (taylorAtZero F).subst T) =
            ((Bval n y : ℝ) : ℂ)) ∧

    -- 4. Local analytic inversion gives the same value B_n(y).
    (∀ y : ℝ, 0 < y → y < 1 →
      ∃ τ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = 0 ∧
        (∀ᶠ ξ in 𝓝 (0 : ℂ), ((1 - y : ℝ) : ℂ) * τ ξ / (1 + τ ξ) ^ 2 = ξ) ∧
        ∀ F : ℂ → ℂ, IsExactPressureGerm y F → ∀ n : ℕ, 1 ≤ n →
          (n : ℂ) * PowerSeries.coeff n (taylorAtZero fun ξ ↦ Complex.log (1 + τ ξ) - F (τ ξ)) =
            (Bval n y : ℂ)) ∧

    -- 5. Infinitely many y values determine real coefficients.
    (∀ S : Set ℝ, S.Infinite → S ⊆ Set.Ioo 0 1 →
      ∀ F : ℝ → ℂ → ℂ, (∀ y ∈ S, IsExactPressureGerm y (F y)) →
      ∀ T : ℝ → ℂ⟦X⟧, (∀ y ∈ S, PowerSeries.constantCoeff (T y) = 0 ∧
        PowerSeries.C ((1 - y : ℝ) : ℂ) * T y = PowerSeries.X * (1 + T y) ^ 2) →
      ∀ a : ℕ → ℕ → ℝ,
        (∀ n : ℕ, 1 ≤ n → ∀ y ∈ S,
          ((∑ k ∈ Finset.range (2 * n + 1), a n k * y ^ k : ℝ) : ℂ) =
            (n : ℂ) * PowerSeries.coeff n
              (PowerSeries.logOf (1 + T y) - (taylorAtZero (F y)).subst (T y))) →
        ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ 2 * n → a n k = ((Bpoly n).coeff k : ℝ)) ∧

    -- 6. A single transcendental y determines integer coefficients.
    (∀ y : ℝ, 0 < y → y < 1 → Transcendental ℚ y →
      ∀ F : ℂ → ℂ, IsExactPressureGerm y F →
      ∀ T : ℂ⟦X⟧, PowerSeries.constantCoeff T = 0 →
        PowerSeries.C ((1 - y : ℝ) : ℂ) * T = PowerSeries.X * (1 + T) ^ 2 →
      ∀ a : ℕ → ℕ → ℤ,
        (∀ n : ℕ, 1 ≤ n →
          ((∑ k ∈ Finset.range (2 * n + 1), (a n k : ℝ) * y ^ k : ℝ) : ℂ) =
            (n : ℂ) * PowerSeries.coeff n
              (PowerSeries.logOf (1 + T) - (taylorAtZero F).subst T)) →
        ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ 2 * n → ((a n k : ℤ) : ℚ) = (Bpoly n).coeff k) ∧

    -- 7. Conversely the full array recovers the pressure, including at y = 1.
    ∀ y : ℝ, 0 < y → y ≤ 1 → ∀ h : ℝ,
      HasSum (fun n : ℕ ↦
          (∑ k ∈ Finset.range (2 * (n + 1) + 1), ((Bpoly (n + 1)).coeff k : ℝ) * y ^ k) /
            ((n : ℝ) + 1) * xiOf y h ^ (n + 1))
        (Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y - pressure3D y h) := by
  sorry

/-! ## C. Magnetic series and magnetization · C69, C18 -/

/-- **C69 (Theorem 6.6).**
Both rooted sums have finite support at every order. The three formal conclusions
for an indeterminate `y` have no real-parameter hypothesis. Only the five specialized
conclusions require a transcendental real `y` in `(0,1)`. -/
theorem magnetic_transcendence_and_block_support :
    -- 1. At each order only finitely many placements have nonzero total block weight.
    (∀ (β : ℝ) (m : ℕ),
      (Function.support fun x : Fin m → CubicSite ↦ ∑ H ∈ blockGraphs (m + 1),
        mayerWeight cubicLattice β H (Fin.cons 0 x : Fin (m + 1) → CubicSite)).Finite ∧
      (Function.support fun x : Fin m → FreeGroup (Fin 3) ↦ ∑ H ∈ blockGraphs (m + 1),
        mayerWeight regularTree6 β H (Fin.cons 1 x : Fin (m + 1) → FreeGroup (Fin 3))).Finite) ∧

    -- 2. Formal series with y indeterminate. No real parameter is required.
    ¬ IsDiffAlgebraic (fSeries.map toE0) ∧
    ¬ IsDiffAlgebraic (calF.map toE0) ∧
    ¬ IsDiffAlgebraic (calB.map toE0) ∧

    -- 3. Specialize at a transcendental real y for the five remaining assertions.
    ∀ y : ℝ, 0 < y → y < 1 → Transcendental ℚ y →
      ¬ IsDiffAlgebraicOver (PowerSeries.mk fun m ↦ (latticeCorrCoeff (couplingOf y) m : ℂ)) ∧
      ¬ IsDiffAlgebraicOver (taylorAtZero (fy y)) ∧
      ¬ IsDiffAlgebraicOver (taylorAtZero (minusDensity y)) ∧
      ¬ IsDiffAlgebraicOver (calF.map (specAt (y : ℂ))) ∧
      ¬ IsDiffAlgebraicOver (calB.map (specAt (y : ℂ))) := by
  sorry

/-- **C18 (Corollary 7.2).**
Magnetization is the field derivative at every nonzero field. Its right limit at
zero determines the asymptotics of the moments and the zero-field remainder. -/
theorem magnetization_and_zero_field_remainder (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    -- At h ≠ 0 the derivative exists. At h = 0 take the right limit.
    (∀ h : ℝ, h ≠ 0 → HasDerivAt (pressure3D y) (magnetization y h) h) ∧
    Tendsto (magnetization y) (𝓝[>] 0) (𝓝 (spontaneousMag y)) ∧

    -- The moment and the truncation error have the same scaled limit.
    Tendsto (fun n : ℕ ↦ Real.sqrt n * moment n y) atTop
      (𝓝 (spontaneousMag y / Real.sqrt Real.pi)) ∧
    Tendsto (fun N : ℕ ↦ Real.sqrt N * (truncatedPressure N y 0 - pressure3D y 0)) atTop
      (𝓝 (spontaneousMag y / Real.sqrt Real.pi)) := by
  sorry

/-! ## D. The critical temperature and fixed-step error · C65, C67 -/

/-- **C65 (Theorem 8.1, equation (1.10)).**
The upper bounds on the reduced critical temperature are nonincreasing and tend to `1/K_c`. -/
theorem critical_temperature_bounds :
    -- 1. The integral polynomial represents the scaled partial sum.
    (∀ N k : ℕ, ∃ z : ℤ, (critXPoly N).coeff k = z) ∧
    (∀ (N : ℕ) (y : ℝ), aeval y (critXPoly N) = 4 ^ N * critX N y) ∧

    -- 2. The critical threshold is positive, and the finite root is attained.
    (0 < critCoupling ∧ ∃ K : ℝ, 0 < K ∧ 0 < spontaneousMag (Real.exp (-4 * K))) ∧
    (∀ N : ℕ, 1 ≤ N → (critRoots N).Nonempty ∧ critY N ∈ critRoots N) ∧

    -- 3. The finite couplings give a lower bound after rescaling and tend to K_c.
    (∀ N : ℕ, 1 ≤ N →
      critK N * Real.sqrt (1 - 1 / Real.sqrt ((N : ℝ) + 1)) ≤ critCoupling) ∧
    Tendsto critK atTop (𝓝 critCoupling) ∧

    -- 4. The upper bounds are nonincreasing and converge to the reduced critical temperature.
    (∀ N : ℕ, 1 ≤ N → 1 / critCoupling ≤ critTBound N ∧ critTBound (N + 1) ≤ critTBound N) ∧
    Tendsto critTBound atTop (𝓝 (1 / critCoupling)) := by
  sorry

/-- **C67 (Section 8.2, after (8.11)).**
The error bound for the second difference at each fixed step uses no power-law assumption. -/
theorem heat_difference_error (N : ℕ) (hN : 1 ≤ N) (d : ℝ) (hd0 : 0 < d) (hd : d < 1 / 3) :
    |secondDiff (heatPN N) d - secondDiff heatP d| ≤
      (2 / Real.sqrt N + 12 * |critK N - critCoupling|) / d ^ 2 := by
  sorry

/-! ## E. Recover the specific-heat exponent · C110, C106

Both formulas assume the high-temperature power law (8.10).

    (1 − τ)² p″(τ) ∼ A τ^(−α)    as τ ↓ 0,   with A > 0 and α > 0.

In C110 it is a hypothesis on the whole theorem. In C106 it appears only after
the two unconditional claims. Each formula takes `N → ∞` before the outer limit.
Neither formula proves the power law or gives a numerical value for `α`.
-/

/-- **C110 (Equation (8.12), conditional on (8.10)).**
The log ratio of second differences recovers α. Take N to infinity first at each sufficiently
large fixed q. -/
theorem critical_exponent_from_differences_power_law (A α : ℝ) (hA : 0 < A) (hα : 0 < α)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    ∃ Lq : ℕ → ℝ,
      -- Both differences are positive on the relevant tails.
      (∀ᶠ q : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        0 < secondDiff (heatPN N) (1 / q) ∧ 0 < secondDiff (heatPN N) (2 / q)) ∧

      -- Inner limit. Fix a sufficiently large q and let N tend to infinity.
      (∀ᶠ q : ℕ in atTop, Tendsto (fun N : ℕ ↦
          Real.log (secondDiff (heatPN N) (1 / q) / secondDiff (heatPN N) (2 / q)) / Real.log 2)
        atTop (𝓝 (Lq q))) ∧

      -- Outer limit. Now let q tend to infinity.
      Tendsto Lq atTop (𝓝 α) := by
  sorry

/-- **C106 (Equation (8.13) and its finite-row approximation).**
The first two conclusions hold without (8.10). Under (8.10), positivity makes
the two quotient limits meaningful, and their iterated limit is `α`. -/
theorem heat_three_terms_from_finite_rows :
    -- 1. Unconditional. The pressure is C² on the open high-temperature interval.
    ContDiffOn ℝ 2 heatP (Set.Ioo 0 1) ∧

    -- 2. Unconditional. Fix j ≥ 4. The approximations b_{N,j} converge to b_j as N grows.
    (∀ j : ℕ, 4 ≤ j → Tendsto (fun N : ℕ ↦ heatBN N j) atTop (𝓝 (heatB j))) ∧

    -- 3. Conditional. Assume the one-sided power law (8.10) only from here on.
    ∀ A α : ℝ, 0 < A → 0 < α →
      Asymptotics.IsEquivalent (𝓝[>] 0)
        (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α)) →
      α < 1 ∧
      -- At large j the limiting denominator exceeds b_j².
      (∀ᶠ j : ℕ in atTop, 0 < heatB j ∧ heatB j ^ 2 < heatThreeDenom heatB j ∧
        -- For this j the finite denominator is eventually positive as N grows.
        (∀ᶠ N : ℕ in atTop, 0 < heatThreeDenom (heatBN N) j) ∧
        Tendsto (fun N : ℕ ↦ heatThree (heatBN N) j) atTop (𝓝 (heatThree heatB j))) ∧
      -- Only after taking the inner limit do we send j to infinity.
      Tendsto (heatThree heatB) atTop (𝓝 α) := by
  sorry

end IsingGalois

end
