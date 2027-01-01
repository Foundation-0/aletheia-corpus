import Ising.Shared.Consequences.DifferentialEquations.TopPoleCap
import Ising.Shared.Anisotropic.Poles.PoleLeadLam

/-!
# The leading coefficient of the slices at the maximal pole order (box form) and the limit

Let `ζ` be a primitive `r`-th root of unity, `r ≥ 2`, and `R` a rational function whose
expansion at `q = 0` is the slice `R_{j,k}` of the free energy, `j + k = (2r - 1) + l`. By
`toppole_cap` the pole of `R` at `ζ` has order at most `2l + 1`.

* `slice_htFreeEnergy_lead`: for `N ≥ 2j, 2k` the leading coefficient
  `((1 - q^r)^(2l + 1) R)(ζ)` is the mixed difference over the four cross-sections
  `(N + 1 - ε₀) × (N + 1 - ε₁)` of `bondDirLead`: the sum of the coefficients of the hop
  polynomial `Σ_T A_T (H^{2l} A)_T` (`bondLeadPair`) of the cross-section at the monomials with
  `2j + 2k` bonds, `2k` of them of direction `2`.
* `tendsto_one_sub_pow_mul_eval`: for `R ∈ polarAt z r n` the function
  `q ↦ (1 - q^r)^n R(q)` tends to `polarLead z r n R` as `q → z`, `q ≠ z`; in particular
  (`tendsto_slice_htFreeEnergy_lead`) the limit in the hypothesis of statement C30 is
  `((1 - q^r)^(2(j+k)+3-4r) R)(ζ)`.
-/

open Filter Topology
open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-- The sum of the coefficients of the hop polynomial `Σ_{T ⊆ Ω, |T| = 2r} A_T (H^n A)_T` of
the cross-section `Ω` (with all its bonds) at the monomials of degree `N` with `K` bonds of
direction `2`. -/
noncomputable def bondDirLead (Ω : Finset Site) (r : ℕ) (z : ℂ) (n N K : ℕ) : ℂ :=
  ∑ μ ∈ ((bonds Ω).finsuppAntidiag N).filter (fun μ ↦ dirDeg μ = K),
    (bondLeadPair Ω (bonds Ω) r z n).coeff μ

/-- The leading coefficient of the graded sums of coefficients of `log λ` at total degree
`4r - 2 + 2l`. -/
theorem polarLead_bondDirSum {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 2 ≤ r)
    (Ω : Finset Site) {N l : ℕ} (hN : N + 2 = 4 * r + 2 * l) (K : ℕ) :
    polarLead ζ r (2 * l + 1) (bondDirSum Ω N K) = bondDirLead Ω r ζ (2 * l) N K := by
  have hdeg : ∀ μ ∈ ((bonds Ω).finsuppAntidiag N).filter (fun μ ↦ dirDeg μ = K),
      μ.degree + 2 = 4 * r + 2 * l := fun μ hμ ↦ by
    rw [degree_eq_of_mem_finsuppAntidiag (Finset.mem_filter.mp hμ).1]
    exact hN
  rw [bondDirSum, polarLead_sum _ _ fun μ hμ ↦
    mem_polarAt_iff.mpr (bondLogLam_poleCap_of_degree hζ Ω (bonds Ω) (hdeg μ hμ))]
  exact Finset.sum_congr rfl fun μ hμ ↦ polarLead_coeff_bondLogLam hζ hr Ω (bonds Ω) (hdeg μ hμ)

/-- The leading coefficient of `sliceRat j k N`, `j + k = (2r - 1) + l`: the mixed difference
of `bondDirLead` over the four cross-sections. -/
theorem polarLead_sliceRat {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 2 ≤ r)
    {j k l : ℕ} (hjk : j + k = 2 * r - 1 + l) (N : ℕ) :
    polarLead ζ r (2 * l + 1) (sliceRat j k N) =
      ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : ℂ) ^ (ε₀ + ε₁) *
        bondDirLead (crossSection (N + 1 - ε₀) (N + 1 - ε₁)) r ζ (2 * l) (2 * j + 2 * k)
          (2 * k) := by
  have hm : ∀ m : ℕ, ((-1 : RatFunc ℚ) ^ m) ∈ regAt ζ := fun m ↦
    Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) m
  have hv : ∀ m : ℕ, ratEval ζ ((-1 : RatFunc ℚ) ^ m) = (-1 : ℂ) ^ m := fun m ↦ by
    rw [ratEval_pow (Subring.neg_mem _ (Subring.one_mem _)), ratEval_neg (Subring.one_mem _),
      ratEval_one]
  have hb : ∀ Ω : Finset Site, bondDirSum Ω (2 * j + 2 * k) (2 * k) ∈
      polarAt ζ r (2 * l + 1) := fun Ω ↦
    polarAt_mono (by omega) (bondDirSum_mem_polarAt hζ Ω _ _)
  rw [sliceRat, polarLead_sum _ _ fun ε₀ _ ↦ sum_mem fun ε₁ _ ↦
    regAt_mul_mem_polarAt (hm _) (hb _)]
  refine Finset.sum_congr rfl fun ε₀ _ ↦ ?_
  rw [polarLead_sum _ _ fun ε₁ _ ↦ regAt_mul_mem_polarAt (hm _) (hb _)]
  refine Finset.sum_congr rfl fun ε₁ _ ↦ ?_
  rw [polarLead_regAt_mul (hm _) (hb _), hv, polarLead_bondDirSum hζ hr _ (by omega)]

/-- **The leading coefficient of the slices at the maximal pole order (box form).** For a
primitive `r`-th root of unity `ζ`, `r ≥ 2`, `j + k = (2r - 1) + l`, `N ≥ 2j, 2k` and every
rational function `R` whose expansion at `q = 0` is `R_{j,k}`: the value at `ζ` of
`(1 - q^r)^(2l + 1) R` is the mixed difference over the four cross-sections
`(N + 1 - ε₀) × (N + 1 - ε₁)` of the sums of the coefficients of the hop polynomial
`Σ_T A_T (H^{2l} A)_T` at the monomials with `2j + 2k` bonds, `2k` of them of direction `2`. -/
theorem slice_htFreeEnergy_lead {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 2 ≤ r)
    {j k l N : ℕ} (hjk : j + k = 2 * r - 1 + l) (hj : 2 * j ≤ N) (hk : 2 * k ≤ N)
    (R : RatFunc ℚ) (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (2 * l + 1) * R) =
      ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : ℂ) ^ (ε₀ + ε₁) *
        bondDirLead (crossSection (N + 1 - ε₀) (N + 1 - ε₁)) r ζ (2 * l) (2 * j + 2 * k)
          (2 * k) := by
  rw [eq_sliceRat_of_coe_eq hj hk hR]
  exact polarLead_sliceRat hζ hr hjk N

/-! ### The limit at the pole -/

/-- A rational function regular at `z` is continuous at `z`: its values tend to its value. -/
theorem tendsto_eval_of_mem_regAt {z : ℂ} {g : RatFunc ℚ} (hg : g ∈ regAt z) :
    Tendsto (fun q : ℂ ↦ RatFunc.eval (algebraMap ℚ ℂ) q g) (𝓝 z) (𝓝 (ratEval z g)) :=
  ContinuousAt.div (Polynomial.continuous_eval₂ _ _).continuousAt
    (Polynomial.continuous_eval₂ _ _).continuousAt hg

/-- A non-zero polynomial does not vanish on a punctured neighbourhood of any point. -/
theorem eventually_eval₂_ne_zero {p : ℚ[X]} (hp : p ≠ 0) (z : ℂ) :
    ∀ᶠ q in 𝓝[≠] z, Polynomial.eval₂ (algebraMap ℚ ℂ) q p ≠ 0 := by
  classical
  have hP : p.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hp
  have hs : ((↑((p.map (algebraMap ℚ ℂ)).roots.toFinset.erase z) : Set ℂ)ᶜ) ∈ 𝓝 z :=
    (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds
      (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hs, self_mem_nhdsWithin] with q hq hqz h0
  apply hq
  rw [Finset.mem_coe, Finset.mem_erase, Multiset.mem_toFinset, Polynomial.mem_roots hP,
    Polynomial.IsRoot.def, Polynomial.eval_map]
  exact ⟨hqz, h0⟩

/-- **The limit at a pole of bounded order.** If `(1 - q^r)^n R` is regular at `z`, then
`(1 - q^r)^n R(q)` tends to its value `polarLead z r n R` as `q → z`, `q ≠ z`. -/
theorem tendsto_one_sub_pow_mul_eval {z : ℂ} {r n : ℕ} {R : RatFunc ℚ}
    (h : R ∈ polarAt z r n) :
    Tendsto (fun q : ℂ ↦ (1 - q ^ r) ^ n * RatFunc.eval (algebraMap ℚ ℂ) q R) (𝓝[≠] z)
      (𝓝 (polarLead z r n R)) := by
  refine ((tendsto_eval_of_mem_regAt (mem_polarAt_iff.mp h)).mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_eval₂_ne_zero R.denom_ne_zero z] with q hq
  have hε : (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ n ∈ regAt q :=
    Subring.pow_mem _ (one_sub_X_pow_mem_regAt q r) n
  have hv : RatFunc.eval (algebraMap ℚ ℂ) q ((1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ n) =
      (1 - q ^ r) ^ n :=
    (ratEval_pow (one_sub_X_pow_mem_regAt q r) n).trans (by rw [ratEval_one_sub_X_pow])
  rw [RatFunc.eval_mul (algebraMap ℚ ℂ) q hε hq, hv]

/-- **The limit in statement C30.** For a primitive `r`-th root of unity `ζ` (`0 < r`),
`j + k ≥ 2r - 1` and every rational function `R` whose expansion at `q = 0` is `R_{j,k}`:
`(1 - q^r)^(2(j+k)+3-4r) R(q)` tends, as `q → ζ`, to the value at `ζ` of the regular function
`(1 - q^r)^(2(j+k)+3-4r) R`. -/
theorem tendsto_slice_htFreeEnergy_lead {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    (hr : 0 < r) {j k : ℕ} (hjk : 2 * r - 1 ≤ j + k) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    Tendsto (fun q : ℂ ↦ (1 - q ^ r) ^ (2 * (j + k) + 3 - 4 * r) *
      RatFunc.eval (algebraMap ℚ ℂ) q R) (𝓝[≠] ζ)
      (𝓝 (ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (2 * (j + k) + 3 - 4 * r) * R))) := by
  obtain ⟨l, hl⟩ : ∃ l, j + k = 2 * r - 1 + l := ⟨j + k - (2 * r - 1), by omega⟩
  have h := slice_htFreeEnergy_poleCap hζ hr hl R hR
  rw [show 2 * l + 1 = 2 * (j + k) + 3 - 4 * r by omega] at h
  exact tendsto_one_sub_pow_mul_eval (mem_polarAt_iff.mpr h)

end Ising3D
