import Ising.Shared.Pressure.ZeroField.Endpoint
import Ising.Shared.Pressure.ZeroField.ExtraCycles
import Ising.Shared.Criticality.MeanField.Derivatives
import Ising.Shared.Criticality.InfraredBounds.ZeroMode

/-!
# Zero-field reductions, complements to stage Z1: (E6) and the torus form of (E4)

The parts of the upstream claim ZF-ENDPOINT-v3 that are not in `ZeroFieldEndpoint.lean`.

## The finite-volume density identity (E6)

For a finite region `Λ` (free boundary) with `N = |Λ|` sites, a real field `h` and `z = e^{-2h}`:

* `zeroFieldExtra_gasF Λ K z = N⁻¹ log Ξ_Λ(z)`, the finite gas function `F_{K,Λ}` (`Ξ_Λ` is the
  library's lattice-gas polynomial `latticeGasPoly`), and `zeroFieldExtra_mag Λ K h`, the
  magnetisation per site `m_Λ(K, h)`.
* `zeroFieldExtra_pressure_eq_gas`: `p_Λ(K, h) = K |E_Λ| / N + h + F_{K,Λ}(e^{-2h})`.
* `zeroFieldExtra_mag_hasDerivAt`: `m_Λ = ∂_h p_Λ`.
* `zeroFieldExtra_density_eq`: **(E6)** `ρ_Λ(z) := z F_{K,Λ}'(z) = (1 - m_Λ(K, h)) / 2`.
* `zeroFieldExtra_mag_zero`, `zeroFieldExtra_density_half`: at `h = 0` the spin flip gives
  `m_Λ = 0` and `ρ_Λ(1) = 1/2`.

## The thermal integration on tori (E4)

With `p_L(K) = L⁻³ log Z_L^{per}(K)` on the torus `(ℤ/L)³` and `c_L = ⟨σ₀ σ_{e₁}⟩_L`
(`p_L' = 3 c_L` is `zeroField_torus_hasDerivAt`):

* `zeroFieldExtra_torus_log_convexOn`: `log Z_L^{per}` is convex in `K`.
* `zeroFieldExtra_torus_deriv_bounds`: `0 ≤ p_L'(K) ≤ 3` for `K ≥ 0`.
* `zeroFieldExtra_deriv_tendsto_of_convex`: derivatives of pointwise convergent convex functions
  converge at every differentiability point of the limit (the ordered double limit of the
  source: first the volume, then the secant step).
* `zeroFieldExtra_torus_deriv_tendsto`: **`p_L'(K) → ψ'(K)`** along all tori at every `K` where
  `ψ` is differentiable; `zeroFieldExtra_torus_thermal_tendsto`,
  `zeroFieldExtra_torus_thermal_ae`: the limit is `U(K)` for such `K > 0`, hence for almost
  every `K > 0`.
* `zeroFieldExtra_torusU`, the thermal response defined through the tori (the limit of
  `p_L'`), and `zeroFieldExtra_torus_thermal_integral`: **`ψ(K) = log 2 + ∫₀ᴷ U_tor(s) ds`**;
  `zeroFieldExtra_torus_thermal` collects the torus form of (E4), and
  `zeroFieldExtra_torus_thermal_exists` states it in the wording of the source (a measurable
  response `U` with values in `[0, 3]`).
-/

open Filter Topology MeasureTheory
open scoped Polynomial

namespace Ising3D

noncomputable section

open Classical

/-! ### The finite-volume density identity (E6) -/

/-- The finite gas function `F_{K,Λ}(z) = |Λ|⁻¹ log Ξ_Λ(z)`. -/
def zeroFieldExtra_gasF (Λ : Finset Site) (K z : ℝ) : ℝ :=
  Real.log ((latticeGasPoly Λ K).eval z) / (Λ.card : ℝ)

/-- The finite-volume magnetisation per site `m_Λ(K, h) = |Λ|⁻¹ Σ_x ⟨σ_x⟩_{Λ,K,h}`. -/
def zeroFieldExtra_mag (Λ : Finset Site) (K h : ℝ) : ℝ :=
  (∑ x ∈ Λ, gibbs Λ (fun _ ↦ K) h (fun S ↦ spin S x)) / (Λ.card : ℝ)

/-- **(E6), gas change of variables**: `p_Λ(K, h) = K |E_Λ| / N + h + F_{K,Λ}(e^{-2h})`. -/
theorem zeroFieldExtra_pressure_eq_gas (Λ : Finset Site) (hΛ : Λ.Nonempty) (K h : ℝ) :
    Real.log (partitionFn Λ (fun _ ↦ K) h) / (Λ.card : ℝ) =
      K * ((bonds Λ).card : ℝ) / (Λ.card : ℝ) + h +
        zeroFieldExtra_gasF Λ K (Real.exp (-2 * h)) := by
  have hN : (0 : ℝ) < Λ.card := Nat.cast_pos.2 hΛ.card_pos
  have hΞ := eval_latticeGasPoly_pos Λ K (Real.exp (-2 * h)) (Real.exp_pos _).le
  rw [partitionFn_eq_latticeGasPoly, Real.log_mul (Real.exp_pos _).ne' hΞ.ne', Real.log_exp,
    zeroFieldExtra_gasF]
  field_simp

/-- **(E6), magnetisation**: `m_Λ(K, h) = ∂_h p_Λ(K, h)`. -/
theorem zeroFieldExtra_mag_hasDerivAt (Λ : Finset Site) (K h : ℝ) :
    HasDerivAt (fun h : ℝ ↦ Real.log (partitionFn Λ (fun _ ↦ K) h) / (Λ.card : ℝ))
      (zeroFieldExtra_mag Λ K h) h :=
  (magMF_hasDerivAt_log_partitionFn_field Λ K h).div_const _

/-- The finite gas function is differentiable on `z ≥ 0`, with
`F_{K,Λ}'(z) = Ξ_Λ'(z) / (N Ξ_Λ(z))`. -/
theorem zeroFieldExtra_gasF_hasDerivAt (Λ : Finset Site) (K : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt (zeroFieldExtra_gasF Λ K)
      ((Polynomial.derivative (latticeGasPoly Λ K)).eval z / (latticeGasPoly Λ K).eval z /
        (Λ.card : ℝ)) z :=
  (((latticeGasPoly Λ K).hasDerivAt z).log (eval_latticeGasPoly_pos Λ K z hz).ne').div_const _

/-- **(E6)** the finite-volume density identity: with `z = e^{-2h}`,
`ρ_Λ(z) := z F_{K,Λ}'(z) = (1 - m_Λ(K, h)) / 2`. -/
theorem zeroFieldExtra_density_eq (Λ : Finset Site) (hΛ : Λ.Nonempty) (K h : ℝ) :
    Real.exp (-2 * h) * deriv (zeroFieldExtra_gasF Λ K) (Real.exp (-2 * h)) =
      (1 - zeroFieldExtra_mag Λ K h) / 2 := by
  have hF := zeroFieldExtra_gasF_hasDerivAt Λ K (z := Real.exp (-2 * h)) (Real.exp_pos _).le
  have hexp : HasDerivAt (fun h : ℝ ↦ Real.exp (-2 * h)) (Real.exp (-2 * h) * (-2 * 1)) h :=
    ((hasDerivAt_id h).const_mul (-2)).exp
  have hcomp := hF.comp h hexp
  have hsum := ((hasDerivAt_const h (K * ((bonds Λ).card : ℝ) / (Λ.card : ℝ))).add
    (hasDerivAt_id h)).add hcomp
  have hm := zeroFieldExtra_mag_hasDerivAt Λ K h
  have heq : (fun h : ℝ ↦ Real.log (partitionFn Λ (fun _ ↦ K) h) / (Λ.card : ℝ)) =
      ((fun _ : ℝ ↦ K * ((bonds Λ).card : ℝ) / (Λ.card : ℝ)) + id) +
        (zeroFieldExtra_gasF Λ K ∘ fun h : ℝ ↦ Real.exp (-2 * h)) :=
    funext fun h' ↦ zeroFieldExtra_pressure_eq_gas Λ hΛ K h'
  rw [heq] at hm
  have hu := hm.unique hsum
  rw [hF.deriv, hu]
  ring

/-- At zero field the magnetisation of a finite region vanishes (global spin flip). -/
theorem zeroFieldExtra_mag_zero (Λ : Finset Site) (K : ℝ) : zeroFieldExtra_mag Λ K 0 = 0 := by
  have h : ∀ x ∈ Λ, gibbs Λ (fun _ ↦ K) 0 (fun S ↦ spin S x) = 0 := by
    intro x hx
    have hflip : ∑ S ∈ Λ.powerset, spin S x * boltzmann Λ (fun _ ↦ K) 0 S =
        -∑ S ∈ Λ.powerset, spin S x * boltzmann Λ (fun _ ↦ K) 0 S := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' (fun S ↦ Λ \ S) (fun S ↦ Λ \ S) ?_ ?_ ?_ ?_ ?_
      · intro S _
        exact Finset.mem_powerset.2 Finset.sdiff_subset
      · intro S _
        exact Finset.mem_powerset.2 Finset.sdiff_subset
      · intro S hS
        exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)
      · intro S hS
        exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)
      · intro S _
        have hs : spin (Λ \ S) x = -spin S x := by
          by_cases hT : x ∈ S <;> simp [spin, hx, hT]
        rw [zeroField_boltzmann_sdiff, hs]
        ring
    have h0 : ∑ S ∈ Λ.powerset, spin S x * boltzmann Λ (fun _ ↦ K) 0 S = 0 := by linarith
    rw [gibbs, h0, zero_div]
  rw [zeroFieldExtra_mag, Finset.sum_congr rfl h, Finset.sum_const_zero, zero_div]

/-- **(E6) at zero field**: `ρ_Λ(1) = 1/2` in every finite volume. -/
theorem zeroFieldExtra_density_half (Λ : Finset Site) (hΛ : Λ.Nonempty) (K : ℝ) :
    1 * deriv (zeroFieldExtra_gasF Λ K) 1 = 1 / 2 := by
  have h := zeroFieldExtra_density_eq Λ hΛ K 0
  rw [zeroFieldExtra_mag_zero, mul_zero, Real.exp_zero] at h
  rw [h]
  norm_num

/-! ### Convexity of the torus pressure and bounds on its derivative -/

/-- The logarithm of the torus partition function is convex in the coupling (Hölder). -/
theorem zeroFieldExtra_torus_log_convexOn (L : ℕ) [NeZero L] :
    ConvexOn ℝ Set.univ (fun K : ℝ ↦ Real.log (zeroField_torusZ L K)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    simp [this]
  rcases hb.eq_or_lt with rfl | hb'
  · have : a = 1 := by linarith
    simp [this]
  have h := zeroField_log_sum_exp_le (Finset.univ : Finset (InfraSite L)).powerset
    ⟨∅, Finset.empty_mem_powerset _⟩ (fun S ↦ ∑ e ∈ infraEdges L, x * pairSpin S e)
    (fun S ↦ ∑ e ∈ infraEdges L, y * pairSpin S e) ha' hb' hab
  have hmix : zeroField_torusZ L (a * x + b * y) =
      ∑ S ∈ (Finset.univ : Finset (InfraSite L)).powerset,
        Real.exp (a * ∑ e ∈ infraEdges L, x * pairSpin S e +
          b * ∑ e ∈ infraEdges L, y * pairSpin S e) := by
    unfold zeroField_torusZ
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hmix]
  exact h

/-- The torus pressure `p_L(K) = L⁻³ log Z_L^{per}(K)` is convex in the coupling. -/
theorem zeroFieldExtra_torus_pressure_convexOn (L : ℕ) [NeZero L] :
    ConvexOn ℝ Set.univ (fun K : ℝ ↦ Real.log (zeroField_torusZ L K) / (L : ℝ) ^ 3) := by
  have h := (zeroFieldExtra_torus_log_convexOn L).smul
    (c := ((L : ℝ) ^ 3)⁻¹) (inv_nonneg.2 (by positivity))
  convert h using 1
  funext K
  simp [div_eq_inv_mul]

/-- **Bounds on the torus energy density**: `0 ≤ p_L'(K) = 3 ⟨σ₀ σ_{e₁}⟩_L ≤ 3` for `K ≥ 0`
(Griffiths' first inequality on the torus). -/
theorem zeroFieldExtra_torus_deriv_bounds (L : ℕ) [NeZero L] (hL : 2 ≤ L) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ 3 * infraGibbs L K (fun S ↦ pairSpin S s(0, infraUnit L 0)) ∧
      3 * infraGibbs L K (fun S ↦ pairSpin S s(0, infraUnit L 0)) ≤ 3 := by
  have h1 := infraGibbs_pair_nonneg L hL hK 0 (infraUnit L 0)
  have h2 := infraGibbs_pair_le_one L K 0 (infraUnit L 0)
  have e : (fun S : Finset (InfraSite L) ↦ pairSpin S s(0, infraUnit L 0)) =
      fun S ↦ spin S 0 * spin S (infraUnit L 0) := rfl
  rw [e]
  constructor <;> linarith

/-! ### Convergence of the derivatives of convex functions -/

/-- **Derivatives of convex functions converge at differentiability points of the limit.** If
the convex functions `f n` converge pointwise to `g`, `f n` has derivative `a n` at `x` for all
large `n`, and `g` has derivative `g'` at `x`, then `a n → g'`. (Convexity bounds `a n` between
the secant slopes of `f n` on both sides of `x`; first `n → ∞` at a fixed step, then the step
tends to zero.) -/
theorem zeroFieldExtra_deriv_tendsto_of_convex {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a : ℕ → ℝ}
    {x g' : ℝ} (hconv : ∀ n, ConvexOn ℝ Set.univ (f n))
    (hder : ∀ᶠ n in atTop, HasDerivAt (f n) (a n) x)
    (hlim : ∀ y, Tendsto (fun n ↦ f n y) atTop (𝓝 (g y))) (hg : HasDerivAt g g' x) :
    Tendsto a atTop (𝓝 g') := by
  have hs := hasDerivAt_iff_tendsto_slope.1 hg
  have hslope : ∀ y, Tendsto (fun n ↦ slope (f n) x y) atTop (𝓝 (slope g x y)) := by
    intro y
    simp only [slope_def_field]
    exact ((hlim y).sub (hlim x)).div_const _
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hl : Tendsto (slope g x) (𝓝[<] x) (𝓝 g') :=
      hs.mono_left (nhdsWithin_mono _ fun y hy ↦ ne_of_lt hy)
    obtain ⟨y, hy1, hy2⟩ := ((hl.eventually (lt_mem_nhds hb)).and self_mem_nhdsWithin).exists
    filter_upwards [(hslope y).eventually (lt_mem_nhds hy1), hder] with n hn hd
    have h1 := (hconv n).slope_le_of_hasDerivAt (Set.mem_univ y) (Set.mem_univ x) hy2 hd
    rw [slope_comm] at h1
    exact lt_of_lt_of_le hn h1
  · have hr : Tendsto (slope g x) (𝓝[>] x) (𝓝 g') :=
      hs.mono_left (nhdsWithin_mono _ fun y hy ↦ ne_of_gt hy)
    obtain ⟨y, hy1, hy2⟩ := ((hr.eventually (gt_mem_nhds hb)).and self_mem_nhdsWithin).exists
    filter_upwards [(hslope y).eventually (gt_mem_nhds hy1), hder] with n hn hd
    have h1 := (hconv n).le_slope_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ y) hy2 hd
    exact lt_of_le_of_lt h1 hn

/-! ### The thermal integration on tori (E4) -/

/-- **(E4 on tori, derivative convergence)** at every `K` where the pressure `ψ` is
differentiable, the torus energy densities `p_L'(K) = 3 ⟨σ₀ σ_{e₁}⟩_L` converge to `ψ'(K)`
along all tori `(ℤ/(L+1))³`, `L → ∞`. -/
theorem zeroFieldExtra_torus_deriv_tendsto {K : ℝ} (hd : DifferentiableAt ℝ isoPressure K) :
    Tendsto (fun L : ℕ ↦
        3 * infraGibbs (L + 1) K (fun S ↦ pairSpin S s(0, infraUnit (L + 1) 0)))
      atTop (𝓝 (deriv isoPressure K)) := by
  refine zeroFieldExtra_deriv_tendsto_of_convex
    (f := fun L K ↦ Real.log (zeroField_torusZ (L + 1) K) / ((L + 1 : ℕ) : ℝ) ^ 3)
    (g := isoPressure) (x := K) (fun L ↦ zeroFieldExtra_torus_pressure_convexOn (L + 1)) ?_
    (fun y ↦ zeroFieldExtra_torus_pressure_tendsto y) hd.hasDerivAt
  filter_upwards [eventually_ge_atTop 2] with L hL
  exact zeroField_torus_hasDerivAt (L + 1) (by omega) K

/-- **(E4 on tori)** at every `K > 0` where `ψ` is differentiable, the torus energy densities
converge to the thermal response `U(K) = ψ'(K)`. -/
theorem zeroFieldExtra_torus_thermal_tendsto {K : ℝ} (hK : 0 < K)
    (hd : DifferentiableAt ℝ isoPressure K) :
    Tendsto (fun L : ℕ ↦
        3 * infraGibbs (L + 1) K (fun S ↦ pairSpin S s(0, infraUnit (L + 1) 0)))
      atTop (𝓝 (zeroField_U K)) := by
  rw [← zeroField_deriv_eq_U.1 K hK hd]
  exact zeroFieldExtra_torus_deriv_tendsto hd

/-- **(E4 on tori, almost everywhere)** for almost every `K > 0` the torus energy densities
converge to `U(K)`. -/
theorem zeroFieldExtra_torus_thermal_ae :
    ∀ᵐ K ∂volume, 0 < K → Tendsto (fun L : ℕ ↦
        3 * infraGibbs (L + 1) K (fun S ↦ pairSpin S s(0, infraUnit (L + 1) 0)))
      atTop (𝓝 (zeroField_U K)) := by
  filter_upwards [zeroField_deriv_eq_U.2] with K h hK
  exact zeroFieldExtra_torus_thermal_tendsto hK (h hK).differentiableAt

/-- The thermal response defined through the periodic tori: the limit of the torus energy
densities `p_L'(K) = 3 ⟨σ₀ σ_{e₁}⟩_L` along all tori (the limit exists at every
differentiability point of `ψ`, in particular for almost every `K`). -/
def zeroFieldExtra_torusU (K : ℝ) : ℝ :=
  limUnder atTop fun L : ℕ ↦
    3 * infraGibbs (L + 1) K (fun S ↦ pairSpin S s(0, infraUnit (L + 1) 0))

/-- At every differentiability point of `ψ` the torus thermal response is `ψ'`. -/
theorem zeroFieldExtra_torusU_eq_deriv {K : ℝ} (hd : DifferentiableAt ℝ isoPressure K) :
    zeroFieldExtra_torusU K = deriv isoPressure K :=
  (zeroFieldExtra_torus_deriv_tendsto hd).limUnder_eq

/-- For almost every `K > 0` the torus thermal response is `ψ'(K) = U(K)`, and it lies in
`[0, 3]`. -/
theorem zeroFieldExtra_torusU_ae :
    ∀ᵐ K ∂volume, 0 < K → HasDerivAt isoPressure (zeroFieldExtra_torusU K) K ∧
      zeroFieldExtra_torusU K = zeroField_U K ∧
      0 ≤ zeroFieldExtra_torusU K ∧ zeroFieldExtra_torusU K ≤ 3 := by
  filter_upwards [zeroField_deriv_eq_U.2] with K h hK
  have hU : zeroFieldExtra_torusU K = zeroField_U K :=
    (zeroFieldExtra_torus_thermal_tendsto hK (h hK).differentiableAt).limUnder_eq
  have hb := zeroField_U_bounds_mono.1 K hK.le
  rw [hU]
  exact ⟨h hK, rfl, hb.1, hb.2⟩

/-- **(E4 on tori, integral form)** `ψ(K) = log 2 + ∫₀ᴷ U_tor(s) ds` for every `K ≥ 0`, with
`U_tor` the limit of the torus energy densities. -/
theorem zeroFieldExtra_torus_thermal_integral {K : ℝ} (hK : 0 ≤ K) :
    isoPressure K = Real.log 2 + ∫ s in (0 : ℝ)..K, zeroFieldExtra_torusU s := by
  have h : ∫ s in (0 : ℝ)..K, zeroFieldExtra_torusU s = ∫ s in (0 : ℝ)..K, zeroField_U s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [zeroFieldExtra_torusU_ae] with s hs hmem
    rw [Set.uIoc_of_le hK] at hmem
    exact (hs hmem.1).2.1
  rw [zeroField_thermal_integral hK, h]

/-- **(E4), torus form.** For the periodic tori `(ℤ/(L+1))³` with pressure
`p_L(K) = L⁻³ log Z_L^{per}(K)`:

1. `p_L'(K) = 3 ⟨σ₀ σ_{e₁}⟩_L` for every side `≥ 3` and every `K`;
2. at every `K` where `ψ` is differentiable, `p_L'(K) → ψ'(K)` as `L → ∞`;
3. for almost every `K > 0`, `ψ'(K)` exists, equals the torus thermal response
   `U_tor(K) = lim_L p_L'(K)`, and `0 ≤ U_tor(K) ≤ 3`;
4. `ψ(K) = log 2 + ∫₀ᴷ U_tor(s) ds` for every `K ≥ 0`. -/
theorem zeroFieldExtra_torus_thermal :
    (∀ (L : ℕ) (K : ℝ), 2 ≤ L →
        HasDerivAt (fun K ↦ Real.log (zeroField_torusZ (L + 1) K) / ((L + 1 : ℕ) : ℝ) ^ 3)
          (3 * infraGibbs (L + 1) K (fun S ↦ pairSpin S s(0, infraUnit (L + 1) 0))) K) ∧
      (∀ K : ℝ, DifferentiableAt ℝ isoPressure K →
        Tendsto (fun L : ℕ ↦
            3 * infraGibbs (L + 1) K (fun S ↦ pairSpin S s(0, infraUnit (L + 1) 0)))
          atTop (𝓝 (deriv isoPressure K))) ∧
      (∀ᵐ K ∂volume, 0 < K → HasDerivAt isoPressure (zeroFieldExtra_torusU K) K ∧
        zeroFieldExtra_torusU K = zeroField_U K ∧
        0 ≤ zeroFieldExtra_torusU K ∧ zeroFieldExtra_torusU K ≤ 3) ∧
      ∀ K : ℝ, 0 ≤ K →
        isoPressure K = Real.log 2 + ∫ s in (0 : ℝ)..K, zeroFieldExtra_torusU s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L K hL
    have hL3 : 3 ≤ L + 1 := by omega
    exact zeroField_torus_hasDerivAt (L + 1) hL3 K
  · intro K hd
    exact zeroFieldExtra_torus_deriv_tendsto hd
  · exact zeroFieldExtra_torusU_ae
  · intro K hK
    exact zeroFieldExtra_torus_thermal_integral hK

/-- **(E4), torus form, in the wording of the source.** There is a measurable thermal response
`U` with `0 ≤ U ≤ 3` such that `ψ(K) = log 2 + ∫₀ᴷ U(s) ds` for every `K ≥ 0`, `U = ψ'` almost
everywhere on `K > 0`, and at every point `K > 0` where `ψ` is differentiable `ψ'(K) = U(K)` and
the torus energy densities `p_L'(K) = 3 ⟨σ₀ σ_{e₁}⟩_L` converge to `U(K)`. (Witness: the energy
density of the free infinite-volume state, `zeroField_U`, extended by its value at `0`.) -/
theorem zeroFieldExtra_torus_thermal_exists :
    ∃ U : ℝ → ℝ, Measurable U ∧ (∀ s, 0 ≤ U s ∧ U s ≤ 3) ∧
      (∀ K : ℝ, 0 ≤ K → isoPressure K = Real.log 2 + ∫ s in (0 : ℝ)..K, U s) ∧
      (∀ᵐ K ∂volume, 0 < K → HasDerivAt isoPressure (U K) K) ∧
      ∀ K : ℝ, 0 < K → DifferentiableAt ℝ isoPressure K →
        deriv isoPressure K = U K ∧
          Tendsto (fun L : ℕ ↦
              3 * infraGibbs (L + 1) K (fun S ↦ pairSpin S s(0, infraUnit (L + 1) 0)))
            atTop (𝓝 (U K)) := by
  have hmono : Monotone fun s : ℝ ↦ zeroField_U (max s 0) := fun a b hab ↦
    zeroField_U_bounds_mono.2 (Set.mem_Ici.2 (le_max_right _ _))
      (Set.mem_Ici.2 (le_max_right _ _)) (max_le_max_right 0 hab)
  refine ⟨fun s ↦ zeroField_U (max s 0), hmono.measurable,
    fun s ↦ zeroField_U_bounds_mono.1 _ (le_max_right _ _), ?_, ?_, ?_⟩
  · intro K hK
    have h : ∫ s in (0 : ℝ)..K, zeroField_U (max s 0) = ∫ s in (0 : ℝ)..K, zeroField_U s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hK] at hs
      simp only [max_eq_left hs.1]
    rw [zeroField_thermal_integral hK, h]
  · filter_upwards [zeroField_deriv_eq_U.2] with K h hK
    simpa only [max_eq_left hK.le] using h hK
  · intro K hK hd
    simp only [max_eq_left hK.le]
    exact ⟨zeroField_deriv_eq_U.1 K hK hd, zeroFieldExtra_torus_thermal_tendsto hK hd⟩

end

end Ising3D
