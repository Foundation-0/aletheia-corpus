import Ising.Shared.Foundations.CollectedResults
import Ising.PaperI.Anisotropic.Functions.Taylor

/-!
# The anisotropic theorem for the germs as functions

This file proves `aniso:main` of `manuscript/ising_obstructions_combined.tex` (l.175-184) for
the four thermodynamic germs `𝓕, 𝒫, 𝒢, 𝒵` of the equal-transverse family regarded as
holomorphic functions on the polydisc `|q|, |u| < 121/10000`, with the mixed jets
`(u∂_u)^a ∂_q^b` taken analytically.

* `combR_aniso_taylor`: on the polydisc the four functions are the sums of the formal series
  `F`, `F + h₀`, `exp F` and `comb_anisoPartition`. The triple series of `f` converges
  absolutely there (`combD_summable_norm_htFreeEnergy`) and is regrouped along
  `(m₀, m₁ + m₂)`; the elementary part uses `log(1 - z) = -Σ zⁿ/n`; the exponentials use the
  absolute convergence of `Σ_k φ^k / k!` (`CombRAnisoFunTaylor`, `CombRAnisoFunExp`).
* `combR_SatisfiesADE₂_of_ADE2On`: an algebraic partial differential equation in the mixed jets
  satisfied on a polydisc by the sum of a convergent double series is satisfied by the formal
  series. Termwise differentiation in `q` and in `u` shows that every analytic jet
  `(u∂_u)^a ∂_q^b G` is the sum of the formal jet `mixedJet S a b`, so the evaluated polynomial
  is the sum of the formal polynomial in the formal jets, whose coefficients vanish by
  uniqueness of the coefficients of a convergent double series (`CombRAnisoFunBridge`).
* `combR_aniso_function_no_ADE`: combining both with the formal theorems
  `equalTransverse_no_ADE`, `equalTransverse_add_elementary_no_ADE`,
  `exp_equalTransverse_no_ADE` and `comb_anisoPartition_no_ADE`, none of the four functions
  satisfies such an equation on any polydisc of radius `0 < r ≤ 121/10000`.
-/

open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

/-- The reduced pressure `𝓕(q, u) = f(q, u, u)` of `eq:anisotropic-definitions` as a function,
the sum of the coefficientwise series. -/
def combR_anisoF (x : ℂ × ℂ) : ℂ :=
  ∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) *
    (x.1 ^ m 0 * x.2 ^ (m 1 + m 2))

/-- The pressure `𝒫 = log 2 - ½ log(1 - q) - log(1 - u) + 𝓕` (principal logarithms). -/
def combR_anisoP (x : ℂ × ℂ) : ℂ :=
  (Real.log 2 : ℂ) - (1 / 2) * Complex.log (1 - x.1) - Complex.log (1 - x.2) + combR_anisoF x

/-- The normalised partition function per site `𝒢 = e^𝓕`. -/
def combR_anisoG (x : ℂ × ℂ) : ℂ := Complex.exp (combR_anisoF x)

/-- The partition function per site `𝒵 = e^𝒫 = 2𝒢/((1 - q)^{1/2}(1 - u))`. -/
def combR_anisoZ (x : ℂ × ℂ) : ℂ := Complex.exp (combR_anisoP x)

/-- The partial derivative `∂_q` in the first variable. -/
def combR_derivQ (G : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ := deriv (fun q ↦ G (q, x.2)) x.1

/-- The mixed jet `(u∂_u)^a ∂_q^b G` of a function of `(q, u)`. -/
def combR_jet (G : ℂ × ℂ → ℂ) (a b : ℕ) : ℂ × ℂ → ℂ :=
  lowTA_deltaU^[a] (combR_derivQ^[b] G)

/-- `G` satisfies an algebraic partial differential equation on the polydisc of radius `r`: a
nonzero polynomial with coefficients in `ℂ[q, u]` in the jets `(u∂_u)^a ∂_q^b G` vanishes at
every point of the polydisc. -/
def combR_ADE2On (G : ℂ × ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ P : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧ ∀ x ∈ lowTA_polydisc r,
    MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun ab ↦ combR_jet G ab.1 ab.2 x) P = 0

/-- **Taylor expansions** (`aniso:main`, l.175, analytic clause): on `|q|, |u| < 121/10000` the
four germs are the sums of the formal series `F`, `F + h₀`, `exp F` and `comb_anisoPartition`
whose formal non-relations are proved in the library. -/
theorem combR_aniso_taylor (x : ℂ × ℂ) (hx : x ∈ lowTA_polydisc (121 / 10000)) :
    HasSum (fun e : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff e
        (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse) * x.1 ^ e 0 * x.2 ^ e 1)
        (combR_anisoF x) ∧
      HasSum (fun e : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff e
        (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse + elementaryPart₂) *
          x.1 ^ e 0 * x.2 ^ e 1) (combR_anisoP x) ∧
      HasSum (fun e : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff e
        ((PowerSeries.exp ℂ).subst (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) *
          x.1 ^ e 0 * x.2 ^ e 1) (combR_anisoG x) ∧
      HasSum (fun e : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff e comb_anisoPartition *
          x.1 ^ e 0 * x.2 ^ e 1) (combR_anisoZ x) := by
  have hlt : (121 / 10000 : ℝ) < 1 := by norm_num
  have hF : ∀ y ∈ lowTA_polydisc (121 / 10000), HasSum (fun e : Fin 2 →₀ ℕ ↦
      MvPowerSeries.coeff e (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse) *
        y.1 ^ e 0 * y.2 ^ e 1) (combR_anisoF y) :=
    fun y hy ↦ combR_anisoFun_hasSum_equalTransverse y hy
  have hP : ∀ y ∈ lowTA_polydisc (121 / 10000), HasSum (fun e : Fin 2 →₀ ℕ ↦
      MvPowerSeries.coeff e (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse +
        elementaryPart₂) * y.1 ^ e 0 * y.2 ^ e 1) (combR_anisoP y) := by
    intro y hy
    have h := (hF y hy).add
      (combR_anisoFun_hasSum_elementary y (hy.1.trans hlt) (hy.2.trans hlt))
    convert h using 1
    · funext e
      rw [map_add]
      ring
    · rw [combR_anisoP]
      ring
  have hF0 : MvPowerSeries.constantCoeff
      (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse) = 0 := by
    rw [MvPowerSeries.constantCoeff_map, constantCoeff_equalTransverse, map_zero]
  have hL : ∀ i : Fin 2, MvPowerSeries.constantCoeff
      ((PowerSeries.log ℂ).subst (-(MvPowerSeries.X i : MvPowerSeries (Fin 2) ℂ))) = 0 :=
    fun i ↦ PowerSeries.constantCoeff_subst_eq_zero (by simp) _ PowerSeries.constantCoeff_log
  have hc0 : MvPowerSeries.constantCoeff
      (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse + elementaryPart₂ -
        MvPowerSeries.C (Real.log 2 : ℂ)) = 0 := by
    simp only [elementaryPart₂, map_sub, map_add, hF0, hL, MvPowerSeries.constantCoeff_C,
      MvPowerSeries.smul_eq_C_mul, map_mul]
    ring
  have hG := combR_anisoFun_DSOn_exp (combR_anisoFun_DSOn_of_hasSum hF) hF0
  have hP' : lowTA_DSOn (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse + elementaryPart₂ -
      MvPowerSeries.C (Real.log 2 : ℂ)) (fun y ↦ combR_anisoP y - (Real.log 2 : ℂ))
      (121 / 10000) := by
    refine combR_anisoFun_DSOn_of_hasSum fun y hy ↦ ?_
    have h := (hP y hy).sub (combR_anisoFun_hasSum_C (Real.log 2 : ℂ) y)
    convert h using 1
    funext e
    rw [map_sub]
    ring
  have hZ := ((combR_anisoFun_DSOn_exp hP' hc0) x hx).2.mul_left 2
  refine ⟨hF x hx, hP x hx, (hG x hx).2, ?_⟩
  convert hZ using 1
  · funext e
    rw [comb_anisoPartition, MvPowerSeries.coeff_C_mul]
    ring
  · have h2 : Complex.exp (Real.log 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    simp only [combR_anisoZ, Complex.exp_sub, h2]
    field_simp

/-- **The bridge needed for `aniso:main` as a statement about functions** (l.175): an algebraic
partial differential equation in the mixed jets `(u∂_u)^a ∂_q^b` satisfied on a polydisc by the
sum of a convergent two-variable series is satisfied by the formal series itself. (The
library's `lowTA_ADEu_of_ADEuOn` is the analogue for `u`-derivatives only.) -/
theorem combR_SatisfiesADE₂_of_ADE2On (G : ℂ × ℂ → ℂ) (S : MvPowerSeries (Fin 2) ℂ) {r : ℝ}
    (hr : 0 < r)
    (hS : ∀ x ∈ lowTA_polydisc r, HasSum (fun e : Fin 2 →₀ ℕ ↦
      MvPowerSeries.coeff e S * x.1 ^ e 0 * x.2 ^ e 1) (G x))
    (h : combR_ADE2On G r) : SatisfiesADE₂ S := by
  obtain ⟨P, hP, hzero⟩ := h
  exact combR_anisoFun_satisfiesADE₂ hr hS P hP hzero

/-- **Theorem `aniso:main` for the germs as functions** (l.175-184): for `h ∈ {𝓕, 𝒫, 𝒢, 𝒵}`
no nonzero polynomial with coefficients in `ℂ[q, u]` in the jets `(u∂_u)^a ∂_q^b h` vanishes on
any polydisc `|q|, |u| < r` with `0 < r ≤ 121/10000` (polynomial coefficients are equivalent to
coefficients in `ℂ(q, u)` after clearing denominators). -/
theorem combR_aniso_function_no_ADE {r : ℝ} (hr : 0 < r) (hr' : r ≤ 121 / 10000) :
    ¬ combR_ADE2On combR_anisoF r ∧ ¬ combR_ADE2On combR_anisoP r ∧
      ¬ combR_ADE2On combR_anisoG r ∧ ¬ combR_ADE2On combR_anisoZ r := by
  have key : ∀ (G : ℂ × ℂ → ℂ) (S : MvPowerSeries (Fin 2) ℂ),
      (∀ x ∈ lowTA_polydisc (121 / 10000), HasSum (fun e : Fin 2 →₀ ℕ ↦
        MvPowerSeries.coeff e S * x.1 ^ e 0 * x.2 ^ e 1) (G x)) →
      ¬ SatisfiesADE₂ S → ¬ combR_ADE2On G r :=
    fun G S hS hS' h ↦ hS' (combR_SatisfiesADE₂_of_ADE2On G S hr
      (fun x hx ↦ hS x ⟨hx.1.trans_le hr', hx.2.trans_le hr'⟩) h)
  exact ⟨key _ _ (fun x hx ↦ (combR_aniso_taylor x hx).1) equalTransverse_no_ADE,
    key _ _ (fun x hx ↦ (combR_aniso_taylor x hx).2.1) equalTransverse_add_elementary_no_ADE,
    key _ _ (fun x hx ↦ (combR_aniso_taylor x hx).2.2.1) exp_equalTransverse_no_ADE,
    key _ _ (fun x hx ↦ (combR_aniso_taylor x hx).2.2.2) comb_anisoPartition_no_ADE⟩

end

end Ising3D
