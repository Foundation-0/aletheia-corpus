import Ising.PaperII.Moments.Asymptotics.Karamata
import Ising.PaperII.Moments.Asymptotics.Density
import Ising.PaperII.Moments.Asymptotics.Spontaneous

/-!
# Stage ExAC: entry points (Karamata's theorem, monotone density, moment asymptotics)

Leaf file of stage ExAC of the formalisation of `cubic_ising_onsager.tex`. The stage is generic
real analysis: no Ising object occurs, and every statement is about an arbitrary real sequence.
In the paper's application the sequence is `M_n(K)` (nonnegative, nonincreasing, `M_0 = 1`),
`x = sech² h`, `S_K(x) = ∑_{n ≥ 0} M_n(K) x^n`, and `mag h = m(K, h) = tanh h * S_K(sech² h)`.

Inventory entries served (generic parts):

* J60, (field:spontaneous), l. 754-757, second equality: `exAC_J60_spontaneous`.
* J114, l. 3987, Tauberian part:
  `exAC_J114_abel_limit` (`√(1 - x) S(x) → m_*`),
  `exAC_J114_karamata` (Karamata's power-series Tauberian theorem),
  `exAC_J114_monotone_density` (monotone density theorem),
  `exAC_J114_positive` (`m_* > 0`: `M_n ~ m_* / √(π n)`),
  `exAC_J114_partial_lower` (`S(1 - 1/n) ≥ (n + 1) (1 - 1/n)^n M_n`),
  `exAC_J114_zero` (`m_* = 0`: `√n M_n → 0`, by the paper's elementary argument).
* J115, l. 3987-3991, conditional critical-isotherm remark: `exAC_J115_critical_isotherm`
  (equivalence form), `exAC_J115_critical_isotherm_limit` (limit form, `C = 0` allowed),
  `exAC_J115_general_index` (general index `ρ > 0`).
-/

set_option autoImplicit false

namespace Ising3D

open Filter Topology Set

/-- **J60**, second equality of (field:spontaneous), `cubic_ising_onsager.tex`, l. 754-757:
`lim_{h ↓ 0} m(K, h) = lim_{n → ∞} √(π n) M_n(K)`, in generic form. Let `M` be nonnegative and
nonincreasing with `M 0 = 1`, and let `mag` satisfy (field:magnetization),
`mag h = tanh h (1 + ∑_{n ≥ 1} M n x^n)` with `x = sech² h`, for `h > 0`. If `mag h → m` as
`h ↓ 0`, then `√(π n) M n → m`. Every real `m` is allowed, in particular `m = 0`. -/
theorem exAC_J60_spontaneous (M : ℕ → ℝ) (mag : ℝ → ℝ) (m : ℝ)
    (hM0 : ∀ n, 0 ≤ M n) (hM : Antitone M) (h0 : M 0 = 1)
    (hmag : ∀ h : ℝ, 0 < h → mag h =
      Real.tanh h * (1 + ∑' n : ℕ, M (n + 1) * (1 / Real.cosh h ^ 2) ^ (n + 1)))
    (hlim : Tendsto mag (𝓝[>] 0) (𝓝 m)) :
    Tendsto (fun n : ℕ => √(Real.pi * n) * M n) atTop (𝓝 m) :=
  exAC_spontaneous_moment_limit_one_add M mag m hM0 hM h0 hmag hlim

/-- **J114** (`cubic_ising_onsager.tex`, l. 3987): "let `S_K(x) = ∑_{n ≥ 0} M_n(K) x^n`; then
`√(1 - x) S_K(x) → m_*(K)` as `x ↑ 1`, because `tanh h = √(1 - x)` on `h > 0`". Generic form:
if `mag h = tanh h * ∑_{n ≥ 0} M n (sech² h)^n` for `h > 0` and `mag h → m` as `h ↓ 0`, then
`√(1 - x) ∑_{n ≥ 0} M n x^n → m` as `x → 1⁻`. -/
theorem exAC_J114_abel_limit (M : ℕ → ℝ) (mag : ℝ → ℝ) (m : ℝ)
    (hmag : ∀ h : ℝ, 0 < h →
      mag h = Real.tanh h * ∑' n : ℕ, M n * (1 / Real.cosh h ^ 2) ^ n)
    (hlim : Tendsto mag (𝓝[>] 0) (𝓝 m)) :
    Tendsto (fun x : ℝ => √(1 - x) * ∑' n : ℕ, M n * x ^ n) (𝓝[<] 1) (𝓝 m) := by
  refine exAC_abel_of_field (fun x => ∑' n : ℕ, M n * x ^ n) m (hlim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact hmag h hh

/-- **J114** (`cubic_ising_onsager.tex`, l. 3987): Karamata's power-series Tauberian theorem
(Bingham-Goldie-Teugels, Sec. 1.7). For `a n ≥ 0`, `ρ > 0` and `f(x) = ∑ a n x^n` on `(0, 1)`:
if `(1 - x)^ρ f(x) → C` as `x → 1⁻`, then `n^(-ρ) ∑_{k ≤ n} a k → C / Γ(1 + ρ)`. -/
theorem exAC_J114_karamata (a : ℕ → ℝ) (f : ℝ → ℝ) (ρ C : ℝ) (ha : ∀ n, 0 ≤ a n)
    (hρ : 0 < ρ) (hf : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun n : ℕ => a n * x ^ n) (f x))
    (hlim : Tendsto (fun x => (1 - x) ^ ρ * f x) (𝓝[<] 1) (𝓝 C)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-ρ) * ∑ k ∈ Finset.range (n + 1), a k) atTop
      (𝓝 (C / Real.Gamma (1 + ρ))) :=
  exAC_karamata a f ρ C ha hρ hf hlim

/-- **J114** (`cubic_ising_onsager.tex`, l. 3987): the monotone density theorem
(Bingham-Goldie-Teugels, Sec. 1.7). If `a` is nonincreasing and
`n^(-ρ) ∑_{k ≤ n} a k → L`, then `n^(1 - ρ) a n → ρ L`. -/
theorem exAC_J114_monotone_density (a : ℕ → ℝ) (ρ L : ℝ) (ha : Antitone a)
    (hU : Tendsto (fun n : ℕ => (n : ℝ) ^ (-ρ) * ∑ k ∈ Finset.range (n + 1), a k) atTop
      (𝓝 L)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - ρ) * a n) atTop (𝓝 (ρ * L)) :=
  exAC_monotone_density a ρ L ha hU

/-- **J114** (`cubic_ising_onsager.tex`, l. 3987): "if `m_* > 0`, Karamata's power-series
Tauberian theorem and the monotone density theorem give `M_n ~ m_* / √(π n)`". Generic form:
`M` nonnegative and nonincreasing, `√(1 - x) ∑ M n x^n → m` as `x → 1⁻` and `m > 0`. -/
theorem exAC_J114_positive (M : ℕ → ℝ) (m : ℝ) (hM0 : ∀ n, 0 ≤ M n) (hM : Antitone M)
    (hm : 0 < m)
    (hlim : Tendsto (fun x : ℝ => √(1 - x) * ∑' n : ℕ, M n * x ^ n) (𝓝[<] 1) (𝓝 m)) :
    Asymptotics.IsEquivalent atTop M (fun n : ℕ => m / √(Real.pi * n)) :=
  exAC_moment_equiv M m hM0 hM hm.ne' hlim

/-- **J114** (`cubic_ising_onsager.tex`, l. 3987): "the terms through degree `n` give
`S_K(1 - 1/n) ≥ (n + 1) (1 - 1/n)^n M_n` for `n ≥ 2`". Generic form, for a nonnegative
nonincreasing sequence; the inequality also holds at `n = 1` (where `1 - 1/n = 0`), so it is
stated for `n ≥ 1`. -/
theorem exAC_J114_partial_lower (M : ℕ → ℝ) (hM0 : ∀ n, 0 ≤ M n) (hM : Antitone M) (n : ℕ)
    (hn : 1 ≤ n) :
    ((n : ℝ) + 1) * (1 - 1 / (n : ℝ)) ^ n * M n ≤ ∑' k : ℕ, M k * (1 - 1 / (n : ℝ)) ^ k := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : (1 : ℝ) / n ≤ 1 := by
    rw [div_le_one hn0]
    exact hn1
  have h2 : (0 : ℝ) < 1 / n := by positivity
  have hx0 : (0 : ℝ) ≤ 1 - 1 / n := by linarith
  have hx1 : (1 : ℝ) - 1 / n < 1 := by linarith
  exact exAC_partial_lower M _ _ n hM0 hM hx0 hx1.le
    (exAC_summable_antitone M hM0 hM _ hx0 hx1).hasSum

/-- **J114** (`cubic_ising_onsager.tex`, l. 3987): "if `m_* = 0`, then `S_K(1 - 1/n) = o(√n)`
... this proves `√n M_n → 0` as well". Generic form, proved by the paper's elementary argument
(no Tauberian theorem): `M` nonnegative and nonincreasing and `√(1 - x) ∑ M n x^n → 0` as
`x → 1⁻` give `√n M n → 0`. -/
theorem exAC_J114_zero (M : ℕ → ℝ) (hM0 : ∀ n, 0 ≤ M n) (hM : Antitone M)
    (hlim : Tendsto (fun x : ℝ => √(1 - x) * ∑' n : ℕ, M n * x ^ n) (𝓝[<] 1) (𝓝 0)) :
    Tendsto (fun n : ℕ => √(n : ℝ) * M n) atTop (𝓝 0) :=
  exAC_sqrt_mul_tendsto_zero_elementary M hM0 hM hlim

/-- **J115**, the conditional critical-isotherm remark (`cubic_ising_onsager.tex`,
l. 3987-3991): "a critical-isotherm law `m(K_c, h) ~ C h^(1/δ)` with `δ > 1` ... would
similarly imply `M_n(K_c) ~ C / Γ((1 - 1/δ)/2) * n^(-(1 + 1/δ)/2)`". Generic form: `M`
nonnegative and nonincreasing, `mag h = tanh h * ∑_{n ≥ 0} M n (sech² h)^n` for `h > 0`,
`δ > 1`, `C ≠ 0`, and `mag h ~ C h^(1/δ)` as `h ↓ 0`. -/
theorem exAC_J115_critical_isotherm (M : ℕ → ℝ) (mag : ℝ → ℝ) (C δ : ℝ)
    (hM0 : ∀ n, 0 ≤ M n) (hM : Antitone M) (hδ : 1 < δ) (hC : C ≠ 0)
    (hmag : ∀ h : ℝ, 0 < h →
      mag h = Real.tanh h * ∑' n : ℕ, M n * (1 / Real.cosh h ^ 2) ^ n)
    (hlim : Asymptotics.IsEquivalent (𝓝[>] 0) mag (fun h : ℝ => C * h ^ (1 / δ))) :
    Asymptotics.IsEquivalent atTop M
      (fun n : ℕ => C / Real.Gamma ((1 - 1 / δ) / 2) * (n : ℝ) ^ (-((1 + 1 / δ) / 2))) :=
  exAC_critical_isotherm_equiv M mag C δ hM0 hM hδ hC hmag hlim

/-- **J115** in limit form (`cubic_ising_onsager.tex`, l. 3987-3991), which also covers
`C = 0`: if `mag h / h^(1/δ) → C` as `h ↓ 0` with `δ > 1`, then
`n^((1 + 1/δ)/2) M n → C / Γ((1 - 1/δ)/2)`. -/
theorem exAC_J115_critical_isotherm_limit (M : ℕ → ℝ) (mag : ℝ → ℝ) (C δ : ℝ)
    (hM0 : ∀ n, 0 ≤ M n) (hM : Antitone M) (hδ : 1 < δ)
    (hmag : ∀ h : ℝ, 0 < h →
      mag h = Real.tanh h * ∑' n : ℕ, M n * (1 / Real.cosh h ^ 2) ^ n)
    (hlim : Tendsto (fun h : ℝ => mag h / h ^ (1 / δ)) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 + 1 / δ) / 2) * M n) atTop
      (𝓝 (C / Real.Gamma ((1 - 1 / δ) / 2))) :=
  exAC_critical_isotherm M mag C δ hM0 hM hδ hmag hlim

/-- **J115**, general index (`cubic_ising_onsager.tex`, l. 3987-3991; the paper's case is
`ρ = (1 - 1/δ)/2`): for `M` nonnegative and nonincreasing and `ρ > 0`, if
`(1 - x)^ρ ∑ M n x^n → C` as `x → 1⁻`, then `n^(1 - ρ) M n → C / Γ(ρ)`. -/
theorem exAC_J115_general_index (M : ℕ → ℝ) (ρ C : ℝ) (hM0 : ∀ n, 0 ≤ M n) (hM : Antitone M)
    (hρ : 0 < ρ)
    (hlim : Tendsto (fun x : ℝ => (1 - x) ^ ρ * ∑' n : ℕ, M n * x ^ n) (𝓝[<] 1) (𝓝 C)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - ρ) * M n) atTop (𝓝 (C / Real.Gamma ρ)) :=
  exAC_karamata_density M ρ C hM0 hM hρ hlim

end Ising3D
