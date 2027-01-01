import Ising.Shared.Consequences.DifferentialEquations.ElemNoADE
import Ising.Shared.Consequences.DifferentialEquations.ExpNoADE

/-!
# No algebraic differential equation for the partition function per site `𝒵`

`comb_anisoPartition_no_ADE` (Theorem `aniso:main` of the combined manuscript, case `h = 𝒵`):
the partition function per site of the equal-transverse family,

`𝒵 = e^𝒫 = 2 exp(F - ½ ln(1 - q) - ln(1 - u)) = 2 e^F / ((1 - q)^{1/2} (1 - u))`,

satisfies no algebraic differential equation in the jets `δ^a ∂_q^b 𝒵` over `ℂ(q, u)`.

Route. Split off the algebraic factor in `q` alone: `𝒵 = S W` (`combZ_anisoPartition_eq`) with
`S = 2 (1 - q)^{-1/2}` and `W = exp(F - ln(1 - u)) = e^F / (1 - u)`. The exponent
`F - ln(1 - u)` has layers `T_n` plus constants and vanishing layer `0`, so the layers of `W` are
rational with the fresh poles of the `T_n` (`combZ_W_rat`, `combZ_W_poles`, via `ADEExpCore.lean`
and `transversePoles_holds`). The layer `S₀` of `S` satisfies `S₀² (1 - q) = 4`, hence
`S₀' = S₀ r` with `r = S₀² / 8`, and the jets of `±S V` are `±S` times linear forms in the jets
of `V` with coefficients in `ℂ[q, (1 - q)⁻¹]` (`combZ_jetFamily_mul`). A relation for `S W` then
yields, by the norm `N = E² - S² O²` of its even and odd parts in `S`, a relation for the jets of
`W` with coefficients in `adeElemCoeffRing`, excluded by
`eq_zero_of_aeval_jetFamily_eq_zero_of_fresh_poles`; the norm is non-zero because its value at
the jets of `S⁻¹ W` is `P(jet W) P(jet (-W)) ≠ 0` (`combZ_not_satisfiesADE₂_qConst_mul`).
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-! ## The exponential over `ℂ` -/

/-- The exponential series over `ℂ` is exponential: `exp (X₀ + X₁) = exp X₀ * exp X₁`. -/
theorem combZ_isExponential_exp : PowerSeries.IsExponential (PowerSeries.exp ℂ) := by
  rw [PowerSeries.isExponential_iff]
  refine ⟨fun p q ↦ ?_, PowerSeries.constantCoeff_exp⟩
  have h : ((p + q).choose p : ℂ) * p.factorial * q.factorial = (p + q).factorial := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p q
  have hp : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  have hq : (q.factorial : ℂ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  have hne : ((p + q).choose p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right p q)).ne'
  simp only [PowerSeries.coeff_exp, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  rw [← h]
  field_simp

/-- `exp (a + b) = exp a * exp b` for complex multivariate power series with zero constant
term. -/
theorem combZ_exp_subst_add {σ : Type*} {a b : MvPowerSeries σ ℂ}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    (PowerSeries.exp ℂ).subst (a + b) =
      (PowerSeries.exp ℂ).subst a * (PowerSeries.exp ℂ).subst b := by
  have hab : MvPowerSeries.HasSubst ![a, b] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (Fin.forall_fin_two.mpr ⟨ha, hb⟩)
  have h := congrArg (MvPowerSeries.subst ![a, b]) combZ_isExponential_exp.subst_add_eq_mul
  rw [MvPowerSeries.subst_mul hab] at h
  simp only [PowerSeries.subst] at h
  rw [MvPowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero (by simp)).const hab,
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X 0).const hab,
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X 1).const hab] at h
  simpa [PowerSeries.subst, MvPowerSeries.subst_add hab, MvPowerSeries.subst_X hab] using h

/-! ## Series in `q` alone -/

/-- A power series in `q` regarded as a two-variable series (constant in `u`). -/
def combZ_qLift (f : ℂ⟦X⟧) : MvPowerSeries (Fin 2) ℂ :=
  fun m ↦ if m 1 = 0 then PowerSeries.coeff (m 0) f else 0

/-- The layers of a lifted series: `f` in layer `0`, and `0` elsewhere. -/
theorem combZ_uLayer_qLift (f : ℂ⟦X⟧) (n : ℕ) :
    uLayer n (combZ_qLift f) = if n = 0 then f else 0 := by
  ext a
  rw [coeff_uLayer, MvPowerSeries.coeff_apply]
  split_ifs with hn
  · subst hn
    simp [combZ_qLift]
  · simp [combZ_qLift, hn]

/-- The lift of a series with denominators powers of `1 - q` lies in `adeElemCoeffRing`. -/
theorem combZ_qLift_mem {f : ℂ⟦X⟧}
    (hf : f ∈ fracSeries (Submonoid.powers (1 - Polynomial.X : ℂ[X]))) :
    combZ_qLift f ∈ adeElemCoeffRing := by
  intro n
  rw [combZ_uLayer_qLift]
  split_ifs
  · exact hf
  · exact Subring.zero_mem _

/-! ## The Leibniz expansion of `(T Y)^{(b)}` when `T' = T r` -/

/-- The coefficients `c_{b,k}` of `(T Y)^{(b)} = T Σ_{k ≤ b} c_{b,k} Y^{(k)}` for `T' = T r`:
`c_{0,k} = [k = 0]` and `c_{b+1,k} = r c_{b,k} + c_{b,k}' + c_{b,k-1}`. -/
def combZ_leib (r : ℂ⟦X⟧) : ℕ → ℕ → ℂ⟦X⟧
  | 0, k => if k = 0 then 1 else 0
  | b + 1, 0 => r * combZ_leib r b 0 + PowerSeries.derivative (combZ_leib r b 0)
  | b + 1, k + 1 => r * combZ_leib r b (k + 1) +
      PowerSeries.derivative (combZ_leib r b (k + 1)) + combZ_leib r b k

/-- `c_{b,k} = 0` for `k > b`. -/
theorem combZ_leib_eq_zero (r : ℂ⟦X⟧) : ∀ b k : ℕ, b < k → combZ_leib r b k = 0
  | 0, k, h => by
    rw [combZ_leib]
    simp [Nat.pos_iff_ne_zero.mp h]
  | b + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | b + 1, k + 1, h => by
    rw [combZ_leib, combZ_leib_eq_zero r b (k + 1) (by omega),
      combZ_leib_eq_zero r b k (by omega)]
    simp

/-- The coefficients `c_{b,k}` lie in every differential subring containing `r`. -/
theorem combZ_leib_mem {𝒮 : Subring ℂ⟦X⟧} (h𝒮 : IsDiffSubring 𝒮) {r : ℂ⟦X⟧} (hr : r ∈ 𝒮) :
    ∀ b k : ℕ, combZ_leib r b k ∈ 𝒮
  | 0, k => by
    rw [combZ_leib]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  | b + 1, 0 => by
    rw [combZ_leib]
    exact Subring.add_mem _ (Subring.mul_mem _ hr (combZ_leib_mem h𝒮 hr b 0))
      (h𝒮.2 _ (combZ_leib_mem h𝒮 hr b 0))
  | b + 1, k + 1 => by
    rw [combZ_leib]
    exact Subring.add_mem _ (Subring.add_mem _
      (Subring.mul_mem _ hr (combZ_leib_mem h𝒮 hr b (k + 1)))
      (h𝒮.2 _ (combZ_leib_mem h𝒮 hr b (k + 1)))) (combZ_leib_mem h𝒮 hr b k)

/-- `G^{(b+1)} = (G^{(b)})'`. -/
theorem combZ_iterDeriv_succ (b : ℕ) (G : ℂ⟦X⟧) :
    iterDeriv (b + 1) G = PowerSeries.derivative (iterDeriv b G) := by
  rw [iterDeriv, Function.iterate_succ_apply']
  rfl

/-- **Leibniz expansion.** If `T' = T r`, then `(T Y)^{(b)} = T Σ_{k ≤ b} c_{b,k} Y^{(k)}`. -/
theorem combZ_iterDeriv_mul {r T : ℂ⟦X⟧} (hT : PowerSeries.derivative T = T * r) (Y : ℂ⟦X⟧) :
    ∀ b : ℕ, iterDeriv b (T * Y) =
      T * ∑ k ∈ Finset.range (b + 1), combZ_leib r b k * iterDeriv k Y
  | 0 => by
    simp [iterDeriv, combZ_leib]
  | b + 1 => by
    set A : ℕ → ℂ⟦X⟧ := fun k ↦ combZ_leib r b k with hA
    set Z : ℕ → ℂ⟦X⟧ := fun k ↦ iterDeriv k Y with hZ
    have hZs : ∀ k, PowerSeries.derivative (Z k) = Z (k + 1) := fun k ↦
      (combZ_iterDeriv_succ k Y).symm
    have hf : ∑ k ∈ Finset.range (b + 1),
        (r * A (k + 1) + PowerSeries.derivative (A (k + 1))) * Z (k + 1) +
          (r * A 0 + PowerSeries.derivative (A 0)) * Z 0 =
        ∑ k ∈ Finset.range (b + 1), (r * A k + PowerSeries.derivative (A k)) * Z k := by
      rw [← Finset.sum_range_succ' (fun k ↦ (r * A k + PowerSeries.derivative (A k)) * Z k),
        Finset.sum_range_succ]
      have h0 : A (b + 1) = 0 := combZ_leib_eq_zero r b (b + 1) (Nat.lt_succ_self b)
      rw [h0, map_zero, mul_zero, add_zero, zero_mul, add_zero]
    have hsplit : ∑ k ∈ Finset.range (b + 1 + 1), combZ_leib r (b + 1) k * iterDeriv k Y =
        ∑ k ∈ Finset.range (b + 1), (r * A k + PowerSeries.derivative (A k)) * Z k +
          ∑ k ∈ Finset.range (b + 1), A k * Z (k + 1) := by
      rw [Finset.sum_range_succ', ← hf]
      simp only [combZ_leib, add_mul, Finset.sum_add_distrib]
      ring
    rw [combZ_iterDeriv_succ, combZ_iterDeriv_mul hT Y b, hsplit, Derivation.leibniz, hT,
      map_sum, smul_eq_mul, smul_eq_mul]
    simp only [Derivation.leibniz, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hA, hZ, ← combZ_iterDeriv_succ]
    ring

/-! ## Jets of `T V` for a factor `T` in `q` alone -/

/-- **Jets of a product with a factor in `q` alone.** If `T` depends on `q` alone and its layer
`T₀` satisfies `T₀' = T₀ r`, then `δ^a ∂_q^b (T V) = T Σ_{k ≤ b} c_{b,k} δ^a ∂_q^k V`. -/
theorem combZ_jetFamily_mul {r : ℂ⟦X⟧} {T : MvPowerSeries (Fin 2) ℂ}
    (hT : ∀ n, n ≠ 0 → uLayer n T = 0)
    (hT' : PowerSeries.derivative (uLayer 0 T) = uLayer 0 T * r)
    (V : MvPowerSeries (Fin 2) ℂ) (a b : ℕ) :
    jetFamily (T * V) (a, b) =
      T * ∑ k ∈ Finset.range (b + 1), combZ_qLift (combZ_leib r b k) * jetFamily V (a, k) := by
  have hq : ∀ (f : ℂ⟦X⟧) n, n ≠ 0 → uLayer n (combZ_qLift f) = 0 := fun f n hn ↦ by
    simp [combZ_uLayer_qLift, hn]
  refine uLayer_ext fun n ↦ ?_
  rw [mul_comm T (Finset.sum _ _), adeElem_uLayer_mul_qConst hT, jetFamily, uLayer_mixedJet,
    mul_comm T V, adeElem_uLayer_mul_qConst hT, mul_comm (uLayer n V), combZ_iterDeriv_mul hT',
    map_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm (combZ_qLift _), adeElem_uLayer_mul_qConst (hq _), jetFamily, uLayer_mixedJet,
    combZ_uLayer_qLift]
  simp only [↓reduceIte]
  ring

/-- The ring of denominators powers of `1 - q`, as a subring of `ℂ⟦q⟧`. -/
abbrev combZ_qRing : Subring ℂ⟦X⟧ := fracSeries (Submonoid.powers (1 - Polynomial.X : ℂ[X]))

/-- The linear forms `ℓ_{(a,b)} = Σ_{k ≤ b} c_{b,k} y_{(a,k)}` with coefficients in
`adeElemCoeffRing`. -/
def combZ_lin {r : ℂ⟦X⟧} (hr : r ∈ combZ_qRing) (i : ℕ × ℕ) :
    MvPolynomial (ℕ × ℕ) adeElemCoeffRing :=
  ∑ k ∈ Finset.range (i.2 + 1), MvPolynomial.C
    ⟨combZ_qLift (combZ_leib r i.2 k),
      combZ_qLift_mem (combZ_leib_mem (isDiffSubring_fracSeries _) hr i.2 k)⟩ *
    MvPolynomial.X (i.1, k)

/-- The value of `ℓ_i` at the jets of `V`. -/
theorem combZ_eval_lin {r : ℂ⟦X⟧} (hr : r ∈ combZ_qRing) (V : MvPowerSeries (Fin 2) ℂ)
    (i : ℕ × ℕ) :
    MvPolynomial.eval₂ adeElemCoeffRing.subtype (jetFamily V) (combZ_lin hr i) =
      ∑ k ∈ Finset.range (i.2 + 1), combZ_qLift (combZ_leib r i.2 k) * jetFamily V (i.1, k) := by
  simp [combZ_lin, MvPolynomial.eval₂_sum]

/-- If `S₀² (1 - q) = c ≠ 0`, then `S₀' = S₀ r` with `r = S₀² / (2c)`. -/
theorem combZ_derivative_of_sq {S₀ : ℂ⟦X⟧} {c : ℂ} (hc : c ≠ 0)
    (h : S₀ * S₀ * (1 - PowerSeries.X) = PowerSeries.C c) :
    PowerSeries.derivative S₀ = S₀ * (PowerSeries.C (1 / (2 * c)) * (S₀ * S₀)) := by
  have hS₀ : S₀ ≠ 0 := by
    rintro rfl
    have h0 := congrArg PowerSeries.constantCoeff h
    simp only [zero_mul, map_zero, PowerSeries.constantCoeff_C] at h0
    exact hc h0.symm
  have hd := congrArg PowerSeries.derivative h
  simp only [Derivation.leibniz, map_sub, PowerSeries.derivative_one,
    PowerSeries.derivative_X, PowerSeries.derivative_C, smul_eq_mul] at hd
  have key : S₀ * (2 * PowerSeries.C c * PowerSeries.derivative S₀ - S₀ * S₀ * S₀) = 0 := by
    linear_combination S₀ * S₀ * hd - 2 * S₀ * PowerSeries.derivative S₀ * h
  have key2 := (mul_eq_zero.mp key).resolve_left hS₀
  have hinv : PowerSeries.C (1 / (2 * c)) * (2 * PowerSeries.C c) = 1 := by
    rw [show (2 : ℂ⟦X⟧) = PowerSeries.C 2 by rw [map_ofNat], ← map_mul, ← map_mul,
      one_div_mul_cancel (mul_ne_zero two_ne_zero hc), map_one]
  linear_combination PowerSeries.C (1 / (2 * c)) * key2 - PowerSeries.derivative S₀ * hinv

/-! ## The norm argument -/

/-- The even part `Σ_{n even} Q_n σ^{n/2}` of a polynomial `Q` in one variable, for `s² = σ`. -/
def combZ_evenPart {B : Type*} [CommRing B] (σ : B) (Q : Polynomial B) : B :=
  ∑ n ∈ Finset.range (Q.natDegree + 1), if Even n then Q.coeff n * σ ^ (n / 2) else 0

/-- The odd part `Σ_{n odd} Q_n σ^{n/2}` of a polynomial `Q` in one variable, for `s² = σ`. -/
def combZ_oddPart {B : Type*} [CommRing B] (σ : B) (Q : Polynomial B) : B :=
  ∑ n ∈ Finset.range (Q.natDegree + 1), if Even n then 0 else Q.coeff n * σ ^ (n / 2)

/-- **Even and odd parts.** If `s² = φ(σ)`, then `Q(s) = φ(E) + s φ(O)` (coefficients mapped by
`φ`), where `E` and `O` are the even and odd parts of `Q` with respect to `σ`. -/
theorem combZ_eval₂_even_odd {B R : Type*} [CommRing B] [CommRing R] (φ : B →+* R) (σ : B)
    (Q : Polynomial B) (s : R) (hs : s * s = φ σ) :
    Polynomial.eval₂ φ s Q = φ (combZ_evenPart σ Q) + s * φ (combZ_oddPart σ Q) := by
  rw [Polynomial.eval₂_eq_sum_range, combZ_evenPart, combZ_oddPart, map_sum, map_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hk : 2 * k / 2 = k := by omega
    simp only [even_two_mul, ↓reduceIte, map_zero, mul_zero, add_zero, map_mul, map_pow, hk,
      ← hs, pow_mul, sq]
  · have hk : (2 * k + 1) / 2 = k := by omega
    simp only [Nat.not_even_two_mul_add_one, ↓reduceIte, map_zero, zero_add, map_mul, map_pow, hk,
      ← hs, pow_succ, pow_mul]
    ring

/-- The negative of a series with fresh poles has fresh poles. -/
theorem combZ_neg_fresh_poles {W : MvPowerSeries (Fin 2) ℂ}
    (hpole : ∀ r₀ : ℕ, ∃ r, r₀ ≤ r ∧ r.Prime ∧ ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
      (∀ m < 2 * r - 1, uLayer m W ∈ regSeries ζ) ∧ uLayer (2 * r - 1) W ∉ regSeries ζ) :
    ∀ r₀ : ℕ, ∃ r, r₀ ≤ r ∧ r.Prime ∧ ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
      (∀ m < 2 * r - 1, uLayer m (-W) ∈ regSeries ζ) ∧ uLayer (2 * r - 1) (-W) ∉ regSeries ζ := by
  intro r₀
  obtain ⟨r, hr₀, hr, hζ⟩ := hpole r₀
  refine ⟨r, hr₀, hr, fun ζ hζr ↦ ⟨fun m hm ↦ ?_, ?_⟩⟩
  · rw [map_neg]
    exact neg_mem ((hζ ζ hζr).1 m hm)
  · rw [map_neg, neg_mem_iff]
    exact (hζ ζ hζr).2

/-- **No algebraic differential equation for `S W`.** Let `S` be a series in `q` alone whose
layer `S₀` satisfies `S₀² (1 - q) = c ≠ 0` (so `S = ±√c (1 - q)^{-1/2}`), and let `W` have
rational layers with fresh poles at the primitive roots of unity of infinitely many prime orders
(the hypotheses of `not_satisfiesADE₂_of_fresh_poles`). Then `S W` satisfies no algebraic
differential equation over `ℂ(q, u)`.

Proof (norm argument). With `S₀' = S₀ r`, `r = S₀² / (2c)`, the jets are
`jet_i (± S V) = ± S ℓ_i(jet V)` for linear forms `ℓ_i` with coefficients in `ℂ[q, (1 - q)⁻¹]`
(`combZ_jetFamily_mul`). A relation `P(jet (S W)) = 0` gives `Q(S) = 0` for the polynomial
`Q(s) = P(s ℓ(y))` over `K[y]`, `K = adeElemCoeffRing`. With `Q(s) = E + s O` modulo
`s² = S²`, the norm `N = E² - S² O² ∈ K[y]` has `N(jet V) = P(jet (S V)) P(jet (-S V))`. For
`V = W` this vanishes, so `N = 0` (`eq_zero_of_aeval_jetFamily_eq_zero_of_fresh_poles`); for
`V = S⁻¹ W` it is `P(jet W) P(jet (-W)) ≠ 0`, as `W` and `-W` satisfy no equation. -/
theorem combZ_not_satisfiesADE₂_qConst_mul (S W : MvPowerSeries (Fin 2) ℂ)
    (hS : ∀ n, n ≠ 0 → uLayer n S = 0) {c : ℂ} (hc : c ≠ 0)
    (hS0 : uLayer 0 S * uLayer 0 S * (1 - PowerSeries.X) = PowerSeries.C c)
    (hrat : ∀ n, uLayer n W ∈ ratSeriesC)
    (hpole : ∀ r₀ : ℕ, ∃ r, r₀ ≤ r ∧ r.Prime ∧ ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
      (∀ m < 2 * r - 1, uLayer m W ∈ regSeries ζ) ∧ uLayer (2 * r - 1) W ∉ regSeries ζ) :
    ¬ SatisfiesADE₂ (S * W) := by
  classical
  rintro ⟨P, hP0, hP⟩
  -- the factor `S` in `q` alone: `S₀' = S₀ r`
  have hsq : uLayer 0 S * uLayer 0 S ∈ combZ_qRing := by
    refine ⟨Polynomial.C c, (1 - Polynomial.X) ^ 1, ⟨1, rfl⟩, ?_⟩
    rw [pow_one, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C,
      ← hS0]
    ring
  have hr : PowerSeries.C (1 / (2 * c)) * (uLayer 0 S * uLayer 0 S) ∈ combZ_qRing :=
    Subring.mul_mem _ (adeElem_C_mem (isDiffSubring_fracSeries _) _) hsq
  have hSd := combZ_derivative_of_sq hc hS0
  have hnS : ∀ n, n ≠ 0 → uLayer n (-S) = 0 := fun n hn ↦ by rw [map_neg, hS n hn, neg_zero]
  have hnSd : PowerSeries.derivative (uLayer 0 (-S)) =
      uLayer 0 (-S) * (PowerSeries.C (1 / (2 * c)) * (uLayer 0 S * uLayer 0 S)) := by
    rw [map_neg, map_neg, hSd, neg_mul]
  have hσ : S * S ∈ adeElemCoeffRing := by
    intro n
    rw [adeElem_uLayer_mul_qConst hS]
    by_cases hn : n = 0
    · subst hn
      exact hsq
    · rw [hS n hn, zero_mul]
      exact Subring.zero_mem _
  -- the coefficient ring
  have hdom : IsDomain (MvPowerSeries (Fin 2) ℂ) := NoZeroDivisors.to_isDomain _
  let f : MvPolynomial (Fin 2) ℂ →+* adeElemCoeffRing :=
    (algebraMap (MvPolynomial (Fin 2) ℂ) (MvPowerSeries (Fin 2) ℂ)).codRestrict adeElemCoeffRing
      (fun r n ↦ uLayer_algebraMap_mem (isDiffSubring_fracSeries _) r n)
  have hf : Function.Injective f := fun a b h ↦
    ade_algebraMap_mvPolynomial_injective (congrArg Subtype.val h)
  have hchar : CharZero adeElemCoeffRing := charZero_of_injective_ringHom hf
  -- the polynomial `Q(s) = P(s ℓ(y))`
  let Q : Polynomial (MvPolynomial (ℕ × ℕ) adeElemCoeffRing) :=
    MvPolynomial.eval₂ ((Polynomial.C).comp ((MvPolynomial.C).comp f))
      (fun i ↦ Polynomial.C (combZ_lin hr i) * Polynomial.X) P
  have hQ : ∀ T V : MvPowerSeries (Fin 2) ℂ, (∀ n, n ≠ 0 → uLayer n T = 0) →
      PowerSeries.derivative (uLayer 0 T) =
        uLayer 0 T * (PowerSeries.C (1 / (2 * c)) * (uLayer 0 S * uLayer 0 S)) →
      Polynomial.eval₂ (MvPolynomial.eval₂Hom adeElemCoeffRing.subtype (jetFamily V)) T Q =
        MvPolynomial.aeval (jetFamily (T * V)) P := by
    intro T V hT hT'
    rw [← Polynomial.coe_eval₂RingHom, MvPolynomial.hom_eval₂, MvPolynomial.aeval_def]
    congr 1
    · refine RingHom.ext fun x ↦ ?_
      simp [f]
      rfl
    · funext i
      obtain ⟨a, b⟩ := i
      rw [combZ_jetFamily_mul hT hT' V a b]
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X, MvPolynomial.coe_eval₂Hom, combZ_eval_lin]
      exact mul_comm _ _
  -- the norm `N = E² - S² O²`
  let σ' : MvPolynomial (ℕ × ℕ) adeElemCoeffRing := MvPolynomial.C ⟨S * S, hσ⟩
  let N : MvPolynomial (ℕ × ℕ) adeElemCoeffRing :=
    combZ_evenPart σ' Q ^ 2 - σ' * combZ_oddPart σ' Q ^ 2
  have hN : ∀ V, MvPolynomial.eval₂Hom adeElemCoeffRing.subtype (jetFamily V) N =
      MvPolynomial.aeval (jetFamily (S * V)) P * MvPolynomial.aeval (jetFamily (-S * V)) P := by
    intro V
    have hφσ : MvPolynomial.eval₂Hom adeElemCoeffRing.subtype (jetFamily V) σ' = S * S := by
      simp [σ']
    rw [← hQ S V hS hSd, ← hQ (-S) V hnS hnSd,
      combZ_eval₂_even_odd _ σ' Q S hφσ.symm,
      combZ_eval₂_even_odd _ σ' Q (-S) (by rw [hφσ]; ring)]
    simp only [N, map_sub, map_mul, map_pow, hφσ]
    ring
  -- `N` vanishes on the jets of `W`, hence `N = 0`
  have hNW : MvPolynomial.aeval (jetFamily W) N = 0 := by
    have h1 := hN W
    rw [show MvPolynomial.aeval (jetFamily (S * W)) P = 0 from hP, zero_mul] at h1
    rw [MvPolynomial.aeval_def]
    exact h1
  have hpoleK : ∀ r₀ : ℕ, ∃ r, r₀ ≤ r ∧ r.Prime ∧ ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
      (∀ (x : adeElemCoeffRing) (m : ℕ),
        uLayer m (algebraMap adeElemCoeffRing (MvPowerSeries (Fin 2) ℂ) x) ∈ regSeries ζ) ∧
      (∀ m < 2 * r - 1, uLayer m W ∈ regSeries ζ) ∧ uLayer (2 * r - 1) W ∉ regSeries ζ := by
    intro r₀
    obtain ⟨r, hr₀, hrp, hζ⟩ := hpole r₀
    exact ⟨r, hr₀, hrp, fun ζ hζr ↦ ⟨fun x m ↦
      adeElemCoeffRing_le_reg (hζr.ne_one hrp.one_lt) x.2 m, hζ ζ hζr⟩⟩
  have hN0 : N = 0 := eq_zero_of_aeval_jetFamily_eq_zero_of_fresh_poles
    (K := adeElemCoeffRing) Subtype.val_injective (fun x m ↦ adeElemCoeffRing_le_rat x.2 m) W
    hrat hpoleK N hNW
  -- `N` does not vanish on the jets of `V = S⁻¹ W`
  have hSS : S * S * combZ_qLift (1 - PowerSeries.X) = MvPowerSeries.C c := by
    refine uLayer_ext fun n ↦ ?_
    rw [adeElem_uLayer_mul_qConst (fun m hm ↦ by simp [combZ_uLayer_qLift, hm]),
      adeElem_uLayer_mul_qConst hS, combZ_uLayer_qLift, adeElem_uLayer_C]
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceIte]
      exact hS0
    · simp only [hn, ↓reduceIte, hS n hn, zero_mul]
  have hSV : S * (MvPowerSeries.C c⁻¹ * (S * combZ_qLift (1 - PowerSeries.X)) * W) = W := by
    calc S * (MvPowerSeries.C c⁻¹ * (S * combZ_qLift (1 - PowerSeries.X)) * W)
        = MvPowerSeries.C c⁻¹ * (S * S * combZ_qLift (1 - PowerSeries.X)) * W := by ring
      _ = W := by rw [hSS, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  have h1 := hN (MvPowerSeries.C c⁻¹ * (S * combZ_qLift (1 - PowerSeries.X)) * W)
  rw [hN0, map_zero, neg_mul, hSV] at h1
  rcases mul_eq_zero.mp h1.symm with h | h
  · exact not_satisfiesADE₂_of_fresh_poles W hrat hpole ⟨P, hP0, h⟩
  · refine not_satisfiesADE₂_of_fresh_poles (-W) (fun n ↦ ?_) (combZ_neg_fresh_poles hpole)
      ⟨P, hP0, h⟩
    rw [map_neg]
    exact neg_mem (hrat n)

/-! ## The partition function per site -/

/-- The partition function per site of the equal-transverse family,
`𝒵 = e^𝒫 = 2 exp(F - ½ log(1 - q) - log(1 - u)) = 2 G / ((1 - q)^{1/2} (1 - u))`, as a
formal power series (the constant `log 2` is split off so that the substitution into `exp` is
legitimate). -/
def comb_anisoPartition : MvPowerSeries (Fin 2) ℂ :=
  MvPowerSeries.C (2 : ℂ) * (PowerSeries.exp ℂ).subst
    (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse + elementaryPart₂ -
      MvPowerSeries.C (Real.log 2 : ℂ))

/-- The one-variable series `(1 + q)^{-1/2} = exp(-½ ln(1 + q))`. -/
def combZ_invSqrt : ℂ⟦X⟧ := (PowerSeries.exp ℂ).subst (-((1 / 2 : ℂ) • PowerSeries.log ℂ))

/-- `((1 + q)^{-1/2})² (1 + q) = 1`. -/
theorem combZ_invSqrt_sq : combZ_invSqrt * combZ_invSqrt * (1 + PowerSeries.X) = 1 := by
  have hl : MvPowerSeries.constantCoeff (PowerSeries.log ℂ) = 0 := PowerSeries.constantCoeff_log
  have hg : MvPowerSeries.constantCoeff (-((1 / 2 : ℂ) • PowerSeries.log ℂ)) = 0 := by
    simp [hl]
  have hgg : MvPowerSeries.constantCoeff
      (-((1 / 2 : ℂ) • PowerSeries.log ℂ) + -((1 / 2 : ℂ) • PowerSeries.log ℂ)) = 0 := by
    rw [map_add, hg, add_zero]
  have hsum : -((1 / 2 : ℂ) • PowerSeries.log ℂ) + -((1 / 2 : ℂ) • PowerSeries.log ℂ) +
      PowerSeries.log ℂ = 0 := by
    rw [← neg_add, ← add_smul]
    norm_num
  rw [combZ_invSqrt, ← combZ_exp_subst_add hg hg, ← PowerSeries.subst_exp_log ℂ,
    ← combZ_exp_subst_add hgg hl, hsum, PowerSeries.subst_zero_eq_C_constantCoeff,
    PowerSeries.constantCoeff_exp]
  simp

/-- `exp(-½ ln(1 - q)) = (1 - q)^{-1/2}` as the substitution `q ↦ -q` in `(1 + q)^{-1/2}`. -/
theorem combZ_exp_halfLogQ :
    (PowerSeries.exp ℂ).subst (-((1 / 2 : ℂ) • adeElemLogQ)) =
      combZ_invSqrt.subst (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ)) := by
  have hX : PowerSeries.HasSubst (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  have hg : PowerSeries.HasSubst (-((1 / 2 : ℂ) • PowerSeries.log ℂ)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [combZ_invSqrt, PowerSeries.subst_comp_subst_apply hg hX, adeElemLogQ]
  congr 1
  rw [← PowerSeries.coe_substAlgHom hX, map_neg, map_smul]

/-- The factor `S = 2 (1 - q)^{-1/2} = 2 exp(-½ ln(1 - q))` in `q` alone. -/
def combZ_S : MvPowerSeries (Fin 2) ℂ :=
  MvPowerSeries.C (2 : ℂ) * (PowerSeries.exp ℂ).subst (-((1 / 2 : ℂ) • adeElemLogQ))

/-- The layers of `S`: `2 (1 - q)^{-1/2}` in layer `0`, and `0` elsewhere. -/
theorem combZ_uLayer_S (n : ℕ) :
    uLayer n combZ_S =
      if n = 0 then PowerSeries.C (2 : ℂ) * PowerSeries.rescale (-1 : ℂ) combZ_invSqrt else 0 := by
  rw [combZ_S, adeElem_uLayer_C_mul, combZ_exp_halfLogQ, adeElem_uLayer_subst_neg_X_zero]
  split_ifs
  · rfl
  · rw [mul_zero]

/-- `S₀² (1 - q) = 4` for the layer `S₀ = 2 (1 - q)^{-1/2}` of `S`. -/
theorem combZ_S_sq :
    uLayer 0 combZ_S * uLayer 0 combZ_S * (1 - PowerSeries.X) = PowerSeries.C (4 : ℂ) := by
  have h := congrArg (PowerSeries.rescale (-1 : ℂ)) combZ_invSqrt_sq
  rw [map_mul, map_mul, map_add, map_one, PowerSeries.rescale_X] at h
  have h4 : PowerSeries.C (4 : ℂ) = PowerSeries.C (2 : ℂ) * PowerSeries.C (2 : ℂ) := by
    rw [← map_mul]
    norm_num
  have h1 : (1 - PowerSeries.X : ℂ⟦X⟧) = 1 + PowerSeries.C (-1 : ℂ) * PowerSeries.X := by
    rw [map_neg, map_one]
    ring
  rw [combZ_uLayer_S, h4, h1]
  simp only [↓reduceIte]
  linear_combination PowerSeries.C (2 : ℂ) * PowerSeries.C (2 : ℂ) * h

/-- The exponent `F - ln(1 - u)` of `W`: its layers are the transverse coefficients up to
constants. -/
def combZ_expo : MvPowerSeries (Fin 2) ℂ :=
  MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse -
    (PowerSeries.log ℂ).subst (-(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ))

/-- The layers of `F - ln(1 - u)`: `T_n - (-1)ⁿ ℓ_n` with `ℓ_n` the coefficients of
`ln(1 + u)`. -/
theorem combZ_uLayer_expo (n : ℕ) :
    uLayer n combZ_expo = PowerSeries.map (algebraMap ℚ ℂ) (transverseCoeff n) -
      PowerSeries.C ((-1) ^ n * PowerSeries.coeff n (PowerSeries.log ℂ)) := by
  rw [combZ_expo, map_sub, uLayer_map_equalTransverse, adeElem_uLayer_subst_neg_X_one]

/-- The layer `0` of `F - ln(1 - u)` vanishes. -/
theorem combZ_uLayer_expo_zero : uLayer 0 combZ_expo = 0 := by
  rw [combZ_uLayer_expo, adeExp_transverseCoeff_zero]
  simp

/-- A layer of `F - ln(1 - u)` lies in a differential subring iff the transverse coefficient
does. -/
theorem combZ_uLayer_expo_mem_iff {𝒮 : Subring ℂ⟦X⟧} (h𝒮 : IsDiffSubring 𝒮) (n : ℕ) :
    uLayer n combZ_expo ∈ 𝒮 ↔ PowerSeries.map (algebraMap ℚ ℂ) (transverseCoeff n) ∈ 𝒮 := by
  rw [combZ_uLayer_expo]
  constructor
  · intro h
    have h' := Subring.add_mem _ h (adeElem_C_mem h𝒮 ((-1) ^ n *
      PowerSeries.coeff n (PowerSeries.log ℂ)))
    rwa [sub_add_cancel] at h'
  · intro h
    exact Subring.sub_mem _ h (adeElem_C_mem h𝒮 _)

/-- The factor `W = exp(F - ln(1 - u)) = e^F / (1 - u)` with rational layers. -/
def combZ_W : MvPowerSeries (Fin 2) ℂ := (PowerSeries.exp ℂ).subst combZ_expo

/-- The layers of `W` are rational. -/
theorem combZ_W_rat (n : ℕ) : uLayer n combZ_W ∈ ratSeriesC :=
  adeExp_uLayer_exp_subst_mem_fracSeries _ combZ_uLayer_expo_zero fun m _ ↦ by
    obtain ⟨R, hR⟩ := ade_transverseCoeff_rational m
    exact (combZ_uLayer_expo_mem_iff isDiffSubring_ratSeriesC m).mpr (ade_map_mem_ratSeriesC hR)

/-- The layers of `W` have fresh poles: for every prime `r` and every primitive `r`-th root of
unity `ζ`, the layers `W_m`, `m < 2r - 1`, are regular at `ζ` and `W_{2r-1}` is not. -/
theorem combZ_W_poles (r₀ : ℕ) : ∃ r, r₀ ≤ r ∧ r.Prime ∧ ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
    (∀ m < 2 * r - 1, uLayer m combZ_W ∈ regSeries ζ) ∧
      uLayer (2 * r - 1) combZ_W ∉ regSeries ζ := by
  obtain ⟨r, hr₀, hr⟩ := Nat.exists_infinite_primes r₀
  have hG : ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
      (∀ m < 2 * r - 1, uLayer m combZ_expo ∈ regSeries ζ) ∧
        uLayer (2 * r - 1) combZ_expo ∉ regSeries ζ := by
    intro ζ hζ
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [combZ_uLayer_expo_mem_iff (isDiffSubring_regSeries ζ)]
      obtain ⟨R, hR⟩ := ade_transverseCoeff_rational m
      rw [ade_map_mem_regSeries_iff hR]
      exact (transversePoles_holds r hr ζ hζ).1 m hm R hR
    · rw [combZ_uLayer_expo_mem_iff (isDiffSubring_regSeries ζ)]
      obtain ⟨R, hR⟩ := ade_transverseCoeff_rational (2 * r - 1)
      rw [ade_map_mem_regSeries_iff hR]
      exact (transversePoles_holds r hr ζ hζ).2 R hR
  refine ⟨r, hr₀, hr, fun ζ hζ ↦ ⟨fun m hm ↦ ?_, fun hexp ↦ (hG ζ hζ).2 ?_⟩⟩
  · exact adeExp_uLayer_exp_subst_mem_fracSeries _ combZ_uLayer_expo_zero fun k hk ↦
      (hG ζ hζ).1 k (lt_of_le_of_lt hk hm)
  · exact adeExp_uLayer_mem_fracSeries_of_exp _ combZ_uLayer_expo_zero (hG ζ hζ).1 hexp

/-- `𝒵 = S W`: the partition function per site splits as `2 (1 - q)^{-1/2}` times
`exp(F - ln(1 - u))`. -/
theorem combZ_anisoPartition_eq : comb_anisoPartition = combZ_S * combZ_W := by
  have harg : MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse + elementaryPart₂ -
      MvPowerSeries.C (Real.log 2 : ℂ) = combZ_expo + -((1 / 2 : ℂ) • adeElemLogQ) := by
    rw [elementaryPart₂, combZ_expo, adeElemLogQ]
    abel
  have h1 : MvPowerSeries.constantCoeff combZ_expo = 0 :=
    adeExp_constantCoeff_eq_zero combZ_uLayer_expo_zero
  have h2 : MvPowerSeries.constantCoeff (-((1 / 2 : ℂ) • adeElemLogQ)) = 0 := by
    have hq : MvPowerSeries.constantCoeff adeElemLogQ = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero (by simp) _ PowerSeries.constantCoeff_log
    rw [map_neg, MvPowerSeries.smul_eq_C_mul, map_mul, hq, mul_zero, neg_zero]
  rw [comb_anisoPartition, harg, combZ_exp_subst_add h1 h2, combZ_S, combZ_W]
  ring

/-- **A2 (Theorem `aniso:main`, case `h = 𝒵`).** The partition function per site `𝒵(q, u)`
satisfies no algebraic partial differential equation in the jets `δ^a ∂_q^b 𝒵` over
`ℂ(q, u)`. -/
theorem comb_anisoPartition_no_ADE : ¬ SatisfiesADE₂ comb_anisoPartition := by
  rw [combZ_anisoPartition_eq]
  exact combZ_not_satisfiesADE₂_qConst_mul combZ_S combZ_W
    (fun n hn ↦ by simp [combZ_uLayer_S, hn]) (by norm_num : (4 : ℂ) ≠ 0) combZ_S_sq
    combZ_W_rat combZ_W_poles

end

end Ising3D
