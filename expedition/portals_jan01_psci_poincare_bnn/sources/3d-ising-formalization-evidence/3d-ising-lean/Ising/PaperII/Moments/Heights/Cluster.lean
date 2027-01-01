import Ising.PaperII.Moments.Heights.Definitions
import Ising.PaperII.Moments.Transforms.Unit
import Ising.Shared.MagneticField.Isotropic.GasLimit
import Ising.PaperII.Cubic.Coefficients.Newton

/-!
# Stage ExAE: integrality of `exp(-Σ q_m μ^m / m)` (cluster product)

Input of the integrality of the product polynomials `A_n` of Theorem field:global of
`cubic_ising_onsager.tex` (tex 3948-3953, inventory entry J108: "the unit on the left is integral
to all orders").

With `q_m = -m B̃_m` (`exAE_q_map`), the series `exp(-Σ_{m ≥ 1} q_m μ^m / m)` is the exponential
`exp f(μ, y)` of the formal reduced pressure of the model in a field. The paper obtains its
integrality from two tori of coprime volumes (Bezout). The formal proof uses the cluster
expansion of the library: `f = Σ_{T₀} w(T₀)` over normalised clusters, where the cluster weight
`w(T) = Σ_{T' ⊆ T} (-1)^{|T \ T'|} log Ξ(T')` is a signed sum of logarithms of the integer
polynomials `Ξ(T') = Σ_{S ⊆ T'} μ^{|S|} y^{|∂S|/2}`. Hence, to every order in `μ`,
`exp f = ∏_{T₀} ∏_{T' ⊆ T₀} Ξ(T')^{±1}` is a finite product of integer power series with constant
coefficient `1` and of their inverses.

## Formal proof

The proof compares logarithmic derivatives; no exponential is manipulated.

* `exAE_cl_theta`: the ring homomorphism `Θ_A : A[μ, y] → A[y]⟦μ⟧`, with its coefficient formula
  `exAE_cl_theta_coeff` and naturality `exAE_cl_theta_map`; `exAE_cl_P T = Θ_ℤ(Ξ(T))` has constant
  coefficient `1`.
* `exAE_cl_IsLogDeriv U L` says `X U' = U L`; it is stable under products and inverses
  (`exAE_cl_logDeriv_mul`, `exAE_cl_logDeriv_prod`, `exAE_cl_logDeriv_inv`).
* `exAE_cl_W n = ∏_{T₀ ∈ normClusters n} ∏_{T' ⊆ T₀} P(T')^{±1}` has constant coefficient `1` and
  logarithmic derivative `exAE_cl_L n = Σ_{T₀} Σ_{T'} ± X P(T')' / P(T')`.
* Over `ℚ[y]`, `X P(T')' / P(T') = X (log P(T'))'` (`exAE_cl_map_logDeriv`) and the coefficients
  of `log P(T')` are those of the formal logarithm `isoFldM_log T'` (`exAE_cl_coeff_Lg`). Hence
  the coefficient of `μ^k y^m` in `L_n` is `k Σ_{T₀ ∈ normClusters n} [μ^k y^m] w(T₀)`
  (`exAE_cl_coeff_L_map`), which for `k ≤ n` is `k [μ^k y^m] f = -[y^m] q_k`
  (`exAE_cl_sum_normClusters`, `exAE_cl_q_coeff`, `exAE_cl_coeff_L_eq`).
* `exAE_cl_trunc_unique`: two series with constant coefficient `1` over a `ℚ`-algebra whose
  logarithmic derivatives agree up to order `n` agree up to order `n`. So `W_n` agrees with
  `exp(-Σ q_m μ^m / m)` up to order `n` (`exAE_cl_W_coeff`), and the diagonal series
  `Σ_k ([μ^k] W_k) μ^k` is the required integer series.
-/

set_option autoImplicit false

namespace Ising3D

open PowerSeries

/-! ### The comparison homomorphism `Θ` -/

/-- The ring homomorphism `Θ_A : A[μ, y] → A[y]⟦μ⟧` sending the variable `0` to the power series
variable `μ`, the variable `1` to the polynomial variable `y` and a constant `a` to itself. -/
noncomputable def exAE_cl_theta (A : Type*) [CommRing A] :
    MvPolynomial (Fin 2) A →+* PowerSeries (Polynomial A) :=
  MvPolynomial.eval₂Hom (PowerSeries.C.comp Polynomial.C)
    ![PowerSeries.X, PowerSeries.C Polynomial.X]

/-- The coefficient of `μ^k y^m` in `Θ(a μ^{e_0} y^{e_1})` is `a` if `e = (k, m)` and `0`
otherwise. -/
theorem exAE_cl_theta_monomial (A : Type*) [CommRing A] (e : Fin 2 →₀ ℕ) (a : A) (k m : ℕ) :
    (coeff k (exAE_cl_theta A (MvPolynomial.monomial e a))).coeff m =
      if e = lowT_mono k m then a else 0 := by
  rw [exAE_cl_theta, MvPolynomial.eval₂Hom_monomial,
    Finsupp.prod_fintype _ _ fun i ↦ pow_zero _, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.comp_apply, ← map_pow]
  rw [mul_comm (X ^ e 0), ← mul_assoc, ← map_mul, coeff_C_mul_X_pow]
  by_cases hk : k = e 0
  · simp only [hk, ↓reduceIte, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m = e 1
    · simp only [hm, ↓reduceIte, lowTM_mono_eq]
    · have hne : e ≠ lowT_mono (e 0) m := fun h ↦ hm (by rw [h, lowTM_mono_one])
      simp only [hm, hne, ↓reduceIte]
  · have hne : e ≠ lowT_mono k m := fun h ↦ hk (by rw [h, lowTM_mono_zero])
    simp only [hk, hne, ↓reduceIte, Polynomial.coeff_zero]

/-- The coefficient of `μ^k y^m` in `Θ(p)` is the coefficient of `μ^k y^m` in `p`. -/
theorem exAE_cl_theta_coeff (A : Type*) [CommRing A] (p : MvPolynomial (Fin 2) A) (k m : ℕ) :
    (coeff k (exAE_cl_theta A p)).coeff m = p.coeff (lowT_mono k m) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a => rw [exAE_cl_theta_monomial, MvPolynomial.coeff_monomial]
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.coeff_add, hp, hq, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply]

/-- Naturality of `Θ` under the change of coefficients `ℤ → ℚ`. -/
theorem exAE_cl_theta_map (p : MvPolynomial (Fin 2) ℤ) :
    (exAE_cl_theta ℤ p).map (Polynomial.mapRingHom (Int.castRingHom ℚ)) =
      exAE_cl_theta ℚ (MvPolynomial.map (Int.castRingHom ℚ) p) := by
  ext k m
  rw [coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map, exAE_cl_theta_coeff,
    exAE_cl_theta_coeff, MvPolynomial.coeff_map]

/-- The integer power series `P(T) = Θ_ℤ(Ξ(T)) = Σ_{S ⊆ T} y^{|∂S|/2} μ^{|S|}` in `ℤ[y]⟦μ⟧`. -/
noncomputable def exAE_cl_P (T : Finset Site) : PowerSeries (Polynomial ℤ) :=
  exAE_cl_theta ℤ (isoFldM_poly T)

/-- `P(T)` has constant coefficient `1`: only the empty minus set has no factor `μ`. -/
theorem exAE_cl_P_constantCoeff (T : Finset Site) : constantCoeff (exAE_cl_P T) = 1 := by
  rw [exAE_cl_P, isoFldM_poly, map_sum, map_sum,
    Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset T)]
  · have h0 : isoFld_half ∅ = 0 := by
      rw [← isoFldM_expo_one, isoFldM_expo_empty]
      rfl
    simp [exAE_cl_theta, h0]
  · intro S _ hS
    have hc : S.card ≠ 0 := fun h ↦ hS (Finset.card_eq_zero.1 h)
    simp [exAE_cl_theta, hc]

/-! ### Logarithmic derivatives -/

/-- `L` is a logarithmic derivative of `U`: `X · U' = U · L`. -/
def exAE_cl_IsLogDeriv {R : Type*} [CommRing R] (U L : PowerSeries R) : Prop :=
  X * d⁄dX U = U * L

/-- `0` is a logarithmic derivative of `1`. -/
theorem exAE_cl_logDeriv_one {R : Type*} [CommRing R] :
    exAE_cl_IsLogDeriv (1 : PowerSeries R) 0 := by
  rw [exAE_cl_IsLogDeriv, derivative_one, mul_zero, mul_zero]

/-- Logarithmic derivatives add under products. -/
theorem exAE_cl_logDeriv_mul {R : Type*} [CommRing R] {U V L M : PowerSeries R}
    (hU : exAE_cl_IsLogDeriv U L) (hV : exAE_cl_IsLogDeriv V M) :
    exAE_cl_IsLogDeriv (U * V) (L + M) := by
  unfold exAE_cl_IsLogDeriv at *
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination U * hV + V * hU

/-- Logarithmic derivatives add under finite products. -/
theorem exAE_cl_logDeriv_prod {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (U L : ι → PowerSeries R) (h : ∀ i ∈ s, exAE_cl_IsLogDeriv (U i) (L i)) :
    exAE_cl_IsLogDeriv (∏ i ∈ s, U i) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exAE_cl_logDeriv_one (R := R)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact exAE_cl_logDeriv_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- The logarithmic derivative of an inverse is the negative: if `U V = 1` and `X U' = U L`,
then `X V' = -V L`. -/
theorem exAE_cl_logDeriv_inv {R : Type*} [CommRing R] {U V L : PowerSeries R} (hUV : U * V = 1)
    (hU : exAE_cl_IsLogDeriv U L) : exAE_cl_IsLogDeriv V (-L) := by
  unfold exAE_cl_IsLogDeriv at *
  have h1 : U * d⁄dX V + V * d⁄dX U = 0 := by
    have h := congrArg (d⁄dX) hUV
    rwa [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_one] at h
  linear_combination (V * X) * h1 - (V * V) * hU - (X * d⁄dX V + V * L) * hUV

/-- The signed power `U^{(-1)^k}` of a power series with constant coefficient `1`: `U` for even
`k` and the inverse of `U` for odd `k`. -/
noncomputable def exAE_cl_signPow {R : Type*} [CommRing R] (U : PowerSeries R) (k : ℕ) :
    PowerSeries R :=
  if Even k then U else invOfUnit U 1

/-- The signed power `U^{(-1)^k}` has constant coefficient `1`. -/
theorem exAE_cl_signPow_constantCoeff {R : Type*} [CommRing R] (U : PowerSeries R)
    (hU : constantCoeff U = 1) (k : ℕ) : constantCoeff (exAE_cl_signPow U k) = 1 := by
  unfold exAE_cl_signPow
  split_ifs
  · exact hU
  · rw [constantCoeff_invOfUnit, inv_one, Units.val_one]

/-- A logarithmic derivative of the signed power `U^{(-1)^k}` is `(-1)^k · X U' U^{-1}`. -/
theorem exAE_cl_signPow_logDeriv {R : Type*} [CommRing R] (U : PowerSeries R)
    (hU : constantCoeff U = 1) (k : ℕ) :
    exAE_cl_IsLogDeriv (exAE_cl_signPow U k) ((-1) ^ k * (X * d⁄dX U * invOfUnit U 1)) := by
  have hinv : U * invOfUnit U 1 = 1 := mul_invOfUnit U 1 (by rw [hU, Units.val_one])
  have hUL : exAE_cl_IsLogDeriv U (X * d⁄dX U * invOfUnit U 1) := by
    unfold exAE_cl_IsLogDeriv
    linear_combination (-(X * d⁄dX U)) * hinv
  unfold exAE_cl_signPow
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte]
    rw [hk.neg_one_pow, one_mul]
    exact hUL
  · simp only [hk, ↓reduceIte]
    rw [(Nat.not_even_iff_odd.1 hk).neg_one_pow, neg_one_mul]
    exact exAE_cl_logDeriv_inv hinv hUL

/-- Formal differentiation commutes with a change of coefficients. -/
theorem exAE_cl_derivative_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : PowerSeries R) : d⁄dX (f.map φ) = (d⁄dX f).map φ := by
  ext n
  simp [coeff_derivative]

/-- The coefficient of `X^k` in `X · f'` is `k [X^k] f`. -/
theorem exAE_cl_coeff_X_mul_derivative {R : Type*} [CommRing R] (f : PowerSeries R) (k : ℕ) :
    coeff k (X * d⁄dX f) = (k : R) * coeff k f := by
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

/-- **Truncated uniqueness.** Over a `ℚ`-algebra, let `U`, `V` have constant coefficient `1` and
logarithmic derivatives `L`, `M` agreeing up to order `n`. Then `U` and `V` agree up to order
`n`: the coefficient of `X^k` in `X U' = U L` reads `k u_k = Σ_{i + j = k} u_i l_j`, with
`l_0 = 0`. -/
theorem exAE_cl_trunc_unique {R : Type*} [CommRing R] [Algebra ℚ R] (U V L M : PowerSeries R)
    (n : ℕ) (hU : constantCoeff U = 1) (hV : constantCoeff V = 1)
    (hUL : exAE_cl_IsLogDeriv U L) (hVM : exAE_cl_IsLogDeriv V M)
    (hLM : ∀ k ≤ n, coeff k L = coeff k M) : ∀ k ≤ n, coeff k U = coeff k V := by
  unfold exAE_cl_IsLogDeriv at *
  have hL0 : coeff 0 L = 0 := by
    have h := congrArg (coeff 0) hUL
    rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff_apply, map_mul, hU, one_mul] at h
    rw [coeff_zero_eq_constantCoeff_apply, ← h]
  have hM0 : coeff 0 M = 0 := by rw [← hLM 0 (Nat.zero_le n), hL0]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    cases k with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, hU, coeff_zero_eq_constantCoeff_apply, hV]
    | succ k =>
      have hsum : coeff (k + 1) (U * L) = coeff (k + 1) (V * M) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl ?_
        rintro ⟨i, j⟩ hij
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        rcases Nat.lt_or_ge i (k + 1) with hi | hi
        · have hj : j ≤ n := by
            have : i + j = k + 1 := hij
            omega
          rw [ih i hi (by omega), hLM j hj]
        · obtain rfl : j = 0 := by
            have : i + j = k + 1 := hij
            omega
          rw [hL0, hM0, mul_zero, mul_zero]
      have h1 := congrArg (coeff (k + 1)) hUL
      have h2 := congrArg (coeff (k + 1)) hVM
      rw [coeff_succ_X_mul, coeff_derivative] at h1 h2
      refine exAA_uf_natCast_mul_cancel (k + 1) (by omega) _ _ ?_
      push_cast
      linear_combination h1 - h2 + hsum

/-! ### The cluster product and its logarithmic derivative -/

/-- The cluster product `W_n = ∏_{T₀ ∈ normClusters n} ∏_{T' ⊆ T₀} P(T')^{(-1)^{|T₀ \ T'|}}`, an
integer power series which agrees with `exp f` up to order `n`. -/
noncomputable def exAE_cl_W (n : ℕ) : PowerSeries (Polynomial ℤ) :=
  ∏ T₀ ∈ normClusters n, ∏ T' ∈ T₀.powerset,
    exAE_cl_signPow (exAE_cl_P T') (T₀ \ T').card

/-- The logarithmic derivative
`L_n = Σ_{T₀ ∈ normClusters n} Σ_{T' ⊆ T₀} (-1)^{|T₀ \ T'|} X P(T')' / P(T')` of `W_n`. -/
noncomputable def exAE_cl_L (n : ℕ) : PowerSeries (Polynomial ℤ) :=
  ∑ T₀ ∈ normClusters n, ∑ T' ∈ T₀.powerset,
    (-1) ^ (T₀ \ T').card * (X * d⁄dX (exAE_cl_P T') * invOfUnit (exAE_cl_P T') 1)

/-- The cluster product `W_n` has constant coefficient `1`. -/
theorem exAE_cl_W_constantCoeff (n : ℕ) : constantCoeff (exAE_cl_W n) = 1 := by
  rw [exAE_cl_W, map_prod]
  refine Finset.prod_eq_one fun T₀ _ ↦ ?_
  rw [map_prod]
  exact Finset.prod_eq_one fun T' _ ↦
    exAE_cl_signPow_constantCoeff _ (exAE_cl_P_constantCoeff T') _

/-- `L_n` is a logarithmic derivative of `W_n`: `X W_n' = W_n L_n`. -/
theorem exAE_cl_W_logDeriv (n : ℕ) : exAE_cl_IsLogDeriv (exAE_cl_W n) (exAE_cl_L n) := by
  unfold exAE_cl_W exAE_cl_L
  refine exAE_cl_logDeriv_prod _ _ _ fun T₀ _ ↦ exAE_cl_logDeriv_prod _ _ _ fun T' _ ↦ ?_
  exact exAE_cl_signPow_logDeriv _ (exAE_cl_P_constantCoeff T') _

/-! ### Comparison with the formal logarithms over `ℚ[y]` -/

/-- The logarithm `log P(T)` over `ℚ[y]`, as a power series in `μ`. -/
noncomputable def exAE_cl_Lg (T : Finset Site) : PowerSeries (Polynomial ℚ) :=
  (log (Polynomial ℚ)).subst
    ((exAE_cl_P T).map (Polynomial.mapRingHom (Int.castRingHom ℚ)) - 1)

/-- Over `ℚ[y]` the logarithmic derivative `X P(T)' / P(T)` is `X (log P(T))'`. -/
theorem exAE_cl_map_logDeriv (T : Finset Site) :
    (X * d⁄dX (exAE_cl_P T) * invOfUnit (exAE_cl_P T) 1).map
        (Polynomial.mapRingHom (Int.castRingHom ℚ)) = X * d⁄dX (exAE_cl_Lg T) := by
  have hcc : constantCoeff ((exAE_cl_P T).map (Polynomial.mapRingHom (Int.castRingHom ℚ))) =
      1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      exAE_cl_P_constantCoeff, map_one]
  have h := cubAG_nw_deriv_log_mul _ hcc
  have hinv := congrArg (PowerSeries.map (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    (mul_invOfUnit (exAE_cl_P T) 1 (by rw [exAE_cl_P_constantCoeff, Units.val_one]))
  rw [map_mul, map_one] at hinv
  rw [map_mul, map_mul, map_X, ← exAE_cl_derivative_map, exAE_cl_Lg]
  linear_combination
    (-(X * (invOfUnit (exAE_cl_P T) 1).map (Polynomial.mapRingHom (Int.castRingHom ℚ)))) * h +
    (X * d⁄dX ((log (Polynomial ℚ)).subst
      ((exAE_cl_P T).map (Polynomial.mapRingHom (Int.castRingHom ℚ)) - 1) :
        PowerSeries (Polynomial ℚ))) * hinv

/-- The coefficient of `μ^k y^m` in `log Ξ(T)` is `Σ_{j ≤ k} [log]_j [μ^k y^m] (Ξ(T) - 1)^j`,
with `Ξ(T)` as a rational polynomial. -/
theorem exAE_cl_coeff_log (T : Finset Site) (k m : ℕ) :
    MvPowerSeries.coeff (lowT_mono k m) (isoFldM_log T) =
      ∑ j ∈ Finset.range (k + 1), coeff j (log ℚ) *
        ((MvPolynomial.map (Int.castRingHom ℚ) (isoFldM_poly T) - 1) ^ j).coeff
          (lowT_mono k m) := by
  have hcoe : ∀ (j : ℕ) (e : Fin 2 →₀ ℕ),
      MvPowerSeries.coeff e ((isoFldM_ser T - 1) ^ j) =
        ((MvPolynomial.map (Int.castRingHom ℚ) (isoFldM_poly T) - 1) ^ j).coeff e := by
    intro j e
    have h : ((isoFldM_ser T - 1) ^ j : MvPowerSeries (Fin 2) ℚ) =
        (((MvPolynomial.map (Int.castRingHom ℚ) (isoFldM_poly T) - 1) ^ j :
          MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) := by
      rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_pow, map_sub, map_one,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply]
      rfl
    rw [h, MvPolynomial.coeff_coe]
  rw [isoFldM_coeff_log, lowTM_degree_eq, lowTM_mono_zero, lowTM_mono_one]
  simp only [hcoe, smul_eq_mul]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j _ hj ↦ ?_
  by_cases h : ((MvPolynomial.map (Int.castRingHom ℚ) (isoFldM_poly T) - 1) ^ j).coeff
      (lowT_mono k m) = 0
  · rw [h, mul_zero]
  · rw [← hcoe] at h
    have h2 := (isoFldY_le_of_coeff_pow_ne_zero T j _ h).1
    rw [lowTM_mono_zero] at h2
    exact absurd (Finset.mem_range.2 (by omega)) hj

/-- The coefficient of `μ^k y^m` in `log P(T)` over `ℚ[y]` is the coefficient of `μ^k y^m` in the
formal logarithm `log Ξ(T)` of the library. -/
theorem exAE_cl_coeff_Lg (T : Finset Site) (k m : ℕ) :
    (coeff k (exAE_cl_Lg T)).coeff m =
      MvPowerSeries.coeff (lowT_mono k m) (isoFldM_log T) := by
  have hPQ : (exAE_cl_P T).map (Polynomial.mapRingHom (Int.castRingHom ℚ)) - 1 =
      exAE_cl_theta ℚ (MvPolynomial.map (Int.castRingHom ℚ) (isoFldM_poly T) - 1) := by
    rw [exAE_cl_P, exAE_cl_theta_map, map_sub, map_one]
  have hY : constantCoeff
      (exAE_cl_theta ℚ (MvPolynomial.map (Int.castRingHom ℚ) (isoFldM_poly T) - 1)) = 0 := by
    rw [← hPQ, map_sub, map_one, sub_eq_zero, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, exAE_cl_P_constantCoeff, map_one]
  rw [exAE_cl_Lg, hPQ, coeff_subst' (HasSubst.of_constantCoeff_zero' hY),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1)) fun j hj ↦ ?_]
  · rw [Polynomial.finsetSum_coeff, exAE_cl_coeff_log]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, ← map_pow, ← map_log (algebraMap ℚ (Polynomial ℚ)), coeff_map,
      ← Polynomial.C_eq_algebraMap, Polynomial.coeff_C_mul, exAE_cl_theta_coeff]
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra hj2
    apply hj
    rw [coeff_of_lt_order (φ := (exAE_cl_theta ℚ
      (MvPolynomial.map (Int.castRingHom ℚ) (isoFldM_poly T) - 1)) ^ j) k, smul_zero]
    exact lt_of_lt_of_le (by exact_mod_cast (by omega : k < j))
      (le_order_pow_of_constantCoeff_eq_zero j hY)

/-- The coefficient of `μ^k y^m` of the image of `L_n` over `ℚ[y]` is `k` times the sum over the
normalised clusters `T₀ ∈ normClusters n` of the coefficients of `μ^k y^m` in the cluster weights
`w(T₀)`. -/
theorem exAE_cl_coeff_L_map (n k m : ℕ) :
    (coeff k ((exAE_cl_L n).map (Polynomial.mapRingHom (Int.castRingHom ℚ)))).coeff m =
      (k : ℚ) * ∑ T₀ ∈ normClusters n, MvPowerSeries.coeff (lowT_mono k m) (isoFldM_w T₀) := by
  rw [exAE_cl_L, map_sum, map_sum, Polynomial.finsetSum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T₀ _ ↦ ?_
  rw [map_sum, map_sum, Polynomial.finsetSum_coeff, isoFldM_w, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T' _ ↦ ?_
  rw [map_mul, exAE_cl_map_logDeriv, map_pow, map_neg, map_one, map_smul, smul_eq_mul]
  rcases Nat.even_or_odd (T₀ \ T').card with hc | hc
  · rw [hc.neg_one_pow, hc.neg_one_pow, one_mul, one_mul, exAE_cl_coeff_X_mul_derivative,
      Polynomial.coeff_natCast_mul, exAE_cl_coeff_Lg]
  · rw [hc.neg_one_pow, hc.neg_one_pow, neg_one_mul, neg_one_mul, map_neg, Polynomial.coeff_neg,
      exAE_cl_coeff_X_mul_derivative, Polynomial.coeff_natCast_mul, exAE_cl_coeff_Lg, mul_neg]

/-! ### The cluster expansion of the formal reduced pressure -/

/-- A normalised cluster of extent `< n` whose cluster weight has a nonzero `μ^k y^m` term is a
normalised cluster of extent `< k`: it contains, for each direction, a site with coordinate `0`,
and any two of its sites differ by less than `k` in each coordinate. -/
theorem exAE_cl_mem_normClusters {n k m : ℕ} {T₀ : Finset Site} (hT : T₀ ∈ normClusters n)
    (hne : MvPowerSeries.coeff (lowT_mono k m) (isoFldM_w T₀) ≠ 0) : T₀ ∈ normClusters k := by
  rw [normClusters, Finset.mem_filter, Finset.mem_powerset] at hT ⊢
  refine ⟨fun x hx ↦ ?_, hT.2⟩
  rw [mem_box]
  intro d
  obtain ⟨y, hy, hy0⟩ := hT.2 d
  have hext := isoFldM_w_extent T₀ _ hne d x y hx hy
  rw [lowTM_mono_zero, hy0, sub_zero, abs_lt] at hext
  exact ⟨((mem_box.1 (hT.1 hx)) d).1, hext.2⟩

/-- **Cluster expansion at a fixed order.** For `k ≤ n` the coefficient of `μ^k y^m` in the
formal reduced pressure is the sum over all normalised clusters `T₀ ∈ normClusters n` of the
coefficients of `μ^k y^m` in the cluster weights `w(T₀)`. -/
theorem exAE_cl_sum_normClusters (n k m : ℕ) (hk : k ≤ n) :
    ∑ T₀ ∈ normClusters n, MvPowerSeries.coeff (lowT_mono k m) (isoFldM_w T₀) =
      MvPowerSeries.coeff (lowT_mono k m) isoFld_freeEnergy := by
  rw [isoFldM_coeff_freeEnergy, isoFldM_lim, lowTM_mono_zero]
  symm
  refine Finset.sum_subset (fun T hT ↦ ?_) fun T hT hT2 ↦ ?_
  · rw [normClusters, Finset.mem_filter, Finset.mem_powerset] at hT ⊢
    refine ⟨fun x hx ↦ ?_, hT.2⟩
    have h := mem_box.1 (hT.1 hx)
    rw [mem_box]
    intro d
    exact ⟨(h d).1, lt_of_lt_of_le (h d).2 (by exact_mod_cast hk)⟩
  · by_contra hne
    exact hT2 (exAE_cl_mem_normClusters hT hne)

/-- The coefficient of `y^m` in the image of `q_k` over `ℚ` is `-k [μ^k y^m] f`, where `f` is the
formal reduced pressure. -/
theorem exAE_cl_q_coeff (k m : ℕ) :
    ((exAE_q k).map (Int.castRingHom ℚ)).coeff m =
      -(k : ℚ) * MvPowerSeries.coeff (lowT_mono k m) isoFld_freeEnergy := by
  rw [exAE_q_map, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, isoFld_fieldCoeff,
    Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  by_cases hm : m ∈ Finset.range (3 * k + 1)
  · simp only [hm, ↓reduceIte]
  · simp only [hm, ↓reduceIte]
    rw [isoFld_coeff_eq_zero_of_lt k m (by rw [Finset.mem_range] at hm; omega)]

/-- Up to order `n`, the image of `L_n` over `ℚ[y]` is the logarithmic derivative
`-Σ_{k ≥ 1} q_k μ^k` of `exp(-Σ q_k μ^k / k)`. -/
theorem exAE_cl_coeff_L_eq (n k : ℕ) (hk : k ≤ n) :
    coeff k ((exAE_cl_L n).map (Polynomial.mapRingHom (Int.castRingHom ℚ))) =
      coeff k (-(PowerSeries.mk fun j : ℕ ↦
        if j = 0 then 0 else (exAE_q j).map (Int.castRingHom ℚ))) := by
  ext m
  rw [exAE_cl_coeff_L_map, exAE_cl_sum_normClusters n k m hk, map_neg, coeff_mk,
    Polynomial.coeff_neg]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, Nat.cast_zero, zero_mul, Polynomial.coeff_zero, neg_zero]
  · simp only [hk0, ↓reduceIte]
    rw [exAE_cl_q_coeff]
    ring

/-- Up to order `n`, the image of the cluster product `W_n` over `ℚ[y]` is
`exp(-Σ_{k ≥ 1} q_k μ^k / k)`. -/
theorem exAE_cl_W_coeff (n k : ℕ) (hk : k ≤ n) :
    coeff k ((exAE_cl_W n).map (Polynomial.mapRingHom (Int.castRingHom ℚ))) =
      coeff k (exAA_expNeg fun m : ℕ ↦ (exAE_q m).map (Int.castRingHom ℚ)) := by
  refine exAE_cl_trunc_unique _ _
    ((exAE_cl_L n).map (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    (-(PowerSeries.mk fun j : ℕ ↦ if j = 0 then 0 else (exAE_q j).map (Int.castRingHom ℚ))) n
    ?_ (exAA_expNeg_constantCoeff _) ?_ ?_ (fun j hj ↦ exAE_cl_coeff_L_eq n j hj) k hk
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      exAE_cl_W_constantCoeff, map_one]
  · have h := congrArg (PowerSeries.map (Polynomial.mapRingHom (Int.castRingHom ℚ)))
      (exAE_cl_W_logDeriv n)
    rw [map_mul, map_mul, map_X, ← exAE_cl_derivative_map] at h
    exact h
  · unfold exAE_cl_IsLogDeriv
    rw [exAA_expNeg_derivative, mul_neg]


/-- **Integrality of `exp(-Σ q_m μ^m/m)`.** There is a power series `W` over `ℤ[y]` with constant
coefficient `1` whose image over `ℚ[y]` is `exp(-Σ_{m ≥ 1} q_m μ^m / m)`. -/
theorem exAE_expq_integral :
    ∃ W : PowerSeries (Polynomial ℤ), PowerSeries.constantCoeff W = 1 ∧
      W.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) =
        exAA_expNeg (fun m : ℕ ↦ (exAE_q m).map (Int.castRingHom ℚ)) := by
  refine ⟨PowerSeries.mk fun k ↦ coeff k (exAE_cl_W k), ?_, PowerSeries.ext fun k ↦ ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_zero_eq_constantCoeff_apply,
      exAE_cl_W_constantCoeff]
  · rw [coeff_map, coeff_mk, ← coeff_map, exAE_cl_W_coeff k k le_rfl]

end Ising3D
