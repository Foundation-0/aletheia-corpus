import Ising.Shared.Isotropic.Extraction.Definitions
import Ising.Shared.Isotropic.Lemmas.Main
import Ising.Shared.Theta.Integrality.Main

/-!
# The theta tower in the coordinate `x`: integrality and the gauge factor

The manuscript's model of the theta tower: `Ω = F₂((x))` over `F₂(x)`, the point `q₀ = Δ⁻¹`
(`combI2_q0`, `Δ(q) = q Θ(q)⁸`), the theta elements `u_{l,r} = u_{l,r}(q₀)` and the theta fields
`K_d = thetaTowerField combI2_q0 n` (`d = 2ⁿ`).

* `combI2_q0_spec_aux`: `q₀(0) = 0`, `Δ(q₀) = x`, `q₀ ≠ 0`; `combI2_x_eq`: `x = z¹` in `Ω`;
  `combI2_psi_eq`: `ψ = E(q₀)⁻³`;
* the ring `combI2_Rx` (integral closure of `F₂[x, x⁻¹]`): closed under roots of monic quadratics
  and square roots, contains `x⁻¹`;
* `combI2_U_int`: `u_{l,r}` is integral over `F₂[x]` (induction through the monic quadratic
  `u_{l+1,r}² + u_{l,r} u_{l+1,r} + x^{4^l} u_{l,2^{l+1}-r}² = 0`) and `u_{l,r}⁻¹ ∈ R_x` (sibling
  product `u_{l+1,r} u_{l+1,2^{l+2}-r} = x^{4^l} u_{l,2^{l+1}-r}²`);
* `combI2_V_Rx`: `V_d(q₀)^{±1} ∈ R_x` (from `V_d^d ∏_r u_{2d-r}^{r²} = x^{A_d}` and square roots);
* `combI2_V_mem`: `V_d(q₀) ∈ K_d` (`lem:sep`: `K_d` is algebraic, so closed under square roots);
* `combI2_gauge_identity_aux`: `D(q₀)⁷ = E(q₀)^{μ_d} V_d(q₀) T_d(q₀)^{-8d}`.
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

/-! ## The point `q₀` -/

/-- `Δ(q) = q + O(q²)`. -/
theorem combI2_Delta_coeff_one : coeff 1 combI2_Delta = 1 := by
  rw [combI2_Delta, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff_apply, map_pow, thetaTowerField_jacobi_constantCoeff, one_pow]

/-- `Δ(0) = 0`. -/
theorem combI2_Delta_constantCoeff : constantCoeff combI2_Delta = 0 := by
  rw [combI2_Delta, map_mul, constantCoeff_X, zero_mul]

/-- **The point `q₀`**: `q₀(0) = 0`, `Δ(q₀(x)) = x` and `q₀ ≠ 0`. -/
theorem combI2_q0_spec_aux :
    constantCoeff combI2_q0 = 0 ∧ modTwoComp combI2_Delta combI2_q0 = X ∧ combI2_q0 ≠ 0 := by
  have hu : IsUnit (coeff 1 combI2_Delta) := by
    rw [combI2_Delta_coeff_one]
    exact isUnit_one
  have hS : combI2_q0 = combI2_Delta.substInvOfIsUnit hu := by
    rw [combI2_q0]
    simp only [hu, ↓reduceDIte]
  have h0 : constantCoeff combI2_q0 = 0 := by rw [hS, constantCoeff_substInvOfIsUnit]
  have h1 : modTwoComp combI2_Delta combI2_q0 = X := by
    rw [hS, modTwoComp]
    exact subst_substInvOfIsUnit_right combI2_Delta combI2_Delta_constantCoeff hu
  refine ⟨h0, h1, fun h ↦ ?_⟩
  rw [h, modTwoComp, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (map_zero _))] at h1
  have h2 := congrArg (coeff 1) h1
  rw [coeff_X] at h2
  simp only [↓reduceIte] at h2
  have h3 : (PowerSeries.substAlgHom (HasSubst.of_constantCoeff_zero'
      (map_zero (constantCoeff (R := ZMod 2))))) combI2_Delta =
      C (constantCoeff combI2_Delta) := by
    rw [coe_substAlgHom, ← map_zero (C (R := ZMod 2)), ← rescale_zero_apply, rescale_eq_subst]
    simp
  rw [h3, coeff_C] at h2
  simp at h2

/-- The coordinate: `x = z¹` in `Ω`. -/
theorem combI2_x_eq : combI2_x = HahnSeries.single (1 : ℤ) (1 : ZMod 2) := by
  rw [combI2_x, IsScalarTower.algebraMap_apply 𝔸 𝔽 Ω, RatFunc.algebraMap_X, modTwo_algebraMap_X]

/-- `x` through `F₂(x)`. -/
theorem combI2_x_eq_aux : combI2_x = algebraMap 𝔽 Ω RatFunc.X := by
  rw [combI2_x_eq, modTwo_algebraMap_X]

/-- `x ≠ 0`. -/
theorem combI2_x_ne_zero : combI2_x ≠ 0 := by
  rw [combI2_x_eq]
  exact HahnSeries.single_ne_zero one_ne_zero

/-- `x` is the image of the power series `X`. -/
theorem combI2_x_coe : HahnSeries.ofPowerSeries ℤ (ZMod 2) X = combI2_x := by
  rw [combI2_x_eq, HahnSeries.ofPowerSeries_X]

/-- `Δ(q₀) = x` in `Ω`. -/
theorem combI2_Delta_q0 :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) combI2_q0) =
      combI2_x := by
  rw [← combI2_Delta, combI2_q0_spec_aux.2.1, combI2_x_coe]

/-- **`ψ = E(q₀)⁻³`**: the definition `ψ = Θ(q₀)⁻¹` agrees with the manuscript's, since
`E³ = Θ` modulo two (`modTwo_jacobi`). -/
theorem combI2_psi_eq : combI2_psi = (modTwoComp modTwoEta combI2_q0)⁻¹ ^ 3 := by
  have hq0 := combI2_q0_spec_aux.1
  have hc : ∀ f, modTwoComp f combI2_q0 = modTwoSubstHom combI2_q0 hq0 f :=
    fun f ↦ (modTwoSubstHom_apply _ _ f).symm
  have hE : constantCoeff (modTwoComp modTwoEta combI2_q0) = 1 := by
    rw [modTwoGauge_comp_constantCoeff _ _ hq0]
    exact thetaTowerProd_constantCoeff _
  have hE0 : constantCoeff (modTwoComp modTwoEta combI2_q0) ≠ 0 := by
    rw [hE]
    exact one_ne_zero
  rw [combI2_psi, ← modTwo_jacobi, hc, map_pow, ← hc]
  refine (PowerSeries.inv_eq_iff_mul_eq_one (by rw [map_pow]; exact pow_ne_zero 3 hE0)).mpr ?_
  rw [← mul_pow, mul_comm, PowerSeries.mul_inv_cancel _ hE0, one_pow]

/-! ## The ring `R_x` -/

/-- `x` is integral over `F₂[x]`. -/
theorem combI2_x_isIntegral : IsIntegral 𝔸 combI2_x := isIntegral_algebraMap

/-- Membership in `R_x`. -/
theorem combI2_mem_Rx {f : Ω} : f ∈ combI2_Rx ↔ ∃ k : ℕ, IsIntegral 𝔸 (combI2_x ^ k * f) :=
  Iff.rfl

/-- Integral elements lie in `R_x`. -/
theorem combI2_Rx_of_isIntegral {f : Ω} (hf : IsIntegral 𝔸 f) : f ∈ combI2_Rx :=
  ⟨0, by rw [pow_zero, one_mul]; exact hf⟩

/-- `x⁻¹ ∈ R_x`. -/
theorem combI2_x_inv_mem : combI2_x⁻¹ ∈ combI2_Rx :=
  ⟨1, by rw [pow_one, mul_inv_cancel₀ combI2_x_ne_zero]; exact isIntegral_one⟩

/-- `R_x` is closed under roots of monic quadratics. -/
theorem combI2_Rx_root {u g c : Ω} (hg : g ∈ combI2_Rx) (hc : c ∈ combI2_Rx)
    (h : u ^ 2 + g * u + c = 0) : u ∈ combI2_Rx := by
  obtain ⟨k, hk⟩ := hg
  obtain ⟨l, hl⟩ := hc
  have hπ := combI2_x_isIntegral
  refine ⟨k + l, artTowerC4I_isIntegral_root (g := combI2_x ^ (k + l) * g)
    (c := combI2_x ^ (2 * (k + l)) * c) ?_ ?_ ?_⟩
  · have e : combI2_x ^ (k + l) * g = combI2_x ^ l * (combI2_x ^ k * g) := by ring
    rw [e]
    exact (hπ.pow l).mul hk
  · have e : combI2_x ^ (2 * (k + l)) * c = combI2_x ^ (2 * k + l) * (combI2_x ^ l * c) := by
      ring
    rw [e]
    exact (hπ.pow _).mul hl
  · linear_combination combI2_x ^ (2 * (k + l)) * h

/-- `R_x` is closed under square roots. -/
theorem combI2_Rx_sq {f : Ω} (h : f ^ 2 ∈ combI2_Rx) : f ∈ combI2_Rx :=
  combI2_Rx_root (zero_mem _) h (by linear_combination f ^ 2 * artTowerC4I_two)

/-- `R_x` is closed under `2^k`-th roots. -/
theorem combI2_Rx_pow2 (k : ℕ) {f : Ω} (h : f ^ 2 ^ k ∈ combI2_Rx) : f ∈ combI2_Rx := by
  induction k with
  | zero => rwa [pow_zero, pow_one] at h
  | succ k ih =>
    refine ih (combI2_Rx_sq ?_)
    rwa [← pow_mul, ← pow_succ]

/-- Membership of `f` and `f⁻¹` in `R_x` with a common exponent. -/
theorem combI2_Rx_common {f : Ω} (h1 : f ∈ combI2_Rx) (h2 : f⁻¹ ∈ combI2_Rx) :
    ∃ k : ℕ, IsIntegral 𝔸 (combI2_x ^ k * f) ∧ IsIntegral 𝔸 (combI2_x ^ k * f⁻¹) := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  refine ⟨k + l, ?_, ?_⟩
  · rw [pow_add, mul_comm (combI2_x ^ k), mul_assoc]
    exact (combI2_x_isIntegral.pow l).mul hk
  · rw [pow_add, mul_assoc]
    exact (combI2_x_isIntegral.pow k).mul hl

/-! ## Integrality of the theta elements -/

/-- **Theta elements in the coordinate `x`**: `u_{l,r}` is integral over `F₂[x]`, `u_{l,r} ≠ 0`
and `u_{l,r}⁻¹ ∈ R_x`. -/
theorem combI2_U_int (l : ℕ) {r : ℤ} (hr : Odd r) :
    IsIntegral 𝔸 (thetaTowerU combI2_q0 l r) ∧ thetaTowerU combI2_q0 l r ≠ 0 ∧
      (thetaTowerU combI2_q0 l r)⁻¹ ∈ combI2_Rx := by
  obtain ⟨hq0, -, hq0ne⟩ := combI2_q0_spec_aux
  induction l generalizing r with
  | zero =>
    rw [artTowerC4I_U_zero _ hq0 hr, inv_one]
    exact ⟨isIntegral_one, one_ne_zero, one_mem _⟩
  | succ l ih =>
    have hodd2 : ∀ r : ℤ, Odd r → Odd (2 ^ (l + 1) - r) := fun r hr ↦
      Even.sub_odd (Even.pow_of_ne_zero even_two (by omega)) hr
    have hint : ∀ r : ℤ, Odd r → IsIntegral 𝔸 (thetaTowerU combI2_q0 (l + 1) r) := by
      intro r hr
      have hq := thetaTowerField_U_quadratic _ hq0 l r hr
      rw [combI2_Delta_q0] at hq
      exact artTowerC4I_isIntegral_root (ih hr).1
        ((combI2_x_isIntegral.pow _).mul ((ih (hodd2 r hr)).1.pow 2)) hq
    refine ⟨hint r hr, artTower_U_ne_zero _ hq0 hq0ne (l + 1) hr, ?_⟩
    have hsib := artTowerC4_U_sibling_mul _ hq0 l hr
    rw [combI2_Delta_q0] at hsib
    have hr' : Odd ((2 : ℤ) ^ (l + 2) - r) :=
      Even.sub_odd (Even.pow_of_ne_zero even_two (by omega)) hr
    have hu'0 := artTower_U_ne_zero _ hq0 hq0ne (l + 1) hr'
    have e : (thetaTowerU combI2_q0 (l + 1) r)⁻¹ =
        thetaTowerU combI2_q0 (l + 1) (2 ^ (l + 2) - r) *
          ((combI2_x⁻¹) ^ (4 ^ l) * ((thetaTowerU combI2_q0 l (2 ^ (l + 1) - r))⁻¹) ^ 2) := by
      calc (thetaTowerU combI2_q0 (l + 1) r)⁻¹ =
            thetaTowerU combI2_q0 (l + 1) (2 ^ (l + 2) - r) *
              (thetaTowerU combI2_q0 (l + 1) r *
                thetaTowerU combI2_q0 (l + 1) (2 ^ (l + 2) - r))⁻¹ := by
            field_simp
        _ = _ := by rw [hsib, mul_inv, inv_pow, inv_pow]
    rw [e]
    exact mul_mem (combI2_Rx_of_isIntegral (hint _ hr'))
      (mul_mem (pow_mem combI2_x_inv_mem _) (pow_mem (ih (hodd2 r hr)).2.2 2))

/-! ## The gauge factor -/

/-- `V_d(q₀)` as a Laurent series. -/
theorem combI2_V_ne_zero (n : ℕ) :
    ((modTwoComp (thetaTowerV n) combI2_q0 : (ZMod 2)⟦X⟧) : Ω) ≠ 0 :=
  thetaTowerField_comp_ne_zero _ combI2_q0_spec_aux.1 _ (by
    rw [modTwoGauge_V_constantCoeff]
    exact one_ne_zero)

/-- **`V_d(q₀)^{±1} ∈ R_x`**: the divisor of `V_d` is supported above `x = 0, ∞`. -/
theorem combI2_V_Rx (n : ℕ) :
    ((modTwoComp (thetaTowerV n) combI2_q0 : (ZMod 2)⟦X⟧) : Ω) ∈ combI2_Rx ∧
      ((modTwoComp (thetaTowerV n) combI2_q0 : (ZMod 2)⟦X⟧) : Ω)⁻¹ ∈ combI2_Rx := by
  have hq0 := combI2_q0_spec_aux.1
  have h := modTwoGauge_pow_eq combI2_q0 hq0 n
  rw [combI2_Delta_q0] at h
  set V : Ω := ((modTwoComp (thetaTowerV n) combI2_q0 : (ZMod 2)⟦X⟧) : Ω) with hV
  set P : Ω := ∏ r ∈ thetaTowerOdd n,
    thetaTowerU combI2_q0 n ((2 ^ (n + 1) - r : ℕ) : ℤ) ^ (r ^ 2) with hP
  have hu : ∀ r ∈ thetaTowerOdd n, Odd (((2 ^ (n + 1) - r : ℕ) : ℤ)) :=
    fun r hr ↦ artTowerC4I_odd_sub n r hr
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr ↦
    pow_ne_zero _ (combI2_U_int n (hu r hr)).2.1
  have hPR : P ∈ combI2_Rx := prod_mem fun r hr ↦
    pow_mem (combI2_Rx_of_isIntegral (combI2_U_int n (hu r hr)).1) _
  have hPinv : P⁻¹ ∈ combI2_Rx := by
    rw [hP, ← Finset.prod_inv_distrib]
    exact prod_mem fun r hr ↦ by rw [← inv_pow]; exact pow_mem (combI2_U_int n (hu r hr)).2.2 _
  have hV0 : V ≠ 0 := combI2_V_ne_zero n
  have e1 : V ^ 2 ^ n = combI2_x ^ thetaTowerA n * P⁻¹ := by
    rw [← h, mul_assoc, mul_inv_cancel₀ hP0, mul_one]
  have e2 : (V⁻¹) ^ 2 ^ n = (combI2_x⁻¹) ^ thetaTowerA n * P := by
    rw [inv_pow, e1, mul_inv, inv_inv, inv_pow]
  refine ⟨combI2_Rx_pow2 n ?_, combI2_Rx_pow2 n ?_⟩
  · rw [e1]
    exact mul_mem (pow_mem (combI2_Rx_of_isIntegral combI2_x_isIntegral) _) hPinv
  · rw [e2]
    exact mul_mem (pow_mem combI2_x_inv_mem _) hPR

/-- The theta field `K_d` in the coordinate `x` is algebraic over `F₂(x)`. -/
instance combI2_K_algebraic (n : ℕ) : Algebra.IsAlgebraic 𝔽 (thetaTowerField combI2_q0 n) := by
  rw [thetaTowerField]
  refine IntermediateField.isAlgebraic_adjoin fun u hu ↦ ?_
  obtain ⟨l, -, r, hr, rfl⟩ := hu
  have hr' : Odd (r : ℤ) := by
    have := ((thetaTowerField_mem_odd l r).mp hr).2
    exact_mod_cast this
  exact (combI2_U_int l hr').1.tower_top

/-- `x ∈ K_d`. -/
theorem combI2_x_mem (n : ℕ) : combI2_x ∈ thetaTowerField combI2_q0 n := by
  rw [combI2_x_eq_aux]
  exact IntermediateField.algebraMap_mem _ _

/-- **`V_d(q₀) ∈ K_d`** (`lem:sep`: `V_d^d ∈ K_d` and `K_d` is closed under square roots). -/
theorem combI2_V_mem (n : ℕ) :
    ((modTwoComp (thetaTowerV n) combI2_q0 : (ZMod 2)⟦X⟧) : Ω) ∈ thetaTowerField combI2_q0 n := by
  obtain ⟨hq0, -, hq0ne⟩ := combI2_q0_spec_aux
  refine combI_pow_two_pow_mem n (modTwoGauge_pow_mem combI2_q0 hq0 hq0ne n _ ?_ ?_)
  · rw [combI2_Delta_q0]
    exact combI2_x_mem n
  · intro r hr
    exact IntermediateField.subset_adjoin _ _ ⟨n, le_refl n, r, hr, rfl⟩

/-- **`eq:Dgauge` in the coordinate `x`**: `D(q₀)⁷ = E(q₀)^{μ_d} V_d(q₀) (T_d(q₀)⁻¹)^{8d}`. -/
theorem combI2_gauge_identity_aux (n : ℕ) :
    modTwoComp modTwoD combI2_q0 ^ 7 =
      modTwoComp modTwoEta combI2_q0 ^ thetaTowerMu n * modTwoComp (thetaTowerV n) combI2_q0 *
        (modTwoComp (thetaTowerT n) combI2_q0)⁻¹ ^ (8 * 2 ^ n) := by
  have hq0 := combI2_q0_spec_aux.1
  set φ := modTwoSubstHom combI2_q0 hq0 with hφ
  have hc : ∀ f, modTwoComp f combI2_q0 = φ f := fun f ↦ (modTwoSubstHom_apply _ _ f).symm
  have hE1 : constantCoeff modTwoEta = 1 := thetaTowerProd_constantCoeff _
  have hT1 : constantCoeff (thetaTowerT n) = 1 := thetaTowerProd_constantCoeff _
  have hE : φ modTwoEta * φ modTwoEta⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel _ (by rw [hE1]; exact one_ne_zero), map_one]
  have hT0 : constantCoeff (φ (thetaTowerT n)) ≠ 0 := by
    rw [← hc, modTwoGauge_comp_constantCoeff _ _ hq0, hT1]
    exact one_ne_zero
  have hT : φ (thetaTowerT n) * (φ (thetaTowerT n))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hT0
  rw [hc, hc, hc, hc, thetaTowerV, map_mul, map_mul, map_pow, map_pow, map_pow]
  calc φ modTwoD ^ 7
      = φ modTwoD ^ 7 * (φ modTwoEta * φ modTwoEta⁻¹) ^ thetaTowerMu n *
          (φ (thetaTowerT n) * (φ (thetaTowerT n))⁻¹) ^ (8 * 2 ^ n) := by
        rw [hE, hT, one_pow, one_pow, mul_one, mul_one]
    _ = _ := by ring

end Ising3D
