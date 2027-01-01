import Ising.Shared.Theta.Valuations.BaseBound
import Ising.Shared.Theta.Poles.Coord

/-!
# Stage C4': high poles of the cleared jets (Proposition 6.3 of the article)

For `N = 2ⁿ = 8d`, `d = 2^m ≥ 4`, some cleared jet `S_j`, `1 ≤ j < N`, has
`deg N_{L_N/F₂(y)}(S_j) > (4d+3) j N` (`artTowerC4_high_pole`). The proof follows the article in
the additive increment `t` (`ν(f) = f(y+t)/f(y)`), with the valuation `v = -deg N` of the unique
place of `L_N` above `y = ∞` (`artIndep_infty_valuation`, stage C3; all pole bounds below are in
these norm units, where `y` has pole `N`):

* if every `S_j` had pole at most `(4d+3) j N`, the jets of `U` would have slope `σN`,
  `σ = 4d + 1` (`S_j = [y(1+y)]^j a_j(U)`); by the base bound at level `m`
  (`artIndep_basebound`, transferred to `L_N` by the norm tower `artTowerC4_norm_tower`) so would
  the jets of the gauge factor `Q ∈ L_d`, hence (gauge relation, odd roots) those of `Ỹ`;
* `τ̃ = ν(s̃) - 1 = (1 + t/y)(1 + t/(1+y))³ ν(Ỹ)^{-8} - 1` has linear coefficient `1/(y(1+y))`
  and `[t^k] τ̃` has pole at most `-2N + γ(k - 1)`, `γ = (8σ + 2)N/7`;
* the chain rule `ν(Ỹ) = C̃(τ̃)` then gives pole `C̃_j ≤ (γ + 2N) j` (the article's weight bound
  `8/7`), the Lucas inversion gives pole `ũ_{n,r} ≤ (γ + 2N)(N - 1)`, while the theta product
  formula `Π_r ũ_{n,r} = (y(1+y)³)^{e_n}`, `6 e_n = N³ - N`, forces some pole `≥ 4 e_n`;
  `4 e_n > (γ + 2N)(N - 1)` for `d ≥ 4`, i.e. `2(8d-1)(8d-29)/21 > 0`.
-/

open PowerSeries

namespace Ising3D

/-! ## Norms of rational functions and norm towers -/

/-- `deg (r^k) = k deg r` for rational functions. -/
theorem artTowerC4_intDegree_pow (r : RatFunc (ZMod 2)) (k : ℕ) :
    (r ^ k).intDegree = k * r.intDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hr : r = 0
    · subst hr
      simp
    · rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hr) hr, ih]
      push_cast
      ring

/-- `deg N_{L/F₂(y)}(r) = [L : F₂(y)] deg r` for `r ∈ F₂(y)`. -/
theorem artTowerC4_norm_algebraMap
    (L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) (r : RatFunc (ZMod 2)) :
    (Algebra.norm (RatFunc (ZMod 2)) (algebraMap (RatFunc (ZMod 2)) L r)).intDegree =
      Module.finrank (RatFunc (ZMod 2)) L * r.intDegree := by
  rw [Algebra.norm_algebraMap, artTowerC4_intDegree_pow]

/-- **Norm towers**: for `E ≤ F`, `N_{F/F₂(y)}(x) = N_{E/F₂(y)}(x)^{[F:E]}` for `x ∈ E`, with
`[E : F₂(y)] [F : E] = [F : F₂(y)]` (`Algebra.norm_norm`, `Algebra.norm_algebraMap`). -/
theorem artTowerC4_norm_tower
    {E F : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))} (hEF : E ≤ F) :
    ∃ k : ℕ, Module.finrank (RatFunc (ZMod 2)) E * k = Module.finrank (RatFunc (ZMod 2)) F ∧
      ∀ (x : LaurentSeries (ZMod 2)) (hx : x ∈ E),
        Algebra.norm (RatFunc (ZMod 2)) (⟨x, hEF hx⟩ : F) =
          Algebra.norm (RatFunc (ZMod 2)) (⟨x, hx⟩ : E) ^ k := by
  let iA : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  let iM : Module E F := iA.toModule
  have iT : IsScalarTower (RatFunc (ZMod 2)) E F := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have iF : Module.Free E F := Module.Free.of_divisionRing E F
  refine ⟨Module.finrank E F, Module.finrank_mul_finrank _ _ _, fun x hx ↦ ?_⟩
  rw [← Algebra.norm_norm (S := E)]
  have h : (⟨x, hEF hx⟩ : F) = algebraMap E F ⟨x, hx⟩ := rfl
  rw [h, Algebra.norm_algebraMap, map_pow]

/-- The fields `L_k` are increasing in `k`. -/
theorem artTowerC4_Ly_mono {k l : ℕ} (h : k ≤ l) : artTower_Ly k ≤ artTower_Ly l :=
  IntermediateField.adjoin.mono _ _ _
    (Set.image_mono (Set.Iio_subset_Iio (Nat.pow_le_pow_right two_pos h)))

/-- The degrees of the rational functions used below. -/
theorem artTowerC4_intDegree_one_add_X :
    (1 + RatFunc.X : RatFunc (ZMod 2)).intDegree = 1 := by
  have h : (1 + RatFunc.X : RatFunc (ZMod 2)) =
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (Polynomial.X + Polynomial.C 1) := by
    rw [map_add, RatFunc.algebraMap_X, Polynomial.C_1, map_one, add_comm]
  rw [h, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_add_C]
  rfl

/-- `1 + y ≠ 0` in `F₂(y)`. -/
theorem artTowerC4_one_add_X_ne_zero : (1 + RatFunc.X : RatFunc (ZMod 2)) ≠ 0 := by
  intro h
  have := artTowerC4_intDegree_one_add_X
  rw [h, RatFunc.intDegree_zero] at this
  exact zero_ne_one this

/-! ## The valuation at `y = ∞` in norm form -/

section Infty

variable {L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))}

/-- `v` is the valuation `x ↦ -deg N_{L/F₂(y)}(x)` (the form of `artIndep_infty_valuation`). -/
def artTowerC4_IsInfty (v : AddValuation L (WithTop ℤ)) : Prop :=
  ∀ x : L, x ≠ 0 → v x = ((-(Algebra.norm (RatFunc (ZMod 2)) x).intDegree : ℤ) : WithTop ℤ)

variable {v : AddValuation L (WithTop ℤ)}

/-- A norm-degree bound `deg N(x) ≤ k` is the pole bound `k`. -/
theorem artTowerC4_good_of_norm (hv : artTowerC4_IsInfty v) {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ L) {k : ℤ}
    (h : (Algebra.norm (RatFunc (ZMod 2)) (⟨x, hx⟩ : L)).intDegree ≤ k) :
    artTowerC4_Good v (k : ℚ) x := by
  by_cases h0 : x = 0
  · subst h0
    exact artTowerC4_good_zero _
  · refine ⟨hx, ?_⟩
    rw [hv _ (fun h' ↦ h0 (congrArg Subtype.val h')), Int.ceil_neg, Int.floor_intCast]
    exact WithTop.coe_le_coe.mpr (by omega)

/-- A pole bound for an element of exact valuation `M`: `-k ≤ M`. -/
theorem artTowerC4_good_val_le {x : LaurentSeries (ZMod 2)} (hx : x ∈ L) {M : ℤ}
    (hM : v ⟨x, hx⟩ = (M : WithTop ℤ)) {k : ℚ} (hk : artTowerC4_Good v k x) : -k ≤ M := by
  obtain ⟨hx', h⟩ := hk
  rw [hM] at h
  exact le_trans (Int.le_ceil _) (by exact_mod_cast WithTop.coe_le_coe.mp h)

/-- The valuation of a nonzero rational function: `v(r) = -[L : F₂(y)] deg r`. -/
theorem artTowerC4_val_algebraMap (hv : artTowerC4_IsInfty v) {r : RatFunc (ZMod 2)}
    (hr : r ≠ 0) :
    v ⟨algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) r,
        IntermediateField.algebraMap_mem L r⟩ =
      ((-(Module.finrank (RatFunc (ZMod 2)) L * r.intDegree) : ℤ) : WithTop ℤ) := by
  have h : (⟨algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) r,
      IntermediateField.algebraMap_mem L r⟩ : L) = algebraMap (RatFunc (ZMod 2)) L r := rfl
  have hne : algebraMap (RatFunc (ZMod 2)) L r ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (RatFunc (ZMod 2)) L).injective).mpr hr
  rw [h, hv _ hne, artTowerC4_norm_algebraMap]

end Infty

/-! ## Pole bounds for the rational functions involved -/

section Rat

variable {L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))}
  {v : AddValuation L (WithTop ℤ)}

/-- A nonzero rational function `r` has pole `[L : F₂(y)] deg r`. -/
theorem artTowerC4_good_rat (hv : artTowerC4_IsInfty v) {r : RatFunc (ZMod 2)} (hr : r ≠ 0) :
    artTowerC4_Good v ((Module.finrank (RatFunc (ZMod 2)) L : ℚ) * r.intDegree)
      (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) r) := by
  have h := artTowerC4_good_of_val (IntermediateField.algebraMap_mem L r)
    (artTowerC4_val_algebraMap hv hr)
  convert h using 1
  push_cast
  ring

/-- `y` as a rational function. -/
theorem artTowerC4_single_eq :
    HahnSeries.single (1 : ℤ) (1 : ZMod 2) =
      algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) RatFunc.X :=
  modTwo_algebraMap_X.symm

/-- `1 + y` as a rational function. -/
theorem artTowerC4_one_add_single_eq :
    1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2) =
      algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) (1 + RatFunc.X) := by
  rw [map_add, (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))).map_one,
    modTwo_algebraMap_X]

/-- `y⁻¹` has pole `-N`. -/
theorem artTowerC4_good_y_inv (hv : artTowerC4_IsInfty v) :
    artTowerC4_Good v (-(Module.finrank (RatFunc (ZMod 2)) L : ℚ))
      (HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ := by
  have h := artTowerC4_good_rat (L := L) hv (inv_ne_zero (RatFunc.X_ne_zero (K := ZMod 2)))
  rw [map_inv₀, ← artTowerC4_single_eq, RatFunc.intDegree_inv, RatFunc.intDegree_X] at h
  convert h using 1
  push_cast
  ring

/-- `(1 + y)⁻¹` has pole `-N`. -/
theorem artTowerC4_good_one_add_y_inv (hv : artTowerC4_IsInfty v) :
    artTowerC4_Good v (-(Module.finrank (RatFunc (ZMod 2)) L : ℚ))
      (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ := by
  have h := artTowerC4_good_rat (L := L) hv (inv_ne_zero artTowerC4_one_add_X_ne_zero)
  rw [map_inv₀, ← artTowerC4_one_add_single_eq, RatFunc.intDegree_inv,
    artTowerC4_intDegree_one_add_X] at h
  convert h using 1
  push_cast
  ring

/-- `y` and `y(1+y)` as rational functions, with their degrees. -/
theorem artTowerC4_yy_eq :
    HahnSeries.single (1 : ℤ) (1 : ZMod 2) * (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)) =
      algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) (RatFunc.X * (1 + RatFunc.X)) := by
  rw [map_mul, ← artTowerC4_single_eq, ← artTowerC4_one_add_single_eq]

/-- `y(1+y) ≠ 0` in `F₂(y)`. -/
theorem artTowerC4_yy_ne_zero : (RatFunc.X * (1 + RatFunc.X) : RatFunc (ZMod 2)) ≠ 0 :=
  mul_ne_zero RatFunc.X_ne_zero artTowerC4_one_add_X_ne_zero

/-- `deg y(1+y) = 2`. -/
theorem artTowerC4_intDegree_yy :
    (RatFunc.X * (1 + RatFunc.X) : RatFunc (ZMod 2)).intDegree = 2 := by
  rw [RatFunc.intDegree_mul RatFunc.X_ne_zero artTowerC4_one_add_X_ne_zero, RatFunc.intDegree_X,
    artTowerC4_intDegree_one_add_X]
  rfl

end Rat

/-! ## Slope bounds for the jets of `U`, `Q` and `Ỹ` -/

section Slopes

variable {m : ℕ} {v : AddValuation (artTower_Ly (m + 3)) (WithTop ℤ)}

/-- `[L_N : F₂(y)] = N` in `ℚ`. -/
theorem artTowerC4_finrank_q (m : ℕ) :
    (Module.finrank (RatFunc (ZMod 2)) (artTower_Ly (m + 3)) : ℚ) = 2 ^ (m + 3) := by
  rw [(artIndep_S_basis (m + 3)).1]
  push_cast
  ring

/-- `U(0) = 1`. -/
theorem artTowerC4_Uy_constantCoeff : constantCoeff artTower_Uy ≠ 0 := by
  rw [artTower_Uy, modTwoGauge_comp_constantCoeff _ _ artTower_Phi_constantCoeff, map_pow,
    modTwoGauge_Jz_constantCoeff, one_pow]
  exact one_ne_zero

/-- `y(1+y) ≠ 0` in `F₂((y))`. -/
theorem artTowerC4_yy_ne_zero' :
    HahnSeries.single (1 : ℤ) (1 : ZMod 2) * (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ≠ 0 := by
  rw [artTowerC4_yy_eq]
  exact (map_ne_zero_iff _ (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))).injective).mpr
    artTowerC4_yy_ne_zero

/-- **Jets of `U`**: if every `S_j`, `1 ≤ j < N`, has pole at most `(4d+3) j N`, the jets of
`U` have slope `σN`, `σ = 4d + 1` (`a_j(U) = [y(1+y)]^{-j} S_j`). -/
theorem artTowerC4_slope_U (hv : artTowerC4_IsInfty v)
    (hS : ∀ j : ℕ, 1 ≤ j → j < 2 ^ (m + 3) →
      artTowerC4_Good v ((4 * 2 ^ m + 3) * (j : ℚ) * 2 ^ (m + 3)) (artTower_S j)) :
    artTowerC4_Slope v ((4 * 2 ^ m + 1) * 2 ^ (m + 3)) (2 ^ (m + 3))
      (modTwoNormTaylor artTower_Uy) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [coeff_zero_eq_constantCoeff_apply,
      modTwoGauge_normTaylor_constantCoeff _ artTowerC4_Uy_constantCoeff, Nat.cast_zero, mul_zero]
    exact artTowerC4_good_one
  · have hw : artTowerC4_Good v (-(2 : ℚ) * 2 ^ (m + 3))
        (HahnSeries.single (1 : ℤ) (1 : ZMod 2) *
          (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)))⁻¹ := by
      have h := artTowerC4_good_rat (L := artTower_Ly (m + 3)) (v := v) hv
        (inv_ne_zero artTowerC4_yy_ne_zero)
      rw [map_inv₀, ← artTowerC4_yy_eq, RatFunc.intDegree_inv, artTowerC4_intDegree_yy,
        artTowerC4_finrank_q] at h
      convert h using 1
      push_cast
      ring
    have hc : ((X * (1 + X) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) =
        HahnSeries.single (1 : ℤ) (1 : ZMod 2) * (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)) := by
      rw [map_mul, map_add, (HahnSeries.ofPowerSeries ℤ (ZMod 2)).map_one,
        HahnSeries.ofPowerSeries_X]
    have heq : coeff j (modTwoNormTaylor artTower_Uy) =
        ((HahnSeries.single (1 : ℤ) (1 : ZMod 2) *
          (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)))⁻¹) ^ j * artTower_S j := by
      rw [modTwoNormTaylor, coeff_mk, artTower_S, hc, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ artTowerC4_yy_ne_zero', one_pow, one_mul]
    rw [heq]
    convert artTowerC4_good_mul (artTowerC4_good_pow hw j) (hS j hpos hj) using 1
    ring

/-- **Jets of `Ỹ`**: if the jets of `U` have slope `σN` below `N`, so have those of `Ỹ`. The
gauge factor `Q ∈ L_d` has slope `σN` by the base bound at level `m` (transferred to `L_N`,
`[L_N : L_d] = 8`), and `ν(Ỹ)^{7+10μ} ≡ ν(U) ν(Q)^{-1}` modulo `t^N` with `7 + 10μ` odd. -/
theorem artTowerC4_slope_Y (hv : artTowerC4_IsInfty v)
    (hU : artTowerC4_Slope v ((4 * 2 ^ m + 1) * 2 ^ (m + 3)) (2 ^ (m + 3))
      (modTwoNormTaylor artTower_Uy)) :
    artTowerC4_Slope v ((4 * 2 ^ m + 1) * 2 ^ (m + 3)) (2 ^ (m + 3))
      (modTwoNormTaylor artTowerC4_Y) := by
  obtain ⟨Q, Ξ, hQ1, hQj, hQm, hgauge, hdvd⟩ := artTowerC4_nu_gauge m
  have hle : artTower_Ly m ≤ artTower_Ly (m + 3) := artTowerC4_Ly_mono (by omega)
  obtain ⟨k, hk, hnorm⟩ := artTowerC4_norm_tower hle
  have hk8 : k = 8 := by
    rw [(artIndep_S_basis m).1, (artIndep_S_basis (m + 3)).1] at hk
    have h8 : 2 ^ m * k = 2 ^ m * 8 := by rw [hk]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h8
  subst hk8
  have hQ0 : constantCoeff Q ≠ 0 := by rw [hQ1]; exact one_ne_zero
  -- the jets of `Q`
  have hQs : artTowerC4_Slope v ((4 * 2 ^ m + 1) * 2 ^ (m + 3)) (2 ^ (m + 3))
      (modTwoNormTaylor Q) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [coeff_zero_eq_constantCoeff_apply, modTwoGauge_normTaylor_constantCoeff _ hQ0,
        Nat.cast_zero, mul_zero]
      exact artTowerC4_good_one
    · have hX : ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ∈ artTower_Ly m := by
        rw [HahnSeries.ofPowerSeries_X, artTowerC4_single_eq]
        exact IntermediateField.algebraMap_mem _ _
      have hjm : ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ j * modTwoJet Q j ∈
          artTower_Ly m := mul_mem (pow_mem hX _) (hQj j)
      have hb := artIndep_basebound m Q hQ0 hQm j hpos hjm
      have hb' : (Algebra.norm (RatFunc (ZMod 2))
          (⟨_, hle hjm⟩ : artTower_Ly (m + 3))).intDegree ≤
            8 * (2 ^ m * (4 * 2 ^ m + 2) * (j : ℤ)) := by
        rw [hnorm _ hjm, artTowerC4_intDegree_pow]
        push_cast
        linarith
      have hg := artTowerC4_good_of_norm hv _ hb'
      have heq : coeff j (modTwoNormTaylor Q) = ((HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) ^ j *
          (((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ j * modTwoJet Q j) := by
        rw [modTwoNormTaylor, coeff_mk, HahnSeries.ofPowerSeries_X, ← mul_assoc, ← mul_pow,
          inv_mul_cancel₀ (HahnSeries.single_ne_zero one_ne_zero), one_pow, one_mul]
      rw [heq]
      convert artTowerC4_good_mul (artTowerC4_good_pow (artTowerC4_good_y_inv (L :=
        artTower_Ly (m + 3)) hv) j) hg using 1
      rw [artTowerC4_finrank_q]
      push_cast
      ring
  -- the gauge relation modulo `t^N`
  set G := modTwoNormTaylor artTowerC4_Y with hG
  have hG1 : constantCoeff G = 1 :=
    modTwoGauge_normTaylor_constantCoeff _ (by rw [artTowerC4_Y_constantCoeff]; exact one_ne_zero)
  have hQ1' : constantCoeff (modTwoNormTaylor Q) = 1 := modTwoGauge_normTaylor_constantCoeff _ hQ0
  have hQQi : modTwoNormTaylor Q * invOfUnit (modTwoNormTaylor Q) 1 = 1 :=
    mul_invOfUnit _ 1 (by rw [hQ1', Units.val_one])
  have hprod := artTowerC4_slope_mul hU (artTowerC4_slope_of_mul_eq_one hQ1' hQs hQQi)
  have heq : modTwoNormTaylor artTower_Uy * invOfUnit (modTwoNormTaylor Q) 1 =
      G ^ (7 + 10 * thetaTowerMu m) * modTwoNormTaylor Ξ ^ 2 ^ (m + 3) := by
    rw [hgauge]
    calc modTwoNormTaylor Q * G ^ (7 + 10 * thetaTowerMu m) * modTwoNormTaylor Ξ ^ 2 ^ (m + 3) *
          invOfUnit (modTwoNormTaylor Q) 1
        = (modTwoNormTaylor Q * invOfUnit (modTwoNormTaylor Q) 1) *
            (G ^ (7 + 10 * thetaTowerMu m) * modTwoNormTaylor Ξ ^ 2 ^ (m + 3)) := by ring
      _ = _ := by rw [hQQi, one_mul]
  rw [heq] at hprod
  have hGq : artTowerC4_Slope v ((4 * 2 ^ m + 1) * 2 ^ (m + 3)) (2 ^ (m + 3))
      (G ^ (7 + 10 * thetaTowerMu m)) := by
    refine artTowerC4_slope_congr ?_ hprod
    have e : G ^ (7 + 10 * thetaTowerMu m) * modTwoNormTaylor Ξ ^ 2 ^ (m + 3) -
        G ^ (7 + 10 * thetaTowerMu m) =
          G ^ (7 + 10 * thetaTowerMu m) * (modTwoNormTaylor Ξ ^ 2 ^ (m + 3) - 1) := by ring
    rw [e]
    exact Dvd.dvd.mul_left hdvd _
  exact artTowerC4_slope_of_pow_odd hG1 ⟨3 + 5 * thetaTowerMu m, by ring⟩ hGq

end Slopes

/-! ## The increment `τ̃ = ν(s̃) - 1` -/

section Tau

variable {m : ℕ} {v : AddValuation (artTower_Ly (m + 3)) (WithTop ℤ)}

/-- The slope `γ = (8σ + 2)N/7` of the shifted coefficients of `τ̃` (`σ = 4d + 1`, `N = 8d`,
`d = 2^m`); `γ + 2N` is the article's `8(4d + 3)/7` in norm units. -/
noncomputable def artTowerC4_gam (m : ℕ) : ℚ := (8 * (4 * 2 ^ m + 1) + 2) * 2 ^ (m + 3) / 7

/-- In characteristic two, `F^{2^k} ≡ 1` modulo `t^{2^k}` when `F(0) = 1`. -/
theorem artTowerC4_pow_two_pow_dvd {F : PowerSeries (LaurentSeries (ZMod 2))}
    (h1 : constantCoeff F = 1) (k : ℕ) :
    (X : PowerSeries (LaurentSeries (ZMod 2))) ^ 2 ^ k ∣ F ^ 2 ^ k - 1 := by
  have hchar := modTwo_laurent_charP
  rw [X_pow_dvd_iff]
  intro i hi
  rw [map_sub, artTower_coeff_pow_two_pow, coeff_one]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [h1]
  · have hnd : ¬ 2 ^ k ∣ i := fun hd ↦ absurd (Nat.le_of_dvd hpos hd) (by omega)
    simp [hnd, hpos.ne']

/-- A linear factor `1 + x t` with `x` of pole at most `α` has slope `α`. -/
theorem artTowerC4_slope_linear {L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))}
    {w : AddValuation L (WithTop ℤ)} {α : ℚ} {x : LaurentSeries (ZMod 2)}
    (hx : artTowerC4_Good w α x) (M : ℕ) : artTowerC4_Slope w α M (1 + C x * X) := by
  intro j _
  rw [map_add, coeff_one, coeff_C_mul, coeff_X]
  rcases Nat.lt_trichotomy j 1 with h | rfl | h
  · have hj0 : j = 0 := by omega
    subst hj0
    simp only [↓reduceIte, zero_ne_one, mul_zero, add_zero, Nat.cast_zero]
    exact artTowerC4_good_one
  · simp only [one_ne_zero, ↓reduceIte, zero_add, mul_one, Nat.cast_one]
    exact hx
  · simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, ↓reduceIte, mul_zero, add_zero]
    exact artTowerC4_good_zero _

/-- `y⁻¹ + 3 (1+y)⁻¹ = (y(1+y))⁻¹` in characteristic two. -/
theorem artTowerC4_w1_eq :
    (HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ +
        3 * (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ =
      (HahnSeries.single (1 : ℤ) (1 : ZMod 2) *
        (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)))⁻¹ := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  have hy : HahnSeries.single (1 : ℤ) (1 : ZMod 2) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hy1 : (1 : LaurentSeries (ZMod 2)) + HahnSeries.single (1 : ℤ) (1 : ZMod 2) ≠ 0 :=
    modTwoJets_one_add_ne_zero
  rw [mul_inv]
  field_simp
  linear_combination (2 * HahnSeries.single (1 : ℤ) (1 : ZMod 2)) * h2

/-- **The increment `τ̃`**: `τ̃ = W ν(Ỹ)^{-8} - 1` with `W = (1 + t/y)(1 + t/(1+y))³`; its linear
coefficient is `1/(y(1+y))`, and, if `ν(Ỹ)` has slope `σN` below `N`, then for `2 ≤ k < N` the
coefficient of `t^k` has pole at most `-2N + γ (k - 1)`. -/
theorem artTowerC4_tau_bound (hv : artTowerC4_IsInfty v)
    (hG : artTowerC4_Slope v ((4 * 2 ^ m + 1) * 2 ^ (m + 3)) (2 ^ (m + 3))
      (modTwoNormTaylor artTowerC4_Y)) :
    coeff 1 (modTwoNormTaylor artTowerC4_s - 1) =
        (HahnSeries.single (1 : ℤ) (1 : ZMod 2) * (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)))⁻¹ ∧
      ∀ k : ℕ, 2 ≤ k → k < 2 ^ (m + 3) →
        artTowerC4_Good v (-2 * 2 ^ (m + 3) + artTowerC4_gam m * ((k : ℚ) - 1))
          (coeff k (modTwoNormTaylor artTowerC4_s - 1)) := by
  have hchar := modTwo_laurent_charP
  have hrel := artTowerC4_nu_rel
  set a := (HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ with ha
  set c := (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ with hc
  set W := (1 + C a * X) * (1 + C c * X) ^ 3 with hW
  set G := modTwoNormTaylor artTowerC4_Y with hGdef
  have hG1 : constantCoeff G = 1 :=
    modTwoGauge_normTaylor_constantCoeff _ (by rw [artTowerC4_Y_constantCoeff]; exact one_ne_zero)
  set g := invOfUnit G 1 with hg
  have hGg : G * g = 1 := mul_invOfUnit G 1 (by rw [hG1, Units.val_one])
  have hg1 : constantCoeff g = 1 := by
    have h := congrArg constantCoeff hGg
    rwa [map_mul, hG1, one_mul, map_one] at h
  have hgs := artTowerC4_slope_of_mul_eq_one hG1 hG hGg
  -- `τ̃ = (W - 1) + W (g⁸ - 1)`
  have hτ : modTwoNormTaylor artTowerC4_s - 1 = (W - 1) + W * (g ^ 2 ^ 3 - 1) := by
    have e1 : modTwoNormTaylor artTowerC4_s = W * g ^ 2 ^ 3 := by
      rw [← hrel]
      calc modTwoNormTaylor artTowerC4_s
          = modTwoNormTaylor artTowerC4_s * (G * g) ^ 8 := by rw [hGg, one_pow, mul_one]
        _ = _ := by ring
    rw [e1]
    ring
  have hdvd8 := artTowerC4_pow_two_pow_dvd hg1 3
  have hN : (0 : ℚ) < 2 ^ (m + 3) := by positivity
  have hfin := artTowerC4_finrank_q m
  -- slope of `W`
  have hWs : artTowerC4_Slope v (-(2 : ℚ) ^ (m + 3)) (2 ^ (m + 3)) W := by
    have h1 := artTowerC4_slope_linear (artTowerC4_good_y_inv (L := artTower_Ly (m + 3)) (v := v)
      hv) (2 ^ (m + 3))
    have h2 := artTowerC4_slope_linear (artTowerC4_good_one_add_y_inv (L := artTower_Ly (m + 3))
      (v := v) hv) (2 ^ (m + 3))
    rw [hfin] at h1 h2
    exact artTowerC4_slope_mul h1 (artTowerC4_slope_pow h2 3)
  refine ⟨?_, fun k hk2 hkN ↦ ?_⟩
  · -- the linear coefficient
    rw [hτ, map_add]
    have h0 : coeff 1 (W * (g ^ 2 ^ 3 - 1)) = 0 := by
      obtain ⟨R, hR⟩ := hdvd8
      rw [hR, mul_left_comm, coeff_X_pow_mul']
      simp
    have eW : W = 1 + X * (C a + 3 * C c + X * (3 * C a * C c + 3 * C c ^ 2 +
        X * (3 * C a * C c ^ 2 + C c ^ 3 + X * (C a * C c ^ 3)))) := by
      rw [hW]
      ring
    rw [h0, add_zero, map_sub, eW, map_add, coeff_one, coeff_succ_X_mul]
    simp only [one_ne_zero, ↓reduceIte, zero_add, sub_zero, coeff_zero_eq_constantCoeff_apply,
      map_add, map_mul, constantCoeff_C, constantCoeff_X, zero_mul, add_zero, map_ofNat]
    rw [ha, hc, artTowerC4_w1_eq]
  · -- the higher coefficients
    have hσ : (0 : ℚ) ≤ 4 * 2 ^ m + 1 := by positivity
    have hγ : 0 ≤ artTowerC4_gam m := by unfold artTowerC4_gam; positivity
    have hk1 : (2 : ℚ) ≤ k := by exact_mod_cast hk2
    rw [hτ, map_add, map_sub, coeff_one]
    simp only [show k ≠ 0 by omega, ↓reduceIte, sub_zero]
    refine artTowerC4_good_add ?_ ?_
    · refine artTowerC4_good_mono ?_ (hWs k hkN)
      nlinarith
    · rw [coeff_mul]
      refine artTowerC4_good_sum _ fun p hp ↦ ?_
      have hpk := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [map_sub, artTower_coeff_pow_two_pow, coeff_one]
      by_cases hd : 2 ^ 3 ∣ p.2
      · obtain ⟨i, hi⟩ := hd
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · have hp2 : p.2 = 0 := by omega
          rw [hp2, Nat.zero_div, coeff_zero_eq_constantCoeff_apply, hg1]
          simp only [one_pow, dvd_zero, ↓reduceIte, sub_self, mul_zero]
          exact artTowerC4_good_zero _
        · have hp2 : p.2 ≠ 0 := by omega
          simp only [show 2 ^ 3 ∣ p.2 from ⟨i, hi⟩, hp2, ↓reduceIte, sub_zero]
          rw [hi, Nat.mul_div_cancel_left i (by norm_num)]
          have hb := artTowerC4_good_mul (hWs p.1 (by omega))
            (artTowerC4_good_pow (hgs i (by omega)) (2 ^ 3))
          refine artTowerC4_good_mono ?_ hb
          have hkq : (k : ℚ) = p.1 + 8 * i := by
            rw [← hpk, hi]; push_cast; ring
          have hi1 : (1 : ℚ) ≤ i := by exact_mod_cast hipos
          have hp1 : (0 : ℚ) ≤ p.1 := by positivity
          rw [hkq]
          unfold artTowerC4_gam
          push_cast
          nlinarith [mul_nonneg (mul_nonneg hN.le (by positivity : (0 : ℚ) ≤ 4 * 2 ^ m + 3))
            (sub_nonneg.mpr hi1), mul_nonneg hN.le hp1]
      · have hp0 : p.2 ≠ 0 := fun h0 ↦ hd (h0 ▸ dvd_zero _)
        simp only [hd, hp0, ↓reduceIte, sub_zero, mul_zero]
        exact artTowerC4_good_zero _

end Tau

/-! ## The Lucas coefficients and the contradiction -/

section Contra

variable {m : ℕ} {v : AddValuation (artTower_Ly (m + 3)) (WithTop ℤ)}

/-- Pole bounds of finite products. -/
theorem artTowerC4_good_prod {L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))}
    {w : AddValuation L (WithTop ℤ)} {ι : Type*} (s : Finset ι) {k : ℚ}
    {f : ι → LaurentSeries (ZMod 2)} (hf : ∀ i ∈ s, artTowerC4_Good w k (f i)) :
    artTowerC4_Good w (s.card * k) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact artTowerC4_good_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h := artTowerC4_good_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    convert h using 1
    push_cast
    ring

/-- `(y(1+y))⁻¹` has valuation `2N` and pole `-2N`; `y(1+y)` has pole `2N`. -/
theorem artTowerC4_good_yy (hv : artTowerC4_IsInfty v) :
    artTowerC4_Good v (-2 * 2 ^ (m + 3))
        (HahnSeries.single (1 : ℤ) (1 : ZMod 2) * (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)))⁻¹ ∧
      artTowerC4_Good v (2 * 2 ^ (m + 3))
        (HahnSeries.single (1 : ℤ) (1 : ZMod 2) *
          (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))) := by
  have h1 := artTowerC4_good_rat (L := artTower_Ly (m + 3)) (v := v) hv
    (inv_ne_zero artTowerC4_yy_ne_zero)
  have h2 := artTowerC4_good_rat (L := artTower_Ly (m + 3)) (v := v) hv artTowerC4_yy_ne_zero
  rw [map_inv₀, ← artTowerC4_yy_eq, RatFunc.intDegree_inv, artTowerC4_intDegree_yy,
    artTowerC4_finrank_q] at h1
  rw [← artTowerC4_yy_eq, artTowerC4_intDegree_yy, artTowerC4_finrank_q] at h2
  refine ⟨?_, ?_⟩
  · convert h1 using 1
    push_cast
    ring
  · convert h2 using 1
    push_cast
    ring

/-- **Powers of `τ̃`**: `[t^j] τ̃^i` has pole at most `-2N i + γ (j - i)` for `j < N`. -/
theorem artTowerC4_tau_pow_bound (hv : artTowerC4_IsInfty v)
    (hG : artTowerC4_Slope v ((4 * 2 ^ m + 1) * 2 ^ (m + 3)) (2 ^ (m + 3))
      (modTwoNormTaylor artTowerC4_Y)) (i : ℕ) :
    ∀ j : ℕ, j < 2 ^ (m + 3) → artTowerC4_Good v
      (-2 * 2 ^ (m + 3) * i + artTowerC4_gam m * ((j : ℚ) - i))
        (coeff j ((modTwoNormTaylor artTowerC4_s - 1) ^ i)) := by
  obtain ⟨h1, hk⟩ := artTowerC4_tau_bound hv hG
  set τ := modTwoNormTaylor artTowerC4_s - 1 with hτ
  have hτq : ∀ q : ℕ, q < 2 ^ (m + 3) → artTowerC4_Good v (-2 * 2 ^ (m + 3) +
      artTowerC4_gam m * ((q : ℚ) - 1)) (coeff q τ) := by
    intro q hq
    rcases Nat.lt_trichotomy q 1 with h | rfl | h
    · have hq0 : q = 0 := by omega
      subst hq0
      rw [coeff_zero_eq_constantCoeff_apply, artTowerC4_tau_constantCoeff]
      exact artTowerC4_good_zero _
    · rw [h1]
      convert (artTowerC4_good_yy hv).1 using 1
      push_cast
      ring
    · exact hk q h hq
  induction i with
  | zero =>
    intro j _
    rw [pow_zero, coeff_one]
    split_ifs with h
    · subst h
      convert artTowerC4_good_one (v := v) using 1
      push_cast
      ring
    · exact artTowerC4_good_zero _
  | succ i ih =>
    intro j hj
    rw [pow_succ τ i, coeff_mul]
    refine artTowerC4_good_sum _ fun p hp ↦ ?_
    have hpj := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h := artTowerC4_good_mul (ih p.1 (by omega)) (hτq p.2 (by omega))
    convert h using 1
    rw [← hpj]
    push_cast
    ring

/-- **The Lucas coefficients**: if `ν(Ỹ)` has slope `σN` below `N`, then `C̃_j`, `j < N`, has pole
at most `(γ + 2N) j` (the chain rule `ν(Ỹ) = C̃(τ̃)` is triangular with diagonal
`[t^j] τ̃^j = (y(1+y))^{-j}`). -/
theorem artTowerC4_C_bound (hv : artTowerC4_IsInfty v)
    (hG : artTowerC4_Slope v ((4 * 2 ^ m + 1) * 2 ^ (m + 3)) (2 ^ (m + 3))
      (modTwoNormTaylor artTowerC4_Y)) :
    ∀ j : ℕ, j < 2 ^ (m + 3) → artTowerC4_Good v ((artTowerC4_gam m + 2 * 2 ^ (m + 3)) * j)
      (modTwoJetsC thetaTowerJacobi artTowerC4_s j) := by
  obtain ⟨h1, -⟩ := artTowerC4_tau_bound hv hG
  have hpow := artTowerC4_tau_pow_bound hv hG
  set τ := modTwoNormTaylor artTowerC4_s - 1 with hτ
  set w := HahnSeries.single (1 : ℤ) (1 : ZMod 2) *
    (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)) with hw
  have hγσ : (4 * 2 ^ m + 1) * (2 : ℚ) ^ (m + 3) ≤ artTowerC4_gam m := by
    unfold artTowerC4_gam
    have : (0 : ℚ) ≤ 2 ^ (m + 3) := by positivity
    have : (0 : ℚ) ≤ 2 ^ m := by positivity
    nlinarith
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hch := congrArg (coeff j) artTowerC4_chain
    rw [← hτ, modTwo_coeff_subst _ _ artTowerC4_tau_constantCoeff, Finset.sum_range_succ,
      coeff_mk, modTwo_coeff_pow_self _ artTowerC4_tau_constantCoeff, h1] at hch
    have heq : modTwoJetsC thetaTowerJacobi artTowerC4_s j = w ^ j *
        (coeff j (modTwoNormTaylor artTowerC4_Y) - ∑ i ∈ Finset.range j,
          coeff i (PowerSeries.mk (modTwoJetsC thetaTowerJacobi artTowerC4_s)) *
            coeff j (τ ^ i)) := by
      have hw0 : w ≠ 0 := artTowerC4_yy_ne_zero'
      rw [hch, add_sub_cancel_left, inv_pow, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hw0),
        mul_one]
    rw [heq]
    have hsum : artTowerC4_Good v (artTowerC4_gam m * j)
        (coeff j (modTwoNormTaylor artTowerC4_Y) - ∑ i ∈ Finset.range j,
          coeff i (PowerSeries.mk (modTwoJetsC thetaTowerJacobi artTowerC4_s)) *
            coeff j (τ ^ i)) := by
      refine artTowerC4_good_sub (artTowerC4_good_mono ?_ (hG j hj))
        (artTowerC4_good_sum _ fun i hi ↦ ?_)
      · exact mul_le_mul_of_nonneg_right hγσ (Nat.cast_nonneg j)
      · have hi' := Finset.mem_range.mp hi
        rw [coeff_mk]
        have h := artTowerC4_good_mul (ih i hi' (by omega)) (hpow i j hj)
        convert h using 1
        ring
    convert artTowerC4_good_mul (artTowerC4_good_pow (artTowerC4_good_yy hv).2 j) hsum using 1
    ring

/-- `Δ(s̃) = y(1+y)³` as a rational function. -/
theorem artTowerC4_delta_eq :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) artTowerC4_s) =
      algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) (RatFunc.X * (1 + RatFunc.X) ^ 3) := by
  have h : modTwoComp (X * thetaTowerJacobi ^ 8) artTowerC4_s = X * (1 + X) ^ 3 := by
    rw [← artTowerC4_rel, modTwoComp,
      ← modTwoSubstHom_apply artTowerC4_s artTowerC4_s_constantCoeff, map_mul, map_pow,
      modTwoSubstHom_X, modTwoSubstHom_apply, artTowerC4_Y, modTwoComp]
  rw [h, map_mul, map_pow, map_add, (HahnSeries.ofPowerSeries ℤ (ZMod 2)).map_one,
    HahnSeries.ofPowerSeries_X, map_mul, map_pow, ← artTowerC4_one_add_single_eq,
    ← artTowerC4_single_eq]

/-- `deg y(1+y)³ = 4`. -/
theorem artTowerC4_intDegree_b :
    (RatFunc.X * (1 + RatFunc.X) ^ 3 : RatFunc (ZMod 2)).intDegree = 4 := by
  rw [RatFunc.intDegree_mul RatFunc.X_ne_zero (pow_ne_zero _ artTowerC4_one_add_X_ne_zero),
    artTowerC4_intDegree_pow, RatFunc.intDegree_X, artTowerC4_intDegree_one_add_X]
  rfl

/-- **The contradiction** (`d = 2^m ≥ 4`): the jets of `Ỹ` cannot have slope `σN` below `N`.
Otherwise every theta ratio `ũ_{n,r}` (Lucas inversion) has pole at most `(γ + 2N)(N - 1)`, but
their product is `(y(1+y)³)^{e_n}` of pole `4 N e_n`, and `4 e_n > (γ + 2N)(N - 1)`. -/
theorem artTowerC4_contra (hm : 2 ≤ m) (hv : artTowerC4_IsInfty v)
    (hG : artTowerC4_Slope v ((4 * 2 ^ m + 1) * 2 ^ (m + 3)) (2 ^ (m + 3))
      (modTwoNormTaylor artTowerC4_Y)) : False := by
  have hC := artTowerC4_C_bound hv hG
  have hK0 : 0 ≤ artTowerC4_gam m + 2 * 2 ^ (m + 3) := by unfold artTowerC4_gam; positivity
  have hu : ∀ r ∈ thetaTowerOdd (m + 3), artTowerC4_Good v
      ((artTowerC4_gam m + 2 * 2 ^ (m + 3)) * ((2 : ℚ) ^ (m + 3) - 1))
        (thetaTowerU artTowerC4_s (m + 3) (r : ℤ)) := by
    intro r hr
    rw [artTowerC4_lucas_inv (m + 3) r hr]
    refine artTowerC4_good_sum _ fun j hj ↦ artTowerC4_good_nsmul
      (artTowerC4_good_mono ?_ (hC j (Finset.mem_range.mp hj))) _
    have hj1 : j + 1 ≤ 2 ^ (m + 3) := Finset.mem_range.mp hj
    have hj' : (j : ℚ) ≤ 2 ^ (m + 3) - 1 := by
      have : ((j + 1 : ℕ) : ℚ) ≤ ((2 ^ (m + 3) : ℕ) : ℚ) := by exact_mod_cast hj1
      push_cast at this
      linarith
    exact mul_le_mul_of_nonneg_left hj' hK0
  have hprod := artTowerC4_good_prod _ hu
  rw [artTowerC4_odd_card, artTowerC4_theta_prod _ artTowerC4_s_constantCoeff, artTowerC4_delta_eq,
    ← map_pow] at hprod
  have hr0 : (RatFunc.X * (1 + RatFunc.X) ^ 3 : RatFunc (ZMod 2)) ^ artTowerC4_e (m + 3) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero RatFunc.X_ne_zero (pow_ne_zero _ artTowerC4_one_add_X_ne_zero))
  have hle := artTowerC4_good_val_le _ (artTowerC4_val_algebraMap hv hr0) hprod
  rw [artTowerC4_intDegree_pow, artTowerC4_intDegree_b, (artIndep_S_basis (m + 3)).1] at hle
  push_cast at hle
  -- arithmetic
  have he : (6 * (artTowerC4_e (m + 3) : ℚ) + 2 ^ (m + 3)) = 8 ^ (m + 3) := by
    exact_mod_cast artTowerC4_e_spec (m + 3)
  set D : ℚ := 2 ^ m with hD
  have hN : (2 : ℚ) ^ (m + 3) = 8 * D := by rw [hD, pow_add]; norm_num; ring
  have h8 : (8 : ℚ) ^ (m + 3) = 512 * D ^ 3 := by
    rw [hD, pow_add, ← pow_mul, mul_comm m 3, pow_mul]
    norm_num
    ring
  have hD4 : (4 : ℚ) ≤ D := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hm
    rw [hD]
    norm_num at this ⊢
    linarith
  rw [hN, h8] at he
  rw [hN] at hle
  unfold artTowerC4_gam at hle
  rw [hN] at hle
  set e : ℚ := (artTowerC4_e (m + 3) : ℚ)
  have hpos : 0 < D * (64 * D ^ 2 - 240 * D + 29) := mul_pos (by linarith) (by nlinarith)
  nlinarith [hpos]

/-- **Stage C4' (Proposition 6.3, high poles).** For `N = 2ⁿ = 8d`, `d ≥ 4`, some `1 ≤ j < N` has
`deg N_{L_N/F₂(y)}(S_j) > (4d + 3) j N`. -/
theorem artTowerC4_high_pole (n : ℕ) (hn : 5 ≤ n) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2 ^ n ∧ ∀ hS : artTower_S j ∈ artTower_Ly n,
      (((4 * 2 ^ (n - 3) + 3) * j * 2 ^ n : ℕ) : ℤ) <
        (Algebra.norm (RatFunc (ZMod 2)) (⟨_, hS⟩ : artTower_Ly n)).intDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨v, hv⟩ := artIndep_infty_valuation (m + 3)
  by_contra hcon
  push Not at hcon
  have hS : ∀ j : ℕ, 1 ≤ j → j < 2 ^ (m + 3) →
      artTowerC4_Good v ((4 * 2 ^ m + 3) * (j : ℚ) * 2 ^ (m + 3)) (artTower_S j) := by
    intro j hj1 hjN
    obtain ⟨hSj, hdeg⟩ := hcon j hj1 hjN
    have h := artTowerC4_good_of_norm hv hSj hdeg
    convert h using 1
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  exact artTowerC4_contra (by omega) hv (artTowerC4_slope_Y hv (artTowerC4_slope_U hv hS))

end Contra

end Ising3D
