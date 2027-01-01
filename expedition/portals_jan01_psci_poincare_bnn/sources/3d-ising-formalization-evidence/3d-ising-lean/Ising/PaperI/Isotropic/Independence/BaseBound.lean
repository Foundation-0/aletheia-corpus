import Ising.PaperI.Isotropic.Independence.BaseBoundDiff

/-!
# `eq:basebound` assembled as the manuscript derives it (`lem:local` + `lem:diff`, l.1950-1956)

Audit entry L-DF4. The manuscript proves `eq:basebound` for `L_d = artTower_Ly n` (`d = 2ⁿ`,
coordinate `y`) by "invoking Lemma `lem:local` at the infinite place of `L_d` and dividing the
resulting integral valuation bound by `d`":

  `pole_∞(y^j D_y^{[j]} h / h) ≤ (2j - 1)(δ̃_d + 1 - d)/d ≤ (2j - 1)(2d + 1) ≤ (4d + 2) j`,

with `δ̃_d = combRD_deltaInf ↥(artTower_Ly n)` the different exponent of `L_d/𝔽₂(y)` at infinity
(Mathlib's `differentIdeal`), `δ̃_d ≤ 4δ_d ≤ 2d² + 2d - 4` (`combRD_deltaTilde_le`). The library
had `eq:basebound` only by another route (`combI_local_hasse`, `artIndep_basebound`: an offset
`η` built along the Artin–Schreier tower, not related to `δ̃_d`). This file states the
derivation of the manuscript; everything is proved.

* `combQI_local_at_infty` (the intermediate bound, with the true different exponent, in norm
  units `V = -deg N_{L_d/𝔽₂(y)} = ord_P = d · (-pole_∞)`):
  `V(y^j D_y^{[j]} h / h) ≥ -(2j - 1)(δ̃_d + 1 - d)` for `h ∈ L_d^×`, `j ≥ 1`;
* `combQI_basebound`, `combQI_basebound_norm` (`eq:basebound` for all `h ∈ L_d^×`):
  `V(y^j D_y^{[j]} h / h) ≥ -d (4d + 2) j`, `deg N(y^j D_y^{[j]} h / h) ≤ d (4d + 2) j`;
* `combQI_basebound_pole`: the displayed chain itself, for `pole_∞ = -ord_P / e_P` in Mathlib's
  terms (`combRD_ord`, `Ideal.ramificationIdx`);
* `combQI_Ly_eta_nonneg`: `δ̃_d ≥ d - 1`.

Files. `CombQIBaseBoundGlue.lean`: the arithmetic, the Taylor homomorphism and the `p`-basis of
`L_d`, and the reduction of the intermediate bound to `δ̃_d ≥ ord_P(dw/dt)` through the core
induction `combRD_hasse_core` of `lem:local`. `CombQIBaseBoundMono.lean`: `B_∞ = O_∞[t]`.
`CombQIBaseBoundDiff.lean`: `δ̃_d ≥ ord_P(dw/dt)` (`combQI_Ly_delta_ge`).

How `lem:local` is invoked: the library's proof of `lem:local` is the valuation-algebra
induction `combRD_hasse_core`, which does not use completeness; it is applied to the global
field `L_d` with the valuation of its place at infinity, with the global different bound
`combQI_Ly_delta_ge` in the place of the local `combRD_loc_delta_ge`. No completion of `L_d` is
constructed (the route through `combRD_lem_local` for the completion `E` would need, in
addition, `E` as a finite separable extension of `𝔽₂((1/y))` and the equality of the global
and the local different exponent, which Mathlib does not provide).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open IsDedekindDomain

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-- **`δ̃_d ≥ d - 1`** for `L_d/𝔽₂(y)` at infinity (so `η = δ̃_d + 1 - d ≥ 0`). -/
theorem combQI_Ly_eta_nonneg (n : ℕ) : 2 ^ n ≤ combRD_deltaInf ↥(artTower_Ly n) + 1 :=
  combQI_Ly_eta_nonneg_of_delta_ge n (combQI_Ly_delta_ge n)

/-- **Lemma `lem:local` at the infinite place of `L_d`, with the true different exponent**
(the intermediate bound of l.1952, in norm units `V = -deg N_{L_d/𝔽₂(y)} = ord_P`): for every
`h ∈ L_d^×`, `d = 2ⁿ`, and `j ≥ 1`, `y^j D_y^{[j]} h / h` is `0` or
`V(y^j D_y^{[j]} h / h) ≥ -(2j - 1)(δ̃_d + 1 - d)`, where
`δ̃_d = combRD_deltaInf ↥(artTower_Ly n)` is the different exponent of `L_d/𝔽₂(y)` at infinity
and `e = d`. Same shape as `combI_local_hasse`, with `η = δ̃_d + 1 - d`. -/
theorem combQI_local_at_infty (n : ℕ) : ∀ h ∈ artTower_Ly n, h ≠ 0 → ∀ j : ℕ, 1 ≤ j →
    artTowerC3_Ge (artTower_Ly n) (algebraMap 𝔽 Ω RatFunc.X ^ j * artTowerC3_D j h / h)
      (-(2 * j - 1) * ((combRD_deltaInf ↥(artTower_Ly n) : ℤ) + 1 - 2 ^ n)) :=
  combQI_local_at_infty_of_delta_ge n (combQI_Ly_delta_ge n)

/-- **`eq:basebound` for all `h ∈ L_d^×`** (l.1915-1917), as the manuscript derives it from
`lem:local` and the different bound `δ̃_d ≤ 4δ_d ≤ 2d² + 2d - 4`: for `j ≥ 1`,
`y^j D_y^{[j]} h / h` is `0` or `V(y^j D_y^{[j]} h / h) ≥ -d (4d + 2) j`, i.e.
`pole_∞(y^j D_y^{[j]} h / h) ≤ (4d + 2) j` (`V = d · (-pole_∞)`). -/
theorem combQI_basebound (n : ℕ) : ∀ h ∈ artTower_Ly n, h ≠ 0 → ∀ j : ℕ, 1 ≤ j →
    artTowerC3_Ge (artTower_Ly n) (algebraMap 𝔽 Ω RatFunc.X ^ j * artTowerC3_D j h / h)
      (-(2 ^ n * (4 * 2 ^ n + 2) * j)) :=
  combQI_basebound_of_local n (combQI_local_at_infty n)

/-- **`eq:basebound`, norm-degree form, for all `h ∈ L_d^×`**:
`deg N_{L_d/𝔽₂(y)}(y^j D_y^{[j]} h / h) ≤ d (4d + 2) j` for `j ≥ 1` (the library's
`artIndep_basebound` has this for unit power series `h` only). -/
theorem combQI_basebound_norm (n : ℕ) {h : Ω} (hh : h ∈ artTower_Ly n) (h0 : h ≠ 0) {j : ℕ}
    (hj : 1 ≤ j)
    (hjm : algebraMap 𝔽 Ω RatFunc.X ^ j * artTowerC3_D j h / h ∈ artTower_Ly n) :
    (Algebra.norm 𝔽 (⟨_, hjm⟩ : artTower_Ly n)).intDegree ≤ 2 ^ n * (4 * 2 ^ n + 2) * j :=
  combQI_basebound_norm_of_local n (combQI_local_at_infty n) hh h0 hj hjm

/-- **The displayed chain of l.1951-1955**, with `pole_∞ = -ord_P / e_P` (l.1899) in Mathlib's
terms: `P` the place of `L_d` above `y = ∞` (a height-one prime of `B_∞`), `ord_P = combRD_ord`
its normalised valuation, `e_P` its ramification index over `O_∞`. For `h ∈ L_d^×`, `j ≥ 1` and
`x = y^j D_y^{[j]} h / h ∈ L_d`:
`pole_∞(x) ≤ (2j-1)(δ̃_d + 1 - d)/d ≤ (2j-1)(2d+1) ≤ (4d+2) j`.
(For `x = 0` the manuscript puts `pole_∞ = -∞`; here `combRD_ord` has the junk value `0`, and
the chain still holds because `δ̃_d + 1 - d ≥ 0`.) -/
theorem combQI_basebound_pole (n : ℕ) (P : HeightOneSpectrum ↥(combRD_Binf ↥(artTower_Ly n)))
    {h : Ω} (hh : h ∈ artTower_Ly n) (h0 : h ≠ 0) {j : ℕ} (hj : 1 ≤ j) (x : ↥(artTower_Ly n))
    (hx : (x : Ω) = algebraMap 𝔽 Ω RatFunc.X ^ j * artTowerC3_D j h / h) :
    -(combRD_ord ↥(artTower_Ly n) P x : ℚ) / (P.asIdeal.ramificationIdx ↥combRD_Oinf : ℚ) ≤
        (2 * j - 1) * (((combRD_deltaInf ↥(artTower_Ly n) : ℚ) + 1 - 2 ^ n) / 2 ^ n) ∧
      (2 * j - 1 : ℚ) * (((combRD_deltaInf ↥(artTower_Ly n) : ℚ) + 1 - 2 ^ n) / 2 ^ n) ≤
        (2 * j - 1) * (2 * 2 ^ n + 1) ∧
      (2 * j - 1 : ℚ) * (2 * 2 ^ n + 1) ≤ (4 * 2 ^ n + 2) * j := by
  obtain ⟨hU, hval, -, hxV⟩ := combI2_diff_infty_aux n
  have hx' : artTowerC3_V (artTower_Ly n) (algebraMap 𝔽 Ω RatFunc.X) =
      -(Module.finrank 𝔽 ↥(artTower_Ly n) : ℤ) := by
    rw [hxV, (artIndep_S_basis n).1]
    push_cast
    ring
  obtain ⟨⟨P0, hP0, he⟩, hord⟩ := combRD_norm_bridge _ hU hval hx'
  have heP : (P.asIdeal.ramificationIdx ↥combRD_Oinf : ℚ) = 2 ^ n := by
    rw [hP0 P, he, (artIndep_S_basis n).1]
    push_cast
    rfl
  have hd : (0 : ℚ) < 2 ^ n := by positivity
  have hjq : (1 : ℚ) ≤ j := by exact_mod_cast hj
  have hη : (0 : ℚ) ≤ (combRD_deltaInf ↥(artTower_Ly n) : ℚ) + 1 - 2 ^ n := by
    have := combQI_Ly_eta_nonneg n
    have h' : ((2 ^ n : ℕ) : ℚ) ≤ ((combRD_deltaInf ↥(artTower_Ly n) + 1 : ℕ) : ℚ) := by
      exact_mod_cast this
    push_cast at h'
    linarith
  obtain ⟨hs1, hs2⟩ := combRD_slope n
  refine ⟨?_, mul_le_mul_of_nonneg_left (hs1.trans hs2) (by linarith), by nlinarith⟩
  rw [heP, div_le_iff₀ hd, mul_assoc, div_mul_cancel₀ _ hd.ne']
  rcases eq_or_ne x 0 with rfl | hx0
  · have h00 : combRD_ord ↥(artTower_Ly n) P 0 = 0 := by simp [combRD_ord]
    rw [h00]
    simp only [Int.cast_zero, neg_zero]
    exact mul_nonneg (by linarith) hη
  · have hV : -((2 * j - 1 : ℤ) * ((combRD_deltaInf ↥(artTower_Ly n) : ℤ) + 1 - 2 ^ n)) ≤
        combRD_ord ↥(artTower_Ly n) P x := by
      rw [hord P x hx0, hx]
      rcases combQI_local_at_infty n h hh h0 j hj with hz | hge
      · exact absurd (Subtype.ext (hx.trans hz)) hx0
      · linarith
    have hVq : -((2 * (j : ℚ) - 1) * ((combRD_deltaInf ↥(artTower_Ly n) : ℚ) + 1 - 2 ^ n)) ≤
        (combRD_ord ↥(artTower_Ly n) P x : ℚ) := by exact_mod_cast hV
    linarith

end

end Ising3D
