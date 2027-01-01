import Ising.PaperI.Isotropic.Independence.PoleInv
import Ising.PaperI.Isotropic.Independence.InvolB

/-!
# The chain-rule identity `Σ_j B_j(b) w^j = 𝓡_B(v(w))` (audit POp3, tex l.2001-2015)

The step of the proof of the proposition "Pole growth of normalized derivatives" (`prop:pole`)
of the combined manuscript `ising_obstructions_combined.tex`, l.2001-2015, in characteristic
two. Here `Ω = F₂⸨y⸩`, `F₂(y) = RatFunc (ZMod 2)` sits in `Ω` by `algebraMap`,
`b(y) = y(1+y)³` (`combQI_b`), `ψ = Θ(q₀)⁻¹` (`combI2_psi`), `B = ψ ∘ b`, and
`𝓡_f(v) = f(y(1+v))/f(y) = Σ_j y^j a_j(f) v^j` (`combQI_R`).

* `combQ2X_bInc_map` (l.2003-2005): the explicit increment `w(v)` over `F₂(y)`
  (`combQI_bInc`) is `𝓡_b(v) - 1` over `F₂⸨y⸩`; this bridges the two library forms of `w`.
* `combQ2X_R_chain`: the chain rule for multiplicative increments,
  `𝓡_{f∘g} = Σ_j C_j (𝓡_g - 1)^j`, `C_j = ((x^j ∂^{[j]} f) ∘ g)/(f ∘ g)`; it is the library's
  normalised chain rule `modTwoJets_chain` rescaled by `t = y v` (`rescale` is a substitution).
* `combQ2X_chain_inverse`, **the display of l.2008**: `Σ_{j ≥ 0} B_j(b(y)) w^j = 𝓡_B(v(w))`
  in `F₂⸨y⸩⟦w⟧`, with `B_j(b(y)) = modTwoJetsC ψ b j` and `v(w)` the compositional inverse of
  `w(v)` (`combQI_bIncInv`). Proof: `𝓡_B = Σ_j B_j(b) w(v)^j` by the two previous items, then
  substitute `v = v(w)` and use `w(v(w)) = w` (`combQI_bInc_subst_inv`, mapped to `F₂⸨y⸩`).
* `combQ2X_pole_B_of_RB`, **the estimate of l.2010-2015 as the manuscript derives it**: at the
  place `v` of `L_N` above `y = ∞` (norm units, `N = 2^{m+3}`), `pole(y^i a_i(B)) ≤ c i` for
  `i < N` implies `pole(B_j(b)) ≤ (c+1) j` for `j < N` and every `c ≥ 1`. The coefficient of
  `w^j` in l.2008 is `Σ_{i ≤ j} y^i a_i(B) [w^j] v(w)^i`; `pole([w^j] v(w)^i) ≤ 2j - i` follows
  from `pole([w^n] v(w)) ≤ 2n - 1` (`combQI_bIncInv_poleLe`), and
  `c i + (2j - i) ≤ (c+1) j` for `i ≤ j`.
* `combQ2X_pole_B_norm`: the pole bound `pole(B_j(b)) ≤ (4d+3) j` (`d = 2^m`, `N = 8d`) under
  the assumption `pole(y^j a_j(U)) ≤ (4d+2) j`, stated with `deg N_{L_N/F₂(y)}` only: the
  valuation hypothesis of `combQI_pole_B` is discharged by `artIndep_infty_valuation`.
-/

set_option autoImplicit false

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝐲" => HahnSeries.single (1 : ℤ) (1 : ZMod 2)

/-- **Bridge between the two forms of the increment of `b`** (l.2003-2005): the explicit series
`w(v) = v/(1+y) + y v²/(1+y)² + y² v³/(1+y)³ + y³ v⁴/(1+y)³ ∈ F₂(y)⟦v⟧` (`combQI_bInc`), read in
`F₂⸨y⸩⟦v⟧`, is `𝓡_b(v) - 1 = b(y(1+v))/b(y) - 1`. -/
theorem combQ2X_bInc_map :
    PowerSeries.map (algebraMap 𝔽 Ω) combQI_bInc = combQI_R combQI_b - 1 := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : Ω) = 0 := CharTwo.two_eq_zero
  have hinv : (1 + 𝐲 : Ω) * (1 + 𝐲 : Ω)⁻¹ = 1 := mul_inv_cancel₀ modTwoJets_one_add_ne_zero
  have hca : (1 + 𝐲 : Ω)⁻¹ = 1 + 𝐲 * (1 + 𝐲 : Ω)⁻¹ := by
    linear_combination (-1 : Ω) * hinv + ((1 + 𝐲 : Ω)⁻¹ - 1) * h2
  have hm : ∀ r : 𝔽, PowerSeries.map (algebraMap 𝔽 Ω) (C r) = C (algebraMap 𝔽 Ω r) :=
    fun r ↦ PowerSeries.map_C _ r
  have hX : algebraMap 𝔽 Ω RatFunc.X = 𝐲 := modTwo_algebraMap_X
  have hXX : algebraMap 𝔽 Ω (1 + RatFunc.X) = 1 + 𝐲 := by rw [map_add, map_one, hX]
  rw [combQI_bInc]
  simp only [map_add, map_mul, map_pow, hm, PowerSeries.map_X, map_div₀, map_one, hX, hXX]
  rw [combQI_R_b]
  have e1 : (1 / (1 + 𝐲) : Ω) = (1 + 𝐲 : Ω)⁻¹ := one_div _
  have e2 : (𝐲 / (1 + 𝐲) ^ 2 : Ω) = 𝐲 * (1 + 𝐲 : Ω)⁻¹ * (1 + 𝐲 : Ω)⁻¹ := by
    rw [div_eq_mul_inv, ← inv_pow]; ring
  have e3 : (𝐲 ^ 2 / (1 + 𝐲) ^ 3 : Ω) = (𝐲 * (1 + 𝐲 : Ω)⁻¹) ^ 2 * (1 + 𝐲 : Ω)⁻¹ := by
    rw [div_eq_mul_inv, ← inv_pow]; ring
  have e4 : (𝐲 ^ 3 / (1 + 𝐲) ^ 3 : Ω) = (𝐲 * (1 + 𝐲 : Ω)⁻¹) ^ 3 := by
    rw [div_eq_mul_inv, ← inv_pow]; ring
  rw [e1, e2, e3, e4]
  generalize (𝐲 : Ω) * (1 + 𝐲 : Ω)⁻¹ = a at hca ⊢
  rw [hca]
  have h2C : (2 : PowerSeries Ω) = 0 := by
    rw [show (2 : PowerSeries Ω) = C (2 : Ω) from (map_ofNat C 2).symm, h2, map_zero]
  simp only [map_add, map_mul, map_pow, map_one]
  linear_combination (-(C a * X + (C a + C a ^ 2) * X ^ 2 + C a ^ 2 * X ^ 3)) * h2C

/-- **The chain rule in the multiplicative increment**: for `g(0) = 0`, `g ≠ 0`,
`𝓡_{f∘g}(v) = Σ_j C_j (𝓡_g(v) - 1)^j` with `C_j = ((x^j ∂^{[j]} f) ∘ g)/(f ∘ g)`
(`modTwoJets_chain` rescaled by `y`). -/
theorem combQ2X_R_chain (f g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (hg0 : g ≠ 0) :
    combQI_R (modTwoComp f g) =
      (PowerSeries.mk (modTwoJetsC f g)).subst (combQI_R g - 1) := by
  have hσ : constantCoeff (modTwoNormTaylor g - 1) = 0 := by
    rw [map_sub, modTwoJets_normTaylor_constantCoeff hg0, map_one, sub_self]
  have hyX : constantCoeff ((𝐲 : Ω) • X : PowerSeries Ω) = 0 := by
    rw [smul_eq_C_mul, map_mul, constantCoeff_X, mul_zero]
  rw [combQI_R_eq_rescale, modTwoJets_chain f g hg hg0, combQI_R_eq_rescale, rescale_eq_subst,
    subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hσ)
      (HasSubst.of_constantCoeff_zero' hyX), ← rescale_eq_subst, map_sub,
    map_one (rescale (𝐲 : Ω))]

/-- **The displayed identity of l.2008**: `Σ_{j ≥ 0} B_j(b(y)) w^j = 𝓡_B(v(w))` in
`F₂⸨y⸩⟦w⟧`, where `B = ψ ∘ b`, `b = y(1+y)³`, `B_j = x^j a_j(ψ)` (so that
`B_j(b(y)) = modTwoJetsC combI2_psi combQI_b j`), `𝓡_B(v) = B(y(1+v))/B(y)`, and `v(w)` is the
compositional inverse of `w(v) = b(y(1+v))/b(y) - 1` (`combQI_bIncInv`, read in `F₂⸨y⸩`). -/
theorem combQ2X_chain_inverse :
    PowerSeries.mk (modTwoJetsC combI2_psi combQI_b) =
      (combQI_R (modTwoComp combI2_psi combQI_b)).subst
        (PowerSeries.map (algebraMap 𝔽 Ω) combQI_bIncInv) := by
  have hb0 : constantCoeff combQI_b = 0 := combQI_poleB_b_constantCoeff
  have hb : combQI_b ≠ 0 := combQI_poleB_b_ne_zero
  have hw : constantCoeff (PowerSeries.map (algebraMap 𝔽 Ω) combQI_bInc) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      combQI_bInc_constantCoeff, map_zero]
  have hv : constantCoeff (PowerSeries.map (algebraMap 𝔽 Ω) combQI_bIncInv) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      combQI_bIncInv_constantCoeff, map_zero]
  have hcomp : (PowerSeries.map (algebraMap 𝔽 Ω) combQI_bInc).subst
      (PowerSeries.map (algebraMap 𝔽 Ω) combQI_bIncInv) = (X : PowerSeries Ω) := by
    have h := map_subst (h := algebraMap 𝔽 Ω)
      (HasSubst.of_constantCoeff_zero' combQI_bIncInv_constantCoeff) combQI_bInc
    rw [combQI_bInc_subst_inv] at h
    exact h.symm.trans (PowerSeries.map_X (algebraMap 𝔽 Ω))
  rw [combQ2X_R_chain _ _ hb0 hb, ← combQ2X_bInc_map,
    subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hw)
      (HasSubst.of_constantCoeff_zero' hv), hcomp, X_subst]

/-- **The pole bound of POp3 without a valuation hypothesis** (l.2006-2015), in norm units:
for `d = 2^m`, `N = 8d`, if `y^j a_j(U) ∈ L_N` and `deg N_{L_N/F₂(y)}(y^j a_j(U)) ≤ (4d+2) j N`
for all `j < N`, then `B_j(b) ∈ L_N` and `deg N_{L_N/F₂(y)}(B_j(b)) ≤ (4d+3) j N` for all
`j < N`. (`combQI_pole_B` for the valuation `-deg N` at `y = ∞`, which exists by
`artIndep_infty_valuation`.) -/
theorem combQ2X_pole_B_norm (m : ℕ)
    (hU : ∀ j : ℕ, j < 2 ^ (m + 3) →
      ∃ hx : 𝐲 ^ j * modTwoJet artTower_Uy j ∈ artTower_Ly (m + 3),
        (Algebra.norm 𝔽 (⟨_, hx⟩ : artTower_Ly (m + 3))).intDegree ≤
          (4 * 2 ^ m + 2) * (j : ℤ) * 2 ^ (m + 3)) :
    ∀ j : ℕ, j < 2 ^ (m + 3) →
      ∃ hx : modTwoJetsC combI2_psi (X * (1 + X) ^ 3) j ∈ artTower_Ly (m + 3),
        (Algebra.norm 𝔽 (⟨_, hx⟩ : artTower_Ly (m + 3))).intDegree ≤
          (4 * 2 ^ m + 3) * (j : ℤ) * 2 ^ (m + 3) := by
  obtain ⟨v, hv⟩ := artIndep_infty_valuation (m + 3)
  have hU' : ∀ j : ℕ, j < 2 ^ (m + 3) →
      artTowerC4_Good v ((4 * 2 ^ m + 2) * (j : ℚ) * 2 ^ (m + 3))
        (𝐲 ^ j * modTwoJet artTower_Uy j) := by
    intro j hj
    obtain ⟨hx, hdeg⟩ := hU j hj
    convert artTowerC4_good_of_norm hv hx hdeg using 1
    push_cast
    ring
  intro j hj
  obtain ⟨hx, hle⟩ := combQI_pole_B m v hv hU' j hj
  refine ⟨hx, ?_⟩
  have hK : (0 : ℤ) ≤ (4 * 2 ^ m + 3) * (j : ℤ) * 2 ^ (m + 3) := by positivity
  by_cases h0 : (⟨_, hx⟩ : artTower_Ly (m + 3)) = 0
  · rw [h0, Algebra.norm_zero, RatFunc.intDegree_zero]
    exact hK
  · have hk : -((4 * 2 ^ m + 3) * (j : ℚ) * 2 ^ (m + 3)) =
        ((-((4 * 2 ^ m + 3) * (j : ℤ) * 2 ^ (m + 3)) : ℤ) : ℚ) := by
      push_cast
      ring
    rw [hv _ h0, hk, Int.ceil_intCast] at hle
    have h := WithTop.coe_le_coe.mp hle
    omega

/-- **The pole bound for `B_j(b)` derived as in the manuscript** (l.2009-2015), in norm units at
the place `v` of `L_N` above `y = ∞` (`N = 8d = 2^{m+3}`): if `𝓡_B ∈ 𝓑_c (mod v^N)`, i.e.
`pole_∞(y^i a_i(B)) ≤ c i` for `i < N` (`B = ψ ∘ b`, `c ≥ 1`), then
`pole_∞(B_j(b)) ≤ (c + 1) j` for `j < N`. By `combQ2X_chain_inverse`,
`B_j(b) = [w^j] 𝓡_B(v(w)) = Σ_{i ≤ j} y^i a_i(B) [w^j] v(w)^i`, and each summand has pole at most
`c i + (2j - i) ≤ (c + 1) j` because `pole([w^n] v(w)) ≤ 2n - 1`
(`combQI_bIncInv_intDegree`). -/
theorem combQ2X_pole_B_of_RB (m : ℕ) (v : AddValuation (artTower_Ly (m + 3)) (WithTop ℤ))
    (hv : artTowerC4_IsInfty v) (c : ℕ) (hc : 1 ≤ c)
    (hRB : ∀ i : ℕ, i < 2 ^ (m + 3) →
      artTowerC4_Good v ((c : ℚ) * (i : ℚ) * 2 ^ (m + 3))
        (𝐲 ^ i * modTwoJet (modTwoComp combI2_psi combQI_b) i)) :
    ∀ j : ℕ, j < 2 ^ (m + 3) →
      artTowerC4_Good v (((c : ℚ) + 1) * (j : ℚ) * 2 ^ (m + 3))
        (modTwoJetsC combI2_psi combQI_b j) := by
  have hfin := artTowerC4_finrank_q m
  have hN : (0 : ℚ) < 2 ^ (m + 3) := by positivity
  -- pole bounds `pole([wʲ] v(w)ⁱ) ≤ 2j - i` in `F₂(y)`
  obtain ⟨W, hW⟩ := PowerSeries.X_dvd_iff.mpr combQI_bIncInv_constantCoeff
  have hWi : ∀ i : ℕ, combQI_PoleLe (2 * (i : ℤ) + 1) (coeff i W) := by
    intro i
    have h := combQI_bIncInv_poleLe (i + 1) (by omega)
    rw [hW, coeff_succ_X_mul] at h
    refine combQI_poleLe_mono ?_ h
    push_cast
    omega
  have hpole : ∀ i j : ℕ, i ≤ j →
      combQI_PoleLe (2 * (j : ℤ) - i) (coeff j (combQI_bIncInv ^ i)) := by
    intro i j hij
    rw [hW, mul_pow, coeff_X_pow_mul']
    simp only [hij, ↓reduceIte]
    refine combQI_poleLe_mono ?_
      (combQI_poleLe_coeff_pow (N := j + 1) (fun k _ ↦ hWi k) i (j - i) (by omega))
    push_cast [Nat.cast_sub hij]
    omega
  -- pole bounds in `F₂(y)` give pole bounds in norm units
  have hrat : ∀ (k : ℤ) (r : 𝔽), combQI_PoleLe k r →
      artTowerC4_Good v (2 ^ (m + 3) * (k : ℚ)) (algebraMap 𝔽 Ω r) := by
    intro k r hr
    by_cases hr0 : r = 0
    · rw [hr0, map_zero]
      exact artTowerC4_good_zero _
    · have h := artTowerC4_good_rat (L := artTower_Ly (m + 3)) hv hr0
      rw [hfin] at h
      refine artTowerC4_good_mono (mul_le_mul_of_nonneg_left ?_ hN.le) h
      exact_mod_cast hr.resolve_left hr0
  have hV0 : constantCoeff (PowerSeries.map (algebraMap 𝔽 Ω) combQI_bIncInv) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      combQI_bIncInv_constantCoeff, map_zero]
  -- `B_j(b) = Σ_{i ≤ j} y^i a_i(B) [wʲ] v(w)^i`
  intro j hj
  have hcoef := congrArg (coeff j) combQ2X_chain_inverse
  rw [coeff_mk, modTwo_coeff_subst _ _ hV0] at hcoef
  rw [hcoef]
  refine artTowerC4_good_sum _ fun i hi ↦ ?_
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [combQI_R, coeff_mk, ← map_pow (PowerSeries.map (algebraMap 𝔽 Ω)), coeff_map]
  refine artTowerC4_good_mono ?_
    (artTowerC4_good_mul (hRB i (by omega)) (hrat _ _ (hpole i j hij)))
  have hc' : (1 : ℚ) ≤ c := by exact_mod_cast hc
  have hij' : (i : ℚ) ≤ j := by exact_mod_cast hij
  push_cast
  nlinarith [mul_nonneg (mul_nonneg hN.le (sub_nonneg.mpr hc')) (sub_nonneg.mpr hij')]

end Ising3D
