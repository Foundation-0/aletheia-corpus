import Ising.Shared.Theta.Valuations.Main

/-!
# The different bound and the local Hasse bound in the library's valuation language

Lemmas `lem:local` and `lem:diff` (with Appendix D.2) of `ising_obstructions_combined.tex`, for
the fields `L_d = artTower_Ly n` (`d = 2ⁿ`, coordinate `y`) of the library, with the library's
valuation at `y = ∞`, `V(x) = -deg N_{L_d/F₂(y)}(x)` (`artTowerC3_V`).

The library proves (`artTowerC3_level`) that `V` is an additive valuation with value group `ℤ`
and residue field `F₂` (one totally ramified place above `y = ∞`, `V(y) = -d`), and the local
Hasse bound in slope form, `V(D^{[j]} f) ≥ V(f) - (2η - d) j + η`, for an offset `η` built along
the Artin–Schreier tower by `η' = 2η + m` (`m` the odd pole of the reduced Artin–Schreier
parameter); this mirrors the transitivity `δ' = 2δ + m + 1` of the different exponent, so
`η` plays the role of `δ + 1 - e` of `lem:local`. The library only records `η ≤ 2d² + d`.

* `combI_level_sharp` (**different bound**): the offset can be taken with
  `η ≤ (2d - 1)(d - 1)`, i.e. `δ̃_d := η + d - 1 ≤ 2d² - 2d`. The manuscript's chain
  `δ̃_d ≤ 4δ_d ≤ 2d² + 2d - 4` (from `δ_d ≤ (d² + d - 2)/2` for `K_d/F₂(x)`) gives
  `η ≤ 2d² + d - 3`; the bound here is stronger for every `d ≥ 1`
  (`combI_level_sharp_vs_manuscript`). It uses only that the reduced Artin–Schreier pole is
  odd and at most `4d²`, so at most `4d² - 1`.
* `combI_local_hasse` (**Lemma `lem:local`**, manuscript form): for `h ∈ L_d^×` and `j ≥ 1`,
  `V(y^j D^{[j]} h / h) ≥ -(2j - 1) η`.
* `combI_basebound_sharp` (**`eq:basebound`**): `deg N(y^j a_j(h)) ≤ (2j - 1)(2d - 1)(d - 1)`,
  which implies the library's `artIndep_basebound` form `≤ d (4d + 2) j`.

Not formalised (the objects do not exist in the library): the different exponent `δ_d` of
`K_d/F₂(x)` itself (the library has the theta tower only after base change to `F₂(z)` and
`F₂(y)`; an `x`-coordinate model would need the degree, the Artin–Schreier data and the
valuation of `thetaTowerField q₀ n`, `q₀ = Δ⁻¹`), and the unramifiedness at finite places (the
library has no finite places).
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-- **The different bound for `L_d`, `d = 2ⁿ`, in the library's language.** There is an
offset `η` for which the full induction statement `artTowerC3_Level n η` holds (ultrametric
valuation with one totally ramified place above `y = ∞`, Hasse closure, the local Hasse bound
with slope `2η - d`, a reduced Artin–Schreier generator) and `η ≤ (2d - 1)(d - 1)`. -/
theorem combI_level_sharp (n : ℕ) :
    ∃ η : ℤ, artTowerC3_Level n η ∧ η ≤ (2 * 2 ^ n - 1) * (2 ^ n - 1) := by
  induction n with
  | zero => exact ⟨0, artTowerC3_level_zero, by norm_num⟩
  | succ n ih =>
    obtain ⟨η, hL, hηb⟩ := ih
    obtain ⟨η'', hL''⟩ := artTowerC3_level_succ n hL
    obtain ⟨hU, -, -, hC, hη0, hη1, hHB, c, hc, hodd, hneg, hlow⟩ := hL
    obtain ⟨hU', hval', hres', hC', -, -, -, hAS'⟩ := hL''
    obtain ⟨W, hWdef⟩ : ∃ W, W = artTowerC3_w n + c := ⟨_, rfl⟩
    obtain ⟨a, hadef⟩ : ∃ a, a = W ^ 2 + W := ⟨_, rfl⟩
    rw [← hWdef, ← hadef] at hodd hneg hlow
    have hKK' := artTowerC3_Ly_mono n
    have hW : W ∈ artTower_Ly (n + 1) := hWdef ▸ add_mem (artTowerC3_w_mem n) (hKK' hc)
    have hWK : W ∉ artTower_Ly n := by
      intro h
      apply artTowerC3_w_not_mem n
      have := sub_mem h hc
      rwa [hWdef, add_sub_cancel_right] at this
    have hrep : ∀ x ∈ artTower_Ly (n + 1),
        ∃ α ∈ artTower_Ly n, ∃ β ∈ artTower_Ly n, x = α + β * W := by
      intro x hx
      obtain ⟨α, hα, β, hβ, rfl⟩ := artTowerC3_repr n hx
      refine ⟨α + β * c, add_mem hα (mul_mem hβ hc), β, hβ, ?_⟩
      rw [hWdef]
      linear_combination (-(β * c)) * artTowerC3_two
    have haA : a = artTowerC3_A n + (c ^ 2 + c) := by
      rw [hadef, hWdef, artTowerC3_wp_add, artTowerC3_w_sq]
    have ha : a ∈ artTower_Ly n :=
      haA ▸ add_mem (artTowerC3_A_mem n) (add_mem (pow_mem hc 2) hc)
    have hWa : W ^ 2 + W = a := hadef.symm
    have hHB' := artTowerC3_HB_step hKK' hW hWK hrep ha hWa hU hodd hneg hC hη0 hHB
    set Va := artTowerC3_V (artTower_Ly n) a with hVa
    have h4 : (4 : ℤ) ^ (n + 1) = 4 * 4 ^ n := by ring
    have h2 : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
    have h42 : (4 : ℤ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    -- the reduced pole is odd and at most `4 d²`, hence at most `4 d² - 1`
    have hm : -Va ≤ 4 * 4 ^ n - 1 := by
      obtain ⟨t, ht⟩ := hodd
      omega
    refine ⟨2 * η - Va, ⟨hU', hval', hres', hC', by omega, ?_, ?_, hAS'⟩, ?_⟩
    · rw [h4, h2]
      omega
    · intro f hf hf0
      have e : (2 * (2 * η - Va) - 2 ^ (n + 1) : ℤ) = 2 * (2 * η - 2 ^ n) - 2 * Va := by ring
      rw [e]
      exact hHB' f hf hf0
    · rw [h2]
      rw [h42] at hm
      nlinarith

/-- The sharpened offset is below the manuscript's: `(2d - 1)(d - 1) ≤ 2d² + d - 3` for
`d ≥ 1` (the latter is `δ̃_d + 1 - d` with `δ̃_d ≤ 4δ_d ≤ 2d² + 2d - 4`), and both give the
normalised slope `η/d ≤ 2d + 1` of `lem:diff`. -/
theorem combI_level_sharp_vs_manuscript (n : ℕ) :
    (2 * 2 ^ n - 1) * (2 ^ n - 1) ≤ 2 * (2 ^ n) ^ 2 + 2 ^ n - (3 : ℤ) ∧
    (2 * 2 ^ n - 1) * (2 ^ n - 1) ≤ 2 ^ n * (2 * 2 ^ n + (1 : ℤ)) := by
  have h1 : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  constructor <;> nlinarith

/-- `V_{L_d}(y) = -d` for the coordinate `y` (total ramification of `y = ∞`). -/
theorem combI_V_y (n : ℕ) :
    artTowerC3_V (artTower_Ly n) (algebraMap 𝔽 Ω RatFunc.X) = -2 ^ n := by
  rw [artTowerC3_V_algebraMap, RatFunc.intDegree_X, (artIndep_S_basis n).1]
  push_cast
  ring

/-- **Lemma `lem:local` (local Hasse bound) for the fields `L_d`, `d = 2ⁿ`.** There is an offset
`0 ≤ η ≤ (2d - 1)(d - 1)` (the library's `η = δ + 1 - e`, `combI_level_sharp`) such that the
valuation `V = -deg N_{L_d/F₂(y)}` is ultrametric on `L_d` and, for every `h ∈ L_d^×` and
`j ≥ 1`, `y^j D^{[j]} h / h = 0` or `V(y^j D^{[j]} h / h) ≥ -(2j - 1) η`. -/
theorem combI_local_hasse (n : ℕ) :
    ∃ η : ℤ, 0 ≤ η ∧ η ≤ (2 * 2 ^ n - 1) * (2 ^ n - 1) ∧ artTowerC3_Ultra (artTower_Ly n) ∧
      ∀ h ∈ artTower_Ly n, h ≠ 0 → ∀ j : ℕ, 1 ≤ j →
        artTowerC3_Ge (artTower_Ly n)
          (algebraMap 𝔽 Ω RatFunc.X ^ j * artTowerC3_D j h / h) (-(2 * j - 1) * η) := by
  obtain ⟨η, ⟨hU, -, -, hC, hη0, -, hHB, -⟩, hηb⟩ := combI_level_sharp n
  refine ⟨η, hη0, hηb, hU, fun h hh h0 j hj ↦ ?_⟩
  set y : Ω := algebraMap 𝔽 Ω RatFunc.X with hy
  have hyK : y ∈ artTower_Ly n := IntermediateField.algebraMap_mem _ _
  have hy0 : y ≠ 0 := by rw [hy, map_ne_zero]; exact RatFunc.X_ne_zero
  have hD := hC h hh j
  by_cases hD0 : artTowerC3_D j h = 0
  · left
    rw [hD0, mul_zero, zero_div]
  have hge := (hHB h hh h0 j hj).resolve_left hD0
  right
  rw [artTowerC3_V_div (mul_mem (pow_mem hyK j) hD) hh (mul_ne_zero (pow_ne_zero j hy0) hD0) h0,
    artTowerC3_V_mul (pow_mem hyK j) hD (pow_ne_zero j hy0) hD0, artTowerC3_V_pow hyK hy0,
    hy, combI_V_y]
  nlinarith

/-- **`eq:basebound`, sharpened.** For a unit series `h ∈ L_d`, `d = 2ⁿ`, and `j ≥ 1`, the Euler
jet `y^j a_j(h)` satisfies `deg N_{L_d/F₂(y)}(y^j a_j(h)) ≤ (2j - 1)(2d - 1)(d - 1)`; in
particular `≤ d (4d + 2) j`, the library's `artIndep_basebound` (normalised pole `≤ (4d + 2) j`
of the manuscript). -/
theorem combI_basebound_sharp (n : ℕ) (h : (ZMod 2)⟦X⟧) (hh : constantCoeff h ≠ 0)
    (hmem : (h : LaurentSeries (ZMod 2)) ∈ artTower_Ly n) (j : ℕ) (hj : 1 ≤ j)
    (hjm : ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ j * modTwoJet h j ∈ artTower_Ly n) :
    (Algebra.norm (RatFunc (ZMod 2)) (⟨_, hjm⟩ : artTower_Ly n)).intDegree ≤
        (2 * j - 1) * ((2 * 2 ^ n - 1) * (2 ^ n - 1)) ∧
      (Algebra.norm (RatFunc (ZMod 2)) (⟨_, hjm⟩ : artTower_Ly n)).intDegree ≤
        2 ^ n * (4 * 2 ^ n + 2) * j := by
  obtain ⟨η, hη0, hηb, -, hloc⟩ := combI_local_hasse n
  have hV := artTowerC3_V_def (artTower_Ly n) hjm
  set H : Ω := (h : LaurentSeries (ZMod 2)) with hHdef
  have hYX : ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) =
      algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) RatFunc.X := by
    rw [HahnSeries.ofPowerSeries_X, modTwo_algebraMap_X]
  have hH0 : H ≠ 0 := by
    intro h0
    apply hh
    have : h = 0 := HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
    rw [this, map_zero]
  have hjet : ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ j * modTwoJet h j =
      algebraMap 𝔽 Ω RatFunc.X ^ j * artTowerC3_D j H / H := by
    rw [modTwoJet, ← artTowerC3_D_coe, hYX, mul_div_assoc]
  have hjz : (1 : ℤ) ≤ j := by exact_mod_cast hj
  have hd1 : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hfirst : (Algebra.norm (RatFunc (ZMod 2)) (⟨_, hjm⟩ : artTower_Ly n)).intDegree ≤
      (2 * j - 1) * ((2 * 2 ^ n - 1) * (2 ^ n - 1)) := by
    rcases hloc H hmem hH0 j hj with h0 | hge
    · have e : (⟨_, hjm⟩ : artTower_Ly n) = 0 := Subtype.ext (hjet.trans h0)
      rw [e, Algebra.norm_zero, RatFunc.intDegree_zero]
      have : (0 : ℤ) ≤ (2 * 2 ^ n - 1) * (2 ^ n - 1) := by nlinarith
      nlinarith
    · rw [← hjet, hV] at hge
      have : (2 * (j : ℤ) - 1) * η ≤ (2 * j - 1) * ((2 * 2 ^ n - 1) * (2 ^ n - 1)) :=
        mul_le_mul_of_nonneg_left hηb (by omega)
      linarith
  refine ⟨hfirst, hfirst.trans ?_⟩
  nlinarith

end Ising3D
