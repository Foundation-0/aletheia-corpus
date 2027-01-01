import Ising.Shared.Theta.Valuations.Main
import Ising.Shared.Foundations.PressureSeries

/-!
# Stage C3 of Theorem 6.4: the place at `y = ∞` and the base bound

Lemmas 6.1-6.2 of the article, in the coordinate `y`, with `L_N = artTower_Ly n` (`N = 2ⁿ`,
degree `N` by `artIndep_S_basis`). Both statements follow from the induction along the
Artin–Schreier tower in `ArtTowerC3Main.lean` (`artTowerC3_level`): `V_N = -deg N_{L_N/F₂(y)}` is
ultrametric (one totally ramified place above `y = ∞`), and the local Hasse bound
`V_N(y^j D^{[j]} h / h) ≥ -(2j - 1) η_N` holds with `0 ≤ η_N ≤ 2N² + N`, so that
`deg N(y^j a_j(h)) ≤ (2j - 1)(2N² + N) ≤ N (4N + 2) j`.
-/

open PowerSeries

namespace Ising3D

/-- **Stage C3 (Lemma 6.2, the place at `y = ∞`).** `x ↦ -deg N_{L_N/F₂(y)}(x)` is an additive
valuation of `L_N`; equivalently there is a single place of `L_N` above `y = ∞`. -/
theorem artIndep_infty_valuation (n : ℕ) :
    ∃ v : AddValuation (artTower_Ly n) (WithTop ℤ), ∀ x : artTower_Ly n, x ≠ 0 →
      v x = ((-(Algebra.norm (RatFunc (ZMod 2)) x).intDegree : ℤ) : WithTop ℤ) := by
  classical
  obtain ⟨η, hU, -⟩ := artTowerC3_level n
  have hV : ∀ x : artTower_Ly n, artTowerC3_V (artTower_Ly n) (x : LaurentSeries (ZMod 2)) =
      -(Algebra.norm (RatFunc (ZMod 2)) x).intDegree := fun x ↦ artTowerC3_V_def _ x.2
  have hne : ∀ x : artTower_Ly n, x ≠ 0 → Algebra.norm (RatFunc (ZMod 2)) x ≠ 0 :=
    fun x hx ↦ Algebra.norm_ne_zero_iff.mpr hx
  let f : artTower_Ly n → WithTop ℤ := fun x ↦
    if x = 0 then ⊤ else ((-(Algebra.norm (RatFunc (ZMod 2)) x).intDegree : ℤ) : WithTop ℤ)
  have h0 : f 0 = ⊤ := by simp [f]
  have h1 : f 1 = 0 := by simp [f]
  have hmul : ∀ x y, f (x * y) = f x + f y := by
    intro x y
    by_cases hx : x = 0
    · simp [f, hx]
    by_cases hy : y = 0
    · simp [f, hy]
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    simp only [f, hx, hy, hxy, ↓reduceIte, map_mul, RatFunc.intDegree_mul (hne x hx) (hne y hy)]
    rw [← WithTop.coe_add]
    congr 1
    ring
  have hadd : ∀ x y, min (f x) (f y) ≤ f (x + y) := by
    intro x y
    by_cases hxy : x + y = 0
    · simp [f, hxy]
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    have h := hU x x.2 y y.2 (fun h ↦ hx (Subtype.ext h)) (fun h ↦ hy (Subtype.ext h))
      (fun h ↦ hxy (Subtype.ext h))
    have hxy' := hV (x + y)
    rw [IntermediateField.coe_add] at hxy'
    rw [hV x, hV y, hxy'] at h
    simp only [f, hx, hy, hxy, ↓reduceIte]
    rw [← WithTop.coe_min, WithTop.coe_le_coe]
    exact h
  exact ⟨AddValuation.of f h0 h1 hadd hmul, fun x hx ↦ by simp [AddValuation.of_apply, f, hx]⟩

/-- **Stage C3' (Lemmas 6.1-6.2, base bound).** For a unit series `h ∈ L_d`, `d = 2ⁿ`, and
`j ≥ 1`, the Euler jet `y^j a_j(h)` has normalised pole at most `(4d + 2) j` at `y = ∞`, in norm
form `deg N_{L_d/F₂(y)}(y^j a_j(h)) ≤ d (4d + 2) j`. -/
theorem artIndep_basebound (n : ℕ) (h : (ZMod 2)⟦X⟧) (hh : constantCoeff h ≠ 0)
    (hmem : (h : LaurentSeries (ZMod 2)) ∈ artTower_Ly n) (j : ℕ) (hj : 1 ≤ j)
    (hjm : ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ j * modTwoJet h j ∈ artTower_Ly n) :
    (Algebra.norm (RatFunc (ZMod 2)) (⟨_, hjm⟩ : artTower_Ly n)).intDegree ≤
      2 ^ n * (4 * 2 ^ n + 2) * j := by
  obtain ⟨η, hU, -, -, hC, hη0, hη1, hHB, -⟩ := artTowerC3_level n
  have hV := artTowerC3_V_def (artTower_Ly n) hjm
  set H : LaurentSeries (ZMod 2) := (h : LaurentSeries (ZMod 2)) with hHdef
  set Y : LaurentSeries (ZMod 2) := ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) with hYdef
  have hYX : Y = algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) RatFunc.X := by
    rw [hYdef, HahnSeries.ofPowerSeries_X, modTwo_algebraMap_X]
  have hY : Y ∈ artTower_Ly n := hYX ▸ IntermediateField.algebraMap_mem _ _
  have hY0 : Y ≠ 0 := by rw [hYX, map_ne_zero]; exact RatFunc.X_ne_zero
  have hYV : artTowerC3_V (artTower_Ly n) Y = -2 ^ n := by
    rw [hYX, artTowerC3_V_algebraMap, RatFunc.intDegree_X, (artIndep_S_basis n).1]
    push_cast
    ring
  have hH0 : H ≠ 0 := by
    intro h0
    apply hh
    have : h = 0 := HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
    rw [this, map_zero]
  have hjet : modTwoJet h j = artTowerC3_D j H / H := by
    rw [modTwoJet, artTowerC3_D_coe]
  have hD := hC H hmem j
  have h4 : (4 : ℤ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have hpos : (0 : ℤ) ≤ 2 ^ n := by positivity
  have hjz : (1 : ℤ) ≤ j := by exact_mod_cast hj
  by_cases hD0 : artTowerC3_D j H = 0
  · have hx0 : Y ^ j * modTwoJet h j = 0 := by rw [hjet, hD0, zero_div, mul_zero]
    have e : (⟨_, hjm⟩ : artTower_Ly n) = 0 := Subtype.ext hx0
    rw [e, Algebra.norm_zero, RatFunc.intDegree_zero]
    positivity
  have hGe := (hHB H hmem hH0 j hj).resolve_left hD0
  have hVx : artTowerC3_V (artTower_Ly n) (Y ^ j * modTwoJet h j) =
      j * -2 ^ n + (artTowerC3_V (artTower_Ly n) (artTowerC3_D j H) -
        artTowerC3_V (artTower_Ly n) H) := by
    rw [hjet, artTowerC3_V_mul (pow_mem hY j) (div_mem hD hmem) (pow_ne_zero j hY0)
      (div_ne_zero hD0 hH0), artTowerC3_V_pow hY hY0, hYV, artTowerC3_V_div hD hmem hD0 hH0]
  have hb : -artTowerC3_V (artTower_Ly n) (Y ^ j * modTwoJet h j) ≤ 2 * η * j := by
    rw [hVx]
    nlinarith
  have hηj : 2 * η * (j : ℤ) ≤ 2 * (2 * 4 ^ n + 2 ^ n) * j := by
    have := mul_le_mul_of_nonneg_right hη1 (by positivity : (0 : ℤ) ≤ j)
    nlinarith
  rw [h4] at hηj
  have e : (2 : ℤ) ^ n * (4 * 2 ^ n + 2) * j = 2 * (2 * (2 ^ n * 2 ^ n) + 2 ^ n) * j := by ring
  linarith

end Ising3D
