import Ising.PaperI.Arithmetic.Ramification.Definitions

/-!
# Helpers for `CombRDRelBase`: the branch `y(1+y)³ = x` inside `𝔽₂((x))`

In `Ω = 𝔽₂((x))` the equation `r(1+r)³ = x` has exactly one solution (the branch `y = x + …`);
the other three roots of `T⁴ + T³ + T² + T + x` are not in `Ω`. Consequently, for every
intermediate field `K` of `Ω/𝔽₂(x)` that is normal over `𝔽₂(x)`, the polynomial stays
irreducible over `K`: `[K(y) : K] = 4` (`combRD_relBase_minpoly_normal`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

open Polynomial

/-- The order of `x = algebraMap 𝔽 Ω X` in `𝔽₂((x))` is `1`. -/
theorem combRD_relBase_orderTop_x : (algebraMap 𝔽 Ω RatFunc.X).orderTop = 1 := by
  rw [RatFunc.coe_X]
  exact HahnSeries.orderTop_single one_ne_zero

/-- A solution of `r(1+r)³ = x` in `𝔽₂((x))` has positive order. -/
theorem combRD_relBase_orderTop_pos {r : Ω} (hr : r * (1 + r) ^ 3 = algebraMap 𝔽 Ω RatFunc.X) :
    0 < r.orderTop := by
  have h := congrArg HahnSeries.orderTop hr
  rw [combRD_relBase_orderTop_x, pow_succ, pow_succ, pow_one, HahnSeries.orderTop_mul,
    HahnSeries.orderTop_mul, HahnSeries.orderTop_mul] at h
  have hr0 : r.orderTop ≠ ⊤ := by
    intro h0
    simp [h0] at h
  have hs0 : (1 + r).orderTop ≠ ⊤ := by
    intro h0
    simp [h0] at h
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hr0
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hs0
  rw [← ha, ← hb] at h
  norm_cast at h
  rw [← ha]
  norm_cast
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · have h1 : (1 + r).orderTop = r.orderTop := by
      refine HahnSeries.orderTop_add_eq_right ?_
      rw [HahnSeries.orderTop_one, ← ha]
      exact_mod_cast hlt
    rw [← ha, ← hb] at h1
    have : b = a := by exact_mod_cast h1
    omega
  · have h1 : min (1 : Ω).orderTop r.orderTop ≤ (1 + r).orderTop :=
      HahnSeries.min_orderTop_le_orderTop_add
    rw [HahnSeries.orderTop_one, ← ha, ← hb, heq] at h1
    have : (0 : ℤ) ≤ b := by exact_mod_cast h1
    omega

/-- **Uniqueness of the branch**: `r(1+r)³ = x` has at most one solution in `𝔽₂((x))`. -/
theorem combRD_relBase_root_unique {r s : Ω}
    (hr : r * (1 + r) ^ 3 = algebraMap 𝔽 Ω RatFunc.X)
    (hs : s * (1 + s) ^ 3 = algebraMap 𝔽 Ω RatFunc.X) : r = s := by
  have h2 : (2 : Ω) = 0 := artTowerC5_two_eq_zero
  have hadd : ∀ a b : Ω, 0 < a.orderTop → 0 < b.orderTop → 0 < (a + b).orderTop :=
    fun a b ha hb ↦ lt_of_lt_of_le (lt_min ha hb) HahnSeries.min_orderTop_le_orderTop_add
  have hmul : ∀ a b : Ω, 0 < a.orderTop → 0 < b.orderTop → 0 < (a * b).orderTop := by
    intro a b ha hb
    rw [HahnSeries.orderTop_mul]
    exact lt_of_lt_of_le hb (le_add_of_nonneg_left ha.le)
  have hr0 := combRD_relBase_orderTop_pos hr
  have hs0 := combRD_relBase_orderTop_pos hs
  set ε : Ω := (r + s) + (r * r + r * s + s * s) + (r * r * r + r * r * s + r * s * s + s * s * s)
    with hε
  have hε0 : 0 < ε.orderTop := by
    refine hadd _ _ (hadd _ _ (hadd _ _ hr0 hs0) (hadd _ _ (hadd _ _ ?_ ?_) ?_)) ?_
    · exact hmul _ _ hr0 hr0
    · exact hmul _ _ hr0 hs0
    · exact hmul _ _ hs0 hs0
    refine hadd _ _ (hadd _ _ (hadd _ _ ?_ ?_) ?_) ?_
    · exact hmul _ _ (hmul _ _ hr0 hr0) hr0
    · exact hmul _ _ (hmul _ _ hr0 hr0) hs0
    · exact hmul _ _ (hmul _ _ hr0 hs0) hs0
    · exact hmul _ _ (hmul _ _ hs0 hs0) hs0
  have hE : (1 + ε) ≠ 0 := by
    intro h0
    have h1 : (1 + ε).orderTop = (1 : Ω).orderTop := by
      refine HahnSeries.orderTop_add_eq_left ?_
      rw [HahnSeries.orderTop_one]
      exact hε0
    rw [h0, HahnSeries.orderTop_one, HahnSeries.orderTop_zero] at h1
    exact WithTop.top_ne_coe h1
  have hfac : (r - s) * (1 + ε) = 0 := by
    rw [hε]
    linear_combination hr - hs - (r - s) * (r + s + r ^ 2 + r * s + s ^ 2) * h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hE)

/-- The quartic `T⁴ + T³ + T² + T + x ∈ 𝔽₂(x)[T]`, i.e. `T(1+T)³ - x` in characteristic two. -/
def combRD_relBase_quartic : 𝔽[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + C RatFunc.X

/-- The cofactor `(T⁴ + T³ + T² + T + x)/(T - y)` over `Ω` for a root `y`. -/
def combRD_relBase_cof (y : Ω) : Polynomial Ω :=
  X ^ 3 + C (y + 1) * X ^ 2 + C (y ^ 2 + y + 1) * X + C (y ^ 3 + y ^ 2 + y + 1)

/-- The quartic is monic. -/
theorem combRD_relBase_quartic_monic : combRD_relBase_quartic.Monic := by
  unfold combRD_relBase_quartic
  monicity!

/-- The quartic has degree `4`. -/
theorem combRD_relBase_quartic_natDegree : combRD_relBase_quartic.natDegree = 4 := by
  unfold combRD_relBase_quartic
  compute_degree!

/-- The cofactor has degree `3`. -/
theorem combRD_relBase_cof_natDegree (y : Ω) : (combRD_relBase_cof y).natDegree = 3 := by
  unfold combRD_relBase_cof
  compute_degree!

/-- `x ≠ 0` in `Ω`. -/
theorem combRD_relBase_x_ne_zero : algebraMap 𝔽 Ω RatFunc.X ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap 𝔽 Ω).injective).mpr RatFunc.X_ne_zero

section Root

variable {y : Ω} (hy : y * (1 + y) ^ 3 = algebraMap 𝔽 Ω RatFunc.X)

include hy

/-- `y` is a root of the quartic. -/
theorem combRD_relBase_aeval_quartic : aeval y combRD_relBase_quartic = 0 := by
  have h2 : (2 : Ω) = 0 := artTowerC5_two_eq_zero
  have e : aeval y combRD_relBase_quartic =
      y ^ 4 + y ^ 3 + y ^ 2 + y + algebraMap 𝔽 Ω RatFunc.X := by
    simp [combRD_relBase_quartic]
  rw [e]
  linear_combination hy + (algebraMap 𝔽 Ω RatFunc.X - y ^ 2 - y ^ 3) * h2

/-- Over `Ω` the quartic factors as `(T - y) · h₀`. -/
theorem combRD_relBase_quartic_map :
    combRD_relBase_quartic.map (algebraMap 𝔽 Ω) = (X - C y) * combRD_relBase_cof y := by
  have h2 : (2 : Polynomial Ω) = 0 := by
    rw [← map_ofNat (C : Ω →+* Polynomial Ω) 2, artTowerC5_two_eq_zero, map_zero]
  have hyC : C y * (1 + C y) ^ 3 = C (algebraMap 𝔽 Ω RatFunc.X) := by
    rw [← hy]
    simp only [map_mul, map_pow, map_add, map_one]
  simp only [combRD_relBase_quartic, combRD_relBase_cof, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, map_add, map_pow, map_one]
  linear_combination hyC + (C (algebraMap 𝔽 Ω RatFunc.X) - C y ^ 2 - C y ^ 3) * h2

/-- `h₀(y) ≠ 0`: `y` is a simple root. -/
theorem combRD_relBase_cof_eval_self : (combRD_relBase_cof y).eval y ≠ 0 := by
  have h2 : (2 : Ω) = 0 := artTowerC5_two_eq_zero
  have e : (combRD_relBase_cof y).eval y = (1 + y) ^ 2 := by
    simp only [combRD_relBase_cof, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    linear_combination (2 * y ^ 3 + y ^ 2) * h2
  rw [e]
  intro h0
  have h1 : 1 + y = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h0
  rw [h1, zero_pow (by norm_num), mul_zero] at hy
  exact combRD_relBase_x_ne_zero hy.symm

/-- `h₀` has no root in `Ω`. -/
theorem combRD_relBase_cof_no_root (r : Ω) : (combRD_relBase_cof y).eval r ≠ 0 := by
  intro h0
  have h2 : (2 : Ω) = 0 := artTowerC5_two_eq_zero
  have hq := congrArg (eval r) (combRD_relBase_quartic_map hy)
  rw [eval_mul, h0, mul_zero, eval_map_algebraMap] at hq
  have e : aeval r combRD_relBase_quartic =
      r ^ 4 + r ^ 3 + r ^ 2 + r + algebraMap 𝔽 Ω RatFunc.X := by
    simp [combRD_relBase_quartic]
  rw [e] at hq
  have hr : r * (1 + r) ^ 3 = algebraMap 𝔽 Ω RatFunc.X := by
    linear_combination hq + (r ^ 2 + r ^ 3 - algebraMap 𝔽 Ω RatFunc.X) * h2
  rw [combRD_relBase_root_unique hr hy] at h0
  exact combRD_relBase_cof_eval_self hy h0

/-- `h₀` is irreducible over `Ω`. -/
theorem combRD_relBase_cof_irreducible : Irreducible (combRD_relBase_cof y) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun r ↦ ?_
  · rw [combRD_relBase_cof_natDegree]
    decide
  · exact combRD_relBase_cof_no_root hy r

/-- `y` is integral over `𝔽₂(x)`. -/
theorem combRD_relBase_isIntegral_y : IsIntegral 𝔽 y :=
  ⟨combRD_relBase_quartic, combRD_relBase_quartic_monic, combRD_relBase_aeval_quartic hy⟩

/-- If `[𝔽(y) : 𝔽] = 4`, the minimal polynomial of `y` over `𝔽₂(x)` is the quartic. -/
theorem combRD_relBase_minpoly_eq (h4 : (minpoly 𝔽 y).natDegree = 4) :
    minpoly 𝔽 y = combRD_relBase_quartic := by
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (combRD_relBase_isIntegral_y hy))
    combRD_relBase_quartic_monic (minpoly.dvd 𝔽 y (combRD_relBase_aeval_quartic hy)) ?_).symm
  rw [h4, combRD_relBase_quartic_natDegree]

/-- `y` lies in no intermediate field `K` of `Ω` that is normal over `𝔽₂(x)` (its conjugates
are not in `Ω`). -/
theorem combRD_relBase_not_mem_normal (h4 : (minpoly 𝔽 y).natDegree = 4)
    (K : IntermediateField 𝔽 Ω) [Normal 𝔽 K] : y ∉ K := by
  intro hyK
  set y' : K := ⟨y, hyK⟩ with hy'
  have hmin : minpoly 𝔽 y' = combRD_relBase_quartic := by
    rw [← minpoly.algebraMap_eq (algebraMap K Ω).injective y']
    exact combRD_relBase_minpoly_eq hy h4
  have hspl := Normal.splits ‹Normal 𝔽 K› y'
  rw [hmin] at hspl
  have hroot : IsRoot (combRD_relBase_quartic.map (algebraMap 𝔽 K)) y' := by
    rw [IsRoot, eval_map_algebraMap, ← hmin]
    exact minpoly.aeval 𝔽 y'
  have hfac := mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hfK0 : combRD_relBase_quartic.map (algebraMap 𝔽 K) ≠ 0 :=
    (combRD_relBase_quartic_monic.map _).ne_zero
  have hspl' := hspl.of_dvd hfK0 (Dvd.intro_left _ hfac)
  have hdeg : (combRD_relBase_quartic.map (algebraMap 𝔽 K) /ₘ (X - C y')).natDegree = 3 := by
    rw [natDegree_divByMonic _ (monic_X_sub_C y'), natDegree_map,
      combRD_relBase_quartic_natDegree, natDegree_X_sub_C]
  obtain ⟨r, hr⟩ := hspl'.exists_eval_eq_zero (by
    rw [degree_eq_natDegree (fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega), hdeg]
    decide)
  have hmap : (combRD_relBase_quartic.map (algebraMap 𝔽 K) /ₘ (X - C y')).map (algebraMap K Ω) =
      combRD_relBase_cof y := by
    have e := congrArg (Polynomial.map (algebraMap K Ω)) hfac
    rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq, combRD_relBase_quartic_map hy] at e
    exact mul_left_cancel₀ (X_sub_C_ne_zero y) e
  apply combRD_relBase_cof_no_root hy (algebraMap K Ω r)
  rw [← hmap, eval_map, eval₂_at_apply, hr, map_zero]

/-- **`[K(y) : K] = 4`** for every intermediate field `K` of `Ω/𝔽₂(x)` normal over `𝔽₂(x)`,
provided `[𝔽₂(x)(y) : 𝔽₂(x)] = 4`. -/
theorem combRD_relBase_minpoly_normal (h4 : (minpoly 𝔽 y).natDegree = 4)
    (K : IntermediateField 𝔽 Ω) [Normal 𝔽 K] : (minpoly K y).natDegree = 4 := by
  have hint := combRD_relBase_isIntegral_y hy
  obtain ⟨h, hfac⟩ := minpoly.dvd_map_of_isScalarTower 𝔽 K y
  rw [combRD_relBase_minpoly_eq hy h4] at hfac
  have hfK0 : combRD_relBase_quartic.map (algebraMap 𝔽 K) ≠ 0 :=
    (combRD_relBase_quartic_monic.map _).ne_zero
  have hg0 : minpoly K y ≠ 0 := minpoly.ne_zero hint.tower_top
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hfac
    exact hfK0 hfac
  have hΩ := congrArg (Polynomial.map (algebraMap K Ω)) hfac
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, combRD_relBase_quartic_map hy,
    Polynomial.map_mul] at hΩ
  have hgroot : IsRoot ((minpoly K y).map (algebraMap K Ω)) y := by
    rw [IsRoot, eval_map_algebraMap]
    exact minpoly.aeval K y
  have hg₂ := mul_divByMonic_eq_iff_isRoot.mpr hgroot
  rw [← hg₂, mul_assoc] at hΩ
  have hcof := mul_left_cancel₀ (X_sub_C_ne_zero y) hΩ
  rcases (combRD_relBase_cof_irreducible hy).isUnit_or_isUnit hcof with hu | hu
  · exfalso
    have h1 : ((minpoly K y).map (algebraMap K Ω)).natDegree = 1 := by
      rw [← hg₂, natDegree_mul (X_sub_C_ne_zero y) hu.ne_zero, natDegree_X_sub_C,
        natDegree_eq_zero_of_isUnit hu]
    rw [natDegree_map] at h1
    obtain ⟨z, hz⟩ := minpoly.natDegree_eq_one_iff.mp h1
    apply combRD_relBase_not_mem_normal hy h4 K
    rw [← hz]
    exact z.2
  · have h0 : h.natDegree = 0 := by
      rw [← natDegree_map (algebraMap K Ω)]
      exact natDegree_eq_zero_of_isUnit hu
    have e := congrArg natDegree hfac
    rw [natDegree_map, combRD_relBase_quartic_natDegree, natDegree_mul hg0 hh0, h0] at e
    omega

end Root

end

end Ising3D
