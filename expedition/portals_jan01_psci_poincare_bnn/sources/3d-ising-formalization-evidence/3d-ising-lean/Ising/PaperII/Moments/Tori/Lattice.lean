import Ising.PaperII.Moments.Tori.Cayley

/-!
# Stage ExAH: the rooted ball formula for the moment polynomials `q_m`

Tex 540-549 of `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`
((ons:root-polynomial), (ons:local-moment)): for every finite `V ⊆ ℤ³` containing the
graph-distance ball of radius `m - 1` about `o`,

`q_m(y) = -[t^m] Q_{V,o}^mag(y, t) / Q_V^mag(y, t) ∈ ℤ[y]`,

the quotient being computed in `(ℤ[y])⟦t⟧` by inversion of a series with constant term one; no
division by the volume occurs (`exAH_rooted`). Here `q_m = exAE_q m` is the frozen definition of
stage ExAE: the integer polynomial with `q_m = -m B̃_m`, `B̃_m = isoFld_fieldCoeff m` the
coefficient of `μ^m` of the formal reduced pressure of the model in a field. So this file proves
that the paper's own local construction of `q_m` gives the library's object.

Steps.

* Locality (`exAH_rootedRatio_local`, from the component swap of `ExAHSwap`): the coefficients of
  `Q_{V,o}/Q_V` through order `t^m` only depend on `V ∩ ball(o, m - 1)`; translation invariance
  (`exAH_rootedRatio_translate`). Hence a universal polynomial `exAH_rho m`, the coefficient of
  `t^m` of the rooted ratio of the ball of radius `m - 1` about the origin.
* For the plus-boundary cube `Λ_L = [0, L)³` (weights with the full lattice degree, so
  `Q_{Λ_L}` is the polynomial `Ξ_L` of the library): `m [t^m] log Q_{Λ_L} = Σ_{o ∈ Λ_L} [t^m]
  Q_{Λ_L,o}/Q_{Λ_L}` (`exAH_log_coeff_eq_sum`), evaluated at `y = e^{-4K}`.
* All sites at distance at least `m - 1` from the complement of the cube contribute
  `exAH_rho m`, the others are finitely many up to translation and their number is `O(L²)`; so
  `L^{-3} m [t^m] log Q_{Λ_L}(e^{-4K}, ·) → exAH_rho m (e^{-4K})`. The library gives the limit
  `m B̃_m(e^{-4K})` (`isoFld_coeff_tendsto`, `isoFldY_coeff_subGasLog`). Two integer polynomials
  that agree at all `e^{-4K}` are equal.
-/

open Polynomial Filter Topology
open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The rooted ratio and its locality -/

/-- The rooted ratio `Q_{V,o}^mag / Q_V^mag ∈ (ℤ[y])⟦t⟧` of (ons:local-moment): the quotient is
the product with the inverse of a series with constant term one. -/
def exAH_rootedRatio (V : Finset Site) (o : Site) : (ℤ[X])⟦X⟧ :=
  (exAH_QVo V o : (ℤ[X])⟦X⟧) * PowerSeries.invOfUnit (exAH_QV V : (ℤ[X])⟦X⟧) 1

/-- The lattice polynomial is the generating polynomial of the weight of `ExAHCayley`. -/
theorem exAH_QV_eq_cgen (V : Finset Site) : exAH_QV V = exAH_gen (exAH_cW unitVec) V := rfl

/-- The rooted lattice polynomial is the rooted generating polynomial of the weight of
`ExAHCayley`. -/
theorem exAH_QVo_eq_cgenRoot (V : Finset Site) (o : Site) :
    exAH_QVo V o = exAH_genRoot (exAH_cW unitVec) V o := rfl

/-- The constant term of `Q_V^mag` is one. -/
theorem exAH_QV_constantCoeff (V : Finset Site) :
    PowerSeries.constantCoeff ((exAH_QV V : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, exAH_QV_eq_cgen,
    exAH_gen_coeff_zero, exAH_cW_empty]

/-- **Locality.** If `V' ⊆ V` contains the part of `V` in the graph-distance ball of radius
`m - 1` about `o`, the rooted ratios of `V` and of `V'` agree through order `t^m`: a monomial of
degree at most `m` containing `o` lies in that ball, and its coefficient is unchanged by deleting
all other sites. -/
theorem exAH_rootedRatio_local (V V' : Finset Site) (o : Site) (m : ℕ) (hVV : V' ⊆ V)
    (hball : V ∩ exAH_ball o (m - 1) ⊆ V') (k : ℕ) (hk : k ≤ m) :
    PowerSeries.coeff k (exAH_rootedRatio V o) = PowerSeries.coeff k (exAH_rootedRatio V' o) := by
  refine exAH_swap_ratio (exAH_cAdj unitVec) (exAH_cW unitVec) (exAH_cW_empty unitVec)
    (exAH_cW_mul unitVec) V V' o m hVV (fun v hv hreach ↦ hball ?_) k hk
  obtain ⟨x, hx, rfl⟩ := exAH_reach_cayley unitVec id (fun _ _ ↦ rfl) o (m - 1) v hreach
  exact Finset.mem_inter.2 ⟨hv, hx⟩

/-- **Translation invariance** of the rooted ratio. -/
theorem exAH_rootedRatio_translate (V : Finset Site) (o a : Site) (ho : o ∈ V) :
    exAH_rootedRatio (V.image (· + a)) (o + a) = exAH_rootedRatio V o := by
  have hφ : ∀ (x : Site) (d : Fin 3), x + unitVec d + a = x + a + unitVec d :=
    fun x d ↦ add_right_comm x (unitVec d) a
  have hinj : Set.InjOn (· + a) (V : Set Site) := (add_left_injective a).injOn
  have hrefl : ∀ x ∈ V, ∀ y ∈ V, ∀ d, y + a = x + a + unitVec d → y = x + unitVec d := by
    intro x _ y _ d h
    have : y + a = x + unitVec d + a := by rw [h, add_right_comm]
    exact add_right_cancel this
  rw [exAH_rootedRatio, exAH_rootedRatio, exAH_QV_eq_cgen, exAH_QVo_eq_cgenRoot,
    exAH_QV_eq_cgen, exAH_QVo_eq_cgenRoot,
    exAH_gen_image unitVec unitVec (· + a) hφ V hinj hrefl,
    exAH_genRoot_image unitVec unitVec (· + a) hφ V hinj hrefl o ho]

/-- The ball about `o` is the translate of the ball about the origin. -/
theorem exAH_ball_eq_image (o : Site) (r : ℕ) :
    exAH_ball o r = (exAH_ball 0 r).image (· + o) := by
  ext x
  rw [Finset.mem_image, exAH_mem_ball]
  constructor
  · intro hx
    refine ⟨x - o, ?_, sub_add_cancel x o⟩
    rw [exAH_mem_ball]
    simpa using hx
  · rintro ⟨y, hy, rfl⟩
    rw [exAH_mem_ball] at hy
    simpa using hy

/-- The universal local coefficient: the coefficient of `t^m` of the rooted ratio of the ball of
radius `m - 1` about the origin. It is `-q_m` (`exAH_rho_eq`). -/
def exAH_rho (m : ℕ) : ℤ[X] :=
  PowerSeries.coeff m (exAH_rootedRatio (exAH_ball 0 (m - 1)) 0)

/-- For every finite `V` containing the ball of radius `m - 1` about `o`, the coefficient of
`t^m` of the rooted ratio of `V` at `o` is the universal local coefficient. -/
theorem exAH_rootedRatio_coeff_eq_rho (V : Finset Site) (o : Site) (m : ℕ)
    (hV : exAH_ball o (m - 1) ⊆ V) :
    PowerSeries.coeff m (exAH_rootedRatio V o) = exAH_rho m := by
  rw [exAH_rootedRatio_local V (exAH_ball o (m - 1)) o m hV Finset.inter_subset_right m le_rfl,
    exAH_rho, exAH_ball_eq_image o (m - 1)]
  have h := exAH_rootedRatio_translate (exAH_ball 0 (m - 1)) 0 o (exAH_self_mem_ball 0 (m - 1))
  rw [zero_add] at h
  rw [h]

/-- For every finite `V` and every `o ∈ V`, the coefficient of `t^m` of the rooted ratio of `V`
at `o` is that of a subset of the ball of radius `m - 1` about the origin, rooted at the
origin. -/
theorem exAH_rootedRatio_coeff_mem (V : Finset Site) (o : Site) (m : ℕ) (ho : o ∈ V) :
    ∃ A ∈ (exAH_ball 0 (m - 1)).powerset,
      PowerSeries.coeff m (exAH_rootedRatio V o) = PowerSeries.coeff m (exAH_rootedRatio A 0) := by
  set V' := V ∩ exAH_ball o (m - 1) with hV'
  set A := V'.image (· + -o) with hA
  have hoV' : o ∈ V' := Finset.mem_inter.2 ⟨ho, exAH_self_mem_ball o (m - 1)⟩
  have h0A : (0 : Site) ∈ A := Finset.mem_image.2 ⟨o, hoV', by simp⟩
  refine ⟨A, Finset.mem_powerset.2 fun x hx ↦ ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have hy' := exAH_mem_ball.1 (Finset.mem_inter.1 hy).2
    rw [exAH_mem_ball]
    simpa [sub_eq_add_neg] using hy'
  · rw [exAH_rootedRatio_local V V' o m Finset.inter_subset_left le_rfl m le_rfl]
    have hVA : V' = A.image (· + o) := by
      rw [hA, Finset.image_image]
      ext x
      simp
    have h := exAH_rootedRatio_translate A 0 o h0A
    rw [zero_add, ← hVA] at h
    rw [h]

/-! ### The logarithmic derivative of the plus-boundary polynomial -/

/-- Evaluation of a polynomial in `y` at `y = e^{-4K}`, as a ring homomorphism `ℤ[y] → ℝ`. -/
def exAH_ev (K : ℝ) : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) (Real.exp (-4 * K))

/-- At `y = e^{-4K}` the polynomial `Q_T^mag` is the lattice-gas polynomial of the library for
the subsets of `T` in the neighbourhood of `T` (plus boundary: all bonds of `ℤ³` meeting `S`
count): a set `S` with `e(S)` internal bonds cuts `6|S| - 2e(S)` bonds. -/
theorem exAH_map_QV (T : Finset Site) (K : ℝ) :
    PowerSeries.map (exAH_ev K) ((exAH_QV T : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) =
      ((subGasPoly (nbhd T) K T : ℝ[X]) : ℝ⟦X⟧) := by
  ext j
  rw [PowerSeries.coeff_map, Polynomial.coeff_coe, coeff_subGasPoly, exAH_QV,
    Polynomial.finsetSum_coeff, map_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Polynomial.coeff_monomial_apply]
  split_ifs with h
  · have hc := cutCount_nbhd_add_two_mul T S (Finset.mem_powerset.1 hS)
    have hb := quickLc_card_bonds_le S
    have hc2 : (cutCount (nbhd T) S : ℝ) = 2 * ((3 * S.card - (bonds S).card : ℕ) : ℝ) := by
      have h2 : cutCount (nbhd T) S = 2 * (3 * S.card - (bonds S).card) := by omega
      exact_mod_cast h2
    rw [exAH_ev, coe_eval₂RingHom, eval₂_X_pow, ← Real.exp_natCast_mul, hc2]
    congr 1
    ring
  · exact map_zero _

/-- **The local logarithmic derivative.** For a finite `T ⊆ ℤ³` and `m = n + 1 ≥ 1`,
`m [t^m] log Q_T^mag(e^{-4K}, t) = Σ_{o ∈ T} [t^m] (Q_{T,o}^mag / Q_T^mag)(e^{-4K}, t)`: the Euler
derivative of the logarithm is the sum of the rooted ratios. -/
theorem exAH_log_coeff_eq_sum (T : Finset Site) (K : ℝ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (subGasLog (nbhd T) K T) * ((n : ℝ) + 1) =
      ∑ o ∈ T, exAH_ev K (PowerSeries.coeff (n + 1) (exAH_rootedRatio T o)) := by
  set q : (ℤ[X])⟦X⟧ := ((exAH_QV T : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) - 1 with hq
  have hq0 : PowerSeries.constantCoeff q = 0 := by
    rw [hq, map_sub, exAH_QV_constantCoeff, map_one, sub_self]
  have h := quickLc_coeff_log_subst_map (exAH_ev K) hq0 n
  have hmap : PowerSeries.map (exAH_ev K) q = ((subGasPoly (nbhd T) K T : ℝ[X]) : ℝ⟦X⟧) - 1 := by
    rw [hq, map_sub, map_one, exAH_map_QV]
  rw [hmap] at h
  have h1 : (1 : (ℤ[X])⟦X⟧) + q = ((exAH_QV T : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) := by
    rw [hq]
    ring
  have h2 : d⁄dX q = ((derivative (exAH_QV T) : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) := by
    rw [hq, map_sub, PowerSeries.derivative_coe]
    simp
  rw [subGasLog, h, h1, h2, ← map_sum]
  congr 1
  have h3 : (PowerSeries.X : (ℤ[X])⟦X⟧) *
      (((derivative (exAH_QV T) : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) *
        PowerSeries.invOfUnit ((exAH_QV T : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) 1) =
      ∑ o ∈ T, exAH_rootedRatio T o := by
    simp only [exAH_rootedRatio]
    rw [← Finset.sum_mul, ← mul_assoc]
    congr 1
    rw [← Polynomial.coe_X, ← Polynomial.coe_mul, exAH_QV_eq_cgen, exAH_X_mul_derivative_gen,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    rfl
  rw [← PowerSeries.coeff_succ_X_mul, h3, map_sum]

/-- **The library limit.** For every real `K`, `L^{-3} [t^m] log Q_{Λ_L}^mag(e^{-4K}, t)`
converges to `B̃_m(e^{-4K})`, where `Λ_L = [0, L)³` with plus boundary and `B̃_m` is the
coefficient of `μ^m` of the formal reduced pressure in a field. -/
theorem exAH_tendsto_log_coeff (K : ℝ) (m : ℕ) :
    Tendsto (fun L : ℕ ↦
        PowerSeries.coeff m (subGasLog (nbhd (lowT_cube L)) K (lowT_cube L)) / (L : ℝ) ^ 3)
      atTop (𝓝 (aeval (Real.exp (-4 * K)) (isoFld_fieldCoeff m))) := by
  have h : ∀ L : ℕ,
      PowerSeries.coeff m (subGasLog (nbhd (lowT_cube L)) K (lowT_cube L)) / (L : ℝ) ^ 3 =
        ∑ j ∈ Finset.range (3 * m + 1),
          ((MvPowerSeries.coeff (lowT_mono m j) (isoFld_logXi L) / (L : ℚ) ^ 3 : ℚ) : ℝ) *
            Real.exp (-4 * K) ^ j := by
    intro L
    rw [isoFldY_coeff_subGasLog (Finset.Subset.refl _), Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [isoFldM_logXi_eq]
    push_cast
    ring
  simp only [h]
  rw [isoFld_fieldCoeff, map_sum]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  rw [aeval_monomial]
  exact (isoFld_coeff_tendsto (lowT_mono m j)).mul_const _

/-! ### The interior of the cube and the averaging argument -/

/-- The sites of the cube `[0, L)³` at distance at least `r` from its complement: the cube
`[r, L - r)³`. -/
def exAH_inner (r L : ℕ) : Finset Site :=
  (box fun _ ↦ L - 2 * r).image (· + fun _ ↦ (r : ℤ))

/-- The coordinates of a site of the interior lie in `[r, L - r)`. -/
theorem exAH_inner_bounds (r L : ℕ) (o : Site) (ho : o ∈ exAH_inner r L) (d : Fin 3) :
    (r : ℤ) ≤ o d ∧ o d + r < L := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ho
  rw [mem_box] at hx
  have := hx d
  simp only [Pi.add_apply]
  constructor <;> omega

/-- The interior is contained in the cube. -/
theorem exAH_inner_subset (r L : ℕ) : exAH_inner r L ⊆ lowT_cube L := by
  intro o ho
  rw [lowT_cube, mem_box]
  intro d
  have := exAH_inner_bounds r L o ho d
  constructor <;> omega

/-- The interior has `(L - 2r)³` sites. -/
theorem exAH_inner_card (r L : ℕ) : (exAH_inner r L).card = (L - 2 * r) ^ 3 := by
  rw [exAH_inner, Finset.card_image_of_injective _ (add_left_injective _), card_box]
  ring

/-- The ball of radius `r` about a site of the interior lies in the cube. -/
theorem exAH_ball_subset_cube (r L : ℕ) (o : Site) (ho : o ∈ exAH_inner r L) :
    exAH_ball o r ⊆ lowT_cube L := by
  intro y hy
  rw [exAH_mem_ball] at hy
  rw [lowT_cube, mem_box]
  intro d
  have h1 : |y d - o d| ≤ (r : ℤ) :=
    (Finset.single_le_sum (f := fun i ↦ |y i - o i|)
      (fun i _ ↦ abs_nonneg _) (Finset.mem_univ d)).trans hy
  have h2 := abs_le.1 h1
  have := exAH_inner_bounds r L o ho d
  constructor <;> omega

/-- **Averaging over the cube.** A family of site functions on the cubes that is equal to a
constant `c` on the interior and bounded by `C` everywhere has spatial average tending to `c`:
the boundary layer has `L³ - (L - 2r)³ = O(L²)` sites. -/
theorem exAH_tendsto_avg (r : ℕ) (a : ℕ → Site → ℝ) (c C : ℝ)
    (hin : ∀ L, ∀ o ∈ exAH_inner r L, a L o = c)
    (hbd : ∀ L, ∀ o ∈ lowT_cube L, |a L o| ≤ C) :
    Tendsto (fun L : ℕ ↦ (∑ o ∈ lowT_cube L, a L o) / (L : ℝ) ^ 3) atTop (𝓝 c) := by
  have hu := tendsto_natSub_div_self_real (2 * r)
  have hg : Tendsto (fun L : ℕ ↦ (|c| + C) * (1 - (((L - 2 * r : ℕ) : ℝ) / (L : ℝ)) ^ 3)) atTop
      (𝓝 0) := by
    have := ((hu.pow 3).const_sub 1).const_mul (|c| + C)
    simpa using this
  have hmain : Tendsto (fun L : ℕ ↦ (∑ o ∈ lowT_cube L, a L o) / (L : ℝ) ^ 3 - c) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
    have hsub := exAH_inner_subset r L
    have hsplit : ∑ o ∈ lowT_cube L, a L o =
        ∑ o ∈ lowT_cube L \ exAH_inner r L, a L o + ((L - 2 * r : ℕ) : ℝ) ^ 3 * c := by
      rw [← Finset.sum_sdiff hsub, Finset.sum_congr rfl (hin L), Finset.sum_const,
        exAH_inner_card, nsmul_eq_mul]
      push_cast
      ring
    have hcard : ((lowT_cube L \ exAH_inner r L).card : ℝ) =
        (L : ℝ) ^ 3 - ((L - 2 * r : ℕ) : ℝ) ^ 3 := by
      rw [Finset.card_sdiff_of_subset hsub, exAH_inner_card, lowT_cube, card_box,
        Nat.cast_sub (by
          have : L - 2 * r ≤ L := Nat.sub_le _ _
          calc (L - 2 * r) ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left this 3
            _ = L * L * L := by ring)]
      push_cast
      ring
    have hE : |∑ o ∈ lowT_cube L \ exAH_inner r L, a L o| ≤
        ((L : ℝ) ^ 3 - ((L - 2 * r : ℕ) : ℝ) ^ 3) * C := by
      calc |∑ o ∈ lowT_cube L \ exAH_inner r L, a L o|
          ≤ ∑ o ∈ lowT_cube L \ exAH_inner r L, |a L o| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _o ∈ lowT_cube L \ exAH_inner r L, C :=
            Finset.sum_le_sum fun o ho ↦ hbd L o (Finset.mem_sdiff.1 ho).1
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hle : ((L - 2 * r : ℕ) : ℝ) ^ 3 ≤ (L : ℝ) ^ 3 := by
      have : ((L - 2 * r : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le _ _
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 3
    have hrw : (∑ o ∈ lowT_cube L, a L o) / (L : ℝ) ^ 3 - c =
        (∑ o ∈ lowT_cube L \ exAH_inner r L, a L o) / (L : ℝ) ^ 3 -
          c * (1 - (((L - 2 * r : ℕ) : ℝ) / (L : ℝ)) ^ 3) := by
      rw [hsplit, div_pow]
      field_simp
      ring
    have hfrac : (1 - (((L - 2 * r : ℕ) : ℝ) / (L : ℝ)) ^ 3) =
        ((L : ℝ) ^ 3 - ((L - 2 * r : ℕ) : ℝ) ^ 3) / (L : ℝ) ^ 3 := by
      rw [div_pow]
      field_simp
    have hnn : 0 ≤ 1 - (((L - 2 * r : ℕ) : ℝ) / (L : ℝ)) ^ 3 := by
      rw [hfrac]
      exact div_nonneg (sub_nonneg.2 hle) hLpos.le
    rw [Real.norm_eq_abs, hrw]
    calc |(∑ o ∈ lowT_cube L \ exAH_inner r L, a L o) / (L : ℝ) ^ 3 -
          c * (1 - (((L - 2 * r : ℕ) : ℝ) / (L : ℝ)) ^ 3)|
        ≤ |(∑ o ∈ lowT_cube L \ exAH_inner r L, a L o) / (L : ℝ) ^ 3| +
          |c * (1 - (((L - 2 * r : ℕ) : ℝ) / (L : ℝ)) ^ 3)| := abs_sub _ _
      _ ≤ C * (1 - (((L - 2 * r : ℕ) : ℝ) / (L : ℝ)) ^ 3) +
          |c| * (1 - (((L - 2 * r : ℕ) : ℝ) / (L : ℝ)) ^ 3) := by
          refine add_le_add ?_ ?_
          · rw [abs_div, abs_of_pos hLpos, hfrac, mul_div_assoc', div_le_div_iff_of_pos_right hLpos,
              mul_comm]
            exact hE
          · rw [abs_mul, abs_of_nonneg hnn]
      _ = _ := by ring
  have := hmain.add_const c
  simpa using this

/-! ### The universal local coefficient is `-q_m` -/

/-- At `y = e^{-4K}` the universal local coefficient is `m B̃_m(e^{-4K})`, `m ≥ 1`. -/
theorem exAH_ev_rho (K : ℝ) (n : ℕ) :
    exAH_ev K (exAH_rho (n + 1)) =
      aeval (Real.exp (-4 * K)) (isoFld_fieldCoeff (n + 1)) * ((n : ℝ) + 1) := by
  set a : ℕ → Site → ℝ := fun L o ↦
    exAH_ev K (PowerSeries.coeff (n + 1) (exAH_rootedRatio (lowT_cube L) o)) with ha
  set C : ℝ := ∑ A ∈ (exAH_ball 0 (n + 1 - 1)).powerset,
    |exAH_ev K (PowerSeries.coeff (n + 1) (exAH_rootedRatio A 0))| with hC
  have hin : ∀ L, ∀ o ∈ exAH_inner (n + 1 - 1) L, a L o = exAH_ev K (exAH_rho (n + 1)) := by
    intro L o ho
    rw [ha]
    simp only
    rw [exAH_rootedRatio_coeff_eq_rho _ o (n + 1) (exAH_ball_subset_cube _ L o ho)]
  have hbd : ∀ L, ∀ o ∈ lowT_cube L, |a L o| ≤ C := by
    intro L o ho
    obtain ⟨A, hA, hAeq⟩ := exAH_rootedRatio_coeff_mem (lowT_cube L) o (n + 1) ho
    rw [ha]
    simp only
    rw [hAeq, hC]
    exact Finset.single_le_sum
      (f := fun A ↦ |exAH_ev K (PowerSeries.coeff (n + 1) (exAH_rootedRatio A 0))|)
      (fun _ _ ↦ abs_nonneg _) hA
  have h1 := exAH_tendsto_avg (n + 1 - 1) a _ C hin hbd
  have h2 := (exAH_tendsto_log_coeff K (n + 1)).mul_const ((n : ℝ) + 1)
  refine tendsto_nhds_unique h1 (h2.congr fun L ↦ ?_)
  rw [ha]
  simp only
  rw [← exAH_log_coeff_eq_sum]
  ring

/-- The image of the universal local coefficient in `ℚ[y]` is `m B̃_m`, `m ≥ 1`. -/
theorem exAH_rho_map (m : ℕ) (hm : 1 ≤ m) :
    (exAH_rho m).map (Int.castRingHom ℚ) = (m : ℚ) • isoFld_fieldCoeff m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hinj : Function.Injective (Polynomial.map (algebraMap ℚ ℝ)) :=
    Polynomial.map_injective _ (algebraMap ℚ ℝ).injective
  apply hinj
  have hS : (Set.range fun K : ℝ ↦ Real.exp (-4 * K)).Infinite := by
    refine Set.infinite_range_of_injective fun a b h ↦ ?_
    have h1 : -4 * a = -4 * b := Real.exp_injective h
    linarith
  refine Polynomial.eq_of_infinite_eval_eq _ _ (hS.mono ?_)
  rintro _ ⟨K, rfl⟩
  have h1 := exAH_ev_rho K n
  have h3 : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
    RingHom.ext_int _ _
  change Polynomial.eval (Real.exp (-4 * K)) _ = Polynomial.eval (Real.exp (-4 * K)) _
  rw [Polynomial.map_map, h3, Polynomial.eval_map, Polynomial.eval_map, ← Polynomial.aeval_def,
    map_smul, Rat.smul_def]
  rw [exAH_ev, coe_eval₂RingHom] at h1
  rw [h1]
  push_cast
  ring

/-- **The universal local coefficient is `-q_m`**, `m ≥ 1`. -/
theorem exAH_rho_eq (m : ℕ) (hm : 1 ≤ m) : exAH_rho m = -exAE_q m := by
  have hinj : Function.Injective (Polynomial.map (Int.castRingHom ℚ)) :=
    Polynomial.map_injective _ Int.cast_injective
  apply hinj
  rw [exAH_rho_map m hm, Polynomial.map_neg, exAE_q_map, neg_smul, neg_neg]

/-- **The rooted ball formula (ons:local-moment).** For `m ≥ 1`, every finite `V ⊆ ℤ³`
containing the graph-distance ball of radius `m - 1` about `o` satisfies
`q_m(y) = -[t^m] Q_{V,o}^mag(y, t) / Q_V^mag(y, t)` in `ℤ[y]`. -/
theorem exAH_rooted (m : ℕ) (hm : 1 ≤ m) (V : Finset Site) (o : Site)
    (hV : exAH_ball o (m - 1) ⊆ V) :
    -PowerSeries.coeff m ((exAH_QVo V o : (ℤ[X])⟦X⟧) *
      PowerSeries.invOfUnit (exAH_QV V : (ℤ[X])⟦X⟧) 1) = exAE_q m := by
  have h := exAH_rootedRatio_coeff_eq_rho V o m hV
  rw [exAH_rootedRatio] at h
  rw [h, exAH_rho_eq m hm, neg_neg]

/-- "For a given `n`, one ball of radius `n - 1` suffices for all `1 ≤ m ≤ n`." -/
theorem exAH_rooted_of_le (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (V : Finset Site) (o : Site)
    (hV : exAH_ball o (n - 1) ⊆ V) :
    -PowerSeries.coeff m ((exAH_QVo V o : (ℤ[X])⟦X⟧) *
      PowerSeries.invOfUnit (exAH_QV V : (ℤ[X])⟦X⟧) 1) = exAE_q m :=
  exAH_rooted m hm V o ((exAH_ball_mono o (by omega)).trans hV)

/-- `deg q_m ≤ 3m`: every coefficient of `t^k` in the numerator and the denominator of the
rooted quotient has `y`-degree at most `3k`. Here it is read off from the library form
`q_m = -m B̃_m`, `B̃_m` being a sum of monomials of degree at most `3m`. -/
theorem exAH_q_natDegree_le (m : ℕ) : (exAE_q m).natDegree ≤ 3 * m := by
  have h : ((exAE_q m).map (Int.castRingHom ℚ)).natDegree ≤ 3 * m := by
    rw [exAE_q_map, isoFld_fieldCoeff]
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    exact (Polynomial.natDegree_monomial_le _).trans (by
      have := Finset.mem_range.1 hj
      omega)
  rwa [Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at h

end

end Ising3D
