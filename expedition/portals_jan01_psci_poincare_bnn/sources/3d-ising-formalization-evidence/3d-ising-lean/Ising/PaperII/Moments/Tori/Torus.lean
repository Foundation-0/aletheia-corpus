import Ising.PaperII.Moments.Tori.Lattice

/-!
# Stage ExAH: stabilisation of the torus power sums and of the down-spin density

Tex 534-538 and 801-805 of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`.

* `exAH_torus_stab` (ons:power-sums): for `m ≥ 1` and every torus of side `L ≥ 2m`,
  `q_{L,m}(y) = -[t^m] t ∂_t Q_L / (N_L Q_L)` IS the integer polynomial `q_m(y)` ("for `m` fixed,
  it stabilizes to an integer polynomial `q_m(y)` of degree at most `3m` for sufficiently large
  `L`"). The paper gives no threshold; `L ≥ 2m` is what the locality argument yields (the stage
  plan asked for `L ≥ 2m + 1`, which is implied).
* `exAH_rhoL_coeff`, `exAH_rho_stab` (tex 801-805): the coefficients of the down-spin density
  `ρ_L = (ζ/N) ∂_ζ log Q_L` are `-q_{L,m}`, hence `-q_m` for `L ≥ 2m`, of `y`-degree at most
  `3m`; odd `L` are included ("the locality argument applies to all sufficiently large tori, not
  just the even-sided subsequence").

Proof. By translation invariance in the form `t ∂_t Q_L = Σ_o Q_{L,o}`, the normalised derivative
is the average over the roots `o` of the rooted ratios `Q_{L,o}/Q_L`. By the component swap the
coefficient of `t^m` of the rooted ratio at `o` only sees the image of the lattice ball of radius
`m - 1` under `x ↦ o + (x mod L)`. For `L ≥ 2m` this map is injective on the ball and reflects
adjacency, so the rooted ball of the torus "is identical to the lattice ball" and the coefficient
is the universal local coefficient `exAH_rho m = -q_m` of `ExAHLattice`.
-/

open Polynomial
open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The torus as a lattice with three generators -/

/-- The torus polynomial is the generating polynomial of the weight of `ExAHCayley` for the
generators `infraUnit L`. -/
theorem exAH_Q_eq_cgen (L : ℕ) [NeZero L] :
    exAH_Q L = exAH_gen (exAH_cW (infraUnit L)) Finset.univ := by
  rw [exAH_Q, exAH_gen, Finset.powerset_univ]
  rfl

/-- The constant term of `Q_L^mag` is one. -/
theorem exAH_Q_constantCoeff (L : ℕ) [NeZero L] :
    PowerSeries.constantCoeff ((exAH_Q L : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, exAH_Q_eq_cgen,
    exAH_gen_coeff_zero, exAH_cW_empty]

/-- Two sites of `ℤ³` with the same reduction modulo `L` whose coordinates differ by less than
`L` are equal. -/
theorem exAH_embed_eq (L : ℕ) (x y : Site) (h : ∀ i, |x i - y i| < (L : ℤ))
    (he : infraEmbed L x = infraEmbed L y) : x = y := by
  funext i
  have h1 : ((x i : ℤ) : ZMod L) = ((y i : ℤ) : ZMod L) := congrFun he i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have h2 : |y i - x i| < (L : ℤ) := by
    rw [abs_sub_comm]
    exact h i
  have h3 := Int.eq_zero_of_abs_lt_dvd h1 h2
  omega

/-- A coordinate of a site of the ball of radius `r` about the origin is at most `r` in absolute
value. -/
theorem exAH_ball_coord (r : ℕ) (x : Site) (hx : x ∈ exAH_ball 0 r) (i : Fin 3) :
    |x i| ≤ (r : ℤ) := by
  rw [exAH_mem_ball] at hx
  have h := Finset.single_le_sum (f := fun j ↦ |x j - (0 : Site) j|) (fun j _ ↦ abs_nonneg _)
    (Finset.mem_univ i)
  simp only [Pi.zero_apply, sub_zero] at h hx
  exact h.trans hx

/-- The chart `x ↦ o + (x mod L)` of the torus about `o` respects the generators. -/
theorem exAH_chart_add (L : ℕ) (o : InfraSite L) (x : Site) (d : Fin 3) :
    infraEmbed L (x + unitVec d) + o = infraEmbed L x + o + infraUnit L d := by
  rw [infraEmbed_add, infraEmbed_unitVec, add_right_comm]

/-- For `L ≥ 2m` the chart is injective on the lattice ball of radius `m - 1`. -/
theorem exAH_chart_injOn (L m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) (o : InfraSite L) :
    Set.InjOn (fun x : Site ↦ infraEmbed L x + o) (exAH_ball 0 (m - 1) : Set Site) := by
  intro x hx y hy h
  refine exAH_embed_eq L x y (fun i ↦ ?_) (add_right_cancel h)
  have h1 := abs_le.1 (exAH_ball_coord (m - 1) x hx i)
  have h2 := abs_le.1 (exAH_ball_coord (m - 1) y hy i)
  rw [abs_lt]
  constructor <;> omega

/-- For `L ≥ 2m` the chart reflects adjacency on the lattice ball of radius `m - 1`: the rooted
ball of the torus is identical to the lattice ball. -/
theorem exAH_chart_refl (L m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) (o : InfraSite L) :
    ∀ x ∈ exAH_ball 0 (m - 1), ∀ y ∈ exAH_ball 0 (m - 1), ∀ d,
      infraEmbed L y + o = infraEmbed L x + o + infraUnit L d → y = x + unitVec d := by
  intro x hx y hy d h
  rw [← exAH_chart_add] at h
  refine exAH_embed_eq L y (x + unitVec d) (fun i ↦ ?_) (add_right_cancel h)
  have h1 := abs_le.1 (exAH_ball_coord (m - 1) x hx i)
  have h2 := abs_le.1 (exAH_ball_coord (m - 1) y hy i)
  have h3 : unitVec d i = 0 ∨ unitVec d i = 1 := by
    by_cases hi : i = d
    · subst hi
      exact Or.inr (by simp [unitVec])
    · exact Or.inl (by simp [unitVec, hi])
  simp only [Pi.add_apply]
  rw [abs_lt]
  rcases h3 with h3 | h3 <;> rw [h3] <;> constructor <;> omega

/-! ### The rooted ratio on the torus -/

/-- **Locality on the torus.** For `m ≥ 1` and `L ≥ 2m`, the coefficient of `t^m` of the rooted
ratio `Q_{L,o}/Q_L` of the torus at any root `o` is the universal local coefficient of the
lattice. -/
theorem exAH_torus_rooted_coeff (L : ℕ) [NeZero L] (m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L)
    (o : InfraSite L) :
    PowerSeries.coeff m
        ((exAH_genRoot (exAH_cW (infraUnit L)) Finset.univ o : (ℤ[X])⟦X⟧) *
          PowerSeries.invOfUnit ((exAH_Q L : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) 1) = exAH_rho m := by
  set φ : Site → InfraSite L := fun x ↦ infraEmbed L x + o with hφ
  have hφ0 : φ 0 = o := by
    show infraEmbed L 0 + o = o
    rw [infraEmbed_zero, zero_add]
  have hstep : ∀ x d, φ (x + unitVec d) = φ x + infraUnit L d := exAH_chart_add L o
  set B := exAH_ball 0 (m - 1) with hB
  have hloc : ∀ v ∈ (Finset.univ : Finset (InfraSite L)),
      exAH_reach (exAH_cAdj (infraUnit L)) (m - 1) o v → v ∈ B.image φ := by
    intro v _ hv
    rw [← hφ0] at hv
    obtain ⟨x, hx, rfl⟩ := exAH_reach_cayley (infraUnit L) φ hstep 0 (m - 1) v hv
    exact Finset.mem_image_of_mem φ hx
  rw [exAH_Q_eq_cgen, exAH_swap_ratio (exAH_cAdj (infraUnit L)) (exAH_cW (infraUnit L))
    (exAH_cW_empty _) (exAH_cW_mul _) Finset.univ (B.image φ) o m (Finset.subset_univ _) hloc m
    le_rfl]
  have hinj := exAH_chart_injOn L m hm hL o
  have hrefl := exAH_chart_refl L m hm hL o
  rw [exAH_gen_image unitVec (infraUnit L) φ hstep B hinj hrefl]
  conv_lhs => rw [← hφ0]
  rw [exAH_genRoot_image unitVec (infraUnit L) φ hstep B hinj hrefl 0
    (exAH_self_mem_ball 0 (m - 1)), exAH_rho, exAH_rootedRatio, exAH_QV_eq_cgen,
    exAH_QVo_eq_cgenRoot]

/-- The torus has `L³` sites. -/
theorem exAH_card_torus (L : ℕ) [NeZero L] : Fintype.card (InfraSite L) = L ^ 3 := by
  simp [ZMod.card]

/-- For `m ≥ 1` and `L ≥ 2m`, `[t^m] t ∂_t Q_L / Q_L = -N_L q_m` in `ℤ[y]`. -/
theorem exAH_torus_euler_coeff (L : ℕ) [NeZero L] (m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    PowerSeries.coeff m
        (((X * derivative (exAH_Q L) : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) *
          PowerSeries.invOfUnit ((exAH_Q L : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) 1) =
      -((L : ℤ[X]) ^ 3 * exAE_q m) := by
  have h : ((X * derivative (exAH_Q L) : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) =
      ∑ o : InfraSite L,
        ((exAH_genRoot (exAH_cW (infraUnit L)) Finset.univ o : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) := by
    conv_lhs => rw [exAH_Q_eq_cgen, exAH_X_mul_derivative_gen]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    rfl
  rw [h, Finset.sum_mul, map_sum,
    Finset.sum_congr rfl fun o _ ↦ exAH_torus_rooted_coeff L m hm hL o, Finset.sum_const,
    Finset.card_univ, exAH_card_torus, exAH_rho_eq m hm, nsmul_eq_mul]
  push_cast
  ring

/-- **Stabilisation of the power sums (ons:power-sums).** For `m ≥ 1` and every torus of side
`L ≥ 2m`, the polynomial `q_{L,m}(y) = -[t^m] t ∂_t Q_L / (N_L Q_L)` is the integer polynomial
`q_m`. -/
theorem exAH_torus_stab (m L : ℕ) [NeZero L] (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    exAH_qL L m = (exAE_q m).map (Int.castRingHom ℚ) := by
  have hL0 : (L : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  rw [exAH_qL, exAH_torus_euler_coeff L m hm hL, Polynomial.map_neg, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_natCast, smul_neg, neg_neg]
  have h : ((L : ℚ[X]) ^ 3) = C ((L : ℚ) ^ 3) := by simp
  rw [h, ← smul_eq_C_mul, smul_smul, inv_mul_cancel₀ hL0, one_smul]

/-! ### The down-spin density -/

/-- The coefficients of the down-spin density `ρ_L = (ζ/N) ∂_ζ log Q_L` are the negatives of the
polynomial power sums: `[ζ^m] ρ_L = -q_{L,m}` for every `m`. -/
theorem exAH_rhoL_coeff (L : ℕ) [NeZero L] (m : ℕ) :
    PowerSeries.coeff m (exAH_rhoL L) = -exAH_qL L m := by
  set q : (ℤ[X])⟦X⟧ := ((exAH_Q L : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) - 1 with hq
  have hq0 : PowerSeries.constantCoeff q = 0 := by
    rw [hq, map_sub, exAH_Q_constantCoeff, map_one, sub_self]
  have hmap : PowerSeries.map (mapRingHom (Int.castRingHom ℚ)) q = exAH_Qser L - 1 := by
    rw [hq, map_sub, map_one, exAH_Qser]
  have h1 : (1 : (ℤ[X])⟦X⟧) + q = ((exAH_Q L : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) := by
    rw [hq]
    ring
  have h2 : d⁄dX q = ((derivative (exAH_Q L) : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) := by
    rw [hq, map_sub, PowerSeries.derivative_coe]
    simp
  rw [exAH_rhoL, exAH_qL, neg_neg, map_rat_smul]
  congr 1
  rcases m with _ | n
  · rw [Polynomial.coe_mul, Polynomial.coe_X, mul_assoc]
    simp
  · have h := quickLc_coeff_log_subst_map (mapRingHom (Int.castRingHom ℚ)) hq0 n
    rw [hmap, h1, h2] at h
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, h, Polynomial.coe_mul,
      Polynomial.coe_X, mul_assoc, PowerSeries.coeff_succ_X_mul]
    rfl

/-- **Stabilisation of the down-spin density (tex 801-805).** For `m ≥ 1` and every torus of
side `L ≥ 2m`, odd sides included, `[ζ^m] ρ_L = -q_m`; this coefficient has `y`-degree at most
`3m`. -/
theorem exAH_rho_stab (m L : ℕ) [NeZero L] (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    PowerSeries.coeff m (exAH_rhoL L) = -(exAE_q m).map (Int.castRingHom ℚ) ∧
      (PowerSeries.coeff m (exAH_rhoL L)).natDegree ≤ 3 * m := by
  have h : PowerSeries.coeff m (exAH_rhoL L) = -(exAE_q m).map (Int.castRingHom ℚ) := by
    rw [exAH_rhoL_coeff, exAH_torus_stab m L hm hL]
  refine ⟨h, ?_⟩
  rw [h, natDegree_neg]
  exact natDegree_map_le.trans (exAH_q_natDegree_le m)

/-- The constant term of `Q_L^mag`, as a power series over `ℚ[y]`, is one. -/
theorem exAH_Qser_constantCoeff (L : ℕ) [NeZero L] :
    PowerSeries.constantCoeff (exAH_Qser L) = 1 := by
  rw [exAH_Qser, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, exAH_Q_constantCoeff, map_one]

/-- The down-spin density without logarithm: `N ρ_L Q_L = ζ ∂_ζ Q_L` in `(ℚ[y])⟦ζ⟧` (the form
in which stage ExAA's transport lemma `exAA_D_transform` takes the density). -/
theorem exAH_rhoL_mul (L : ℕ) [NeZero L] :
    ((L ^ 3 : ℕ) : (ℚ[X])⟦X⟧) * (exAH_rhoL L * exAH_Qser L) =
      PowerSeries.X * d⁄dX (exAH_Qser L) := by
  have hg : PowerSeries.constantCoeff (exAH_Qser L - 1) = 0 := by
    rw [map_sub, exAH_Qser_constantCoeff, map_one, sub_self]
  have h := quickLc_derivative_log_subst_mul hg
  have h1 : (1 : (ℚ[X])⟦X⟧) + (exAH_Qser L - 1) = exAH_Qser L := by ring
  have h2 : d⁄dX (exAH_Qser L - 1) = d⁄dX (exAH_Qser L) := by
    rw [map_sub]
    simp
  rw [h1, h2] at h
  have hL0 : (L : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have h3 : ((L ^ 3 : ℕ) : (ℚ[X])⟦X⟧) * exAH_rhoL L = PowerSeries.X *
      d⁄dX ((PowerSeries.log ℚ[X]).subst (exAH_Qser L - 1) : (ℚ[X])⟦X⟧) := by
    rw [exAH_rhoL, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ hL0, one_smul]
  rw [← mul_assoc, h3, mul_assoc, h]

end

end Ising3D
