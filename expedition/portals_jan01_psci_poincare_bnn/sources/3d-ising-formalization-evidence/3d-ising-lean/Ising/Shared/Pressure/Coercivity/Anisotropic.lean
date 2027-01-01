import Ising.Shared.Pressure.Coercivity.Convex

/-!
# Curvature floors: the anisotropic pressure along segments (SC-C3, thermodynamic form)

Along a segment `t ↦ K₀ + t v` of the closed ferromagnetic orthant on which the coupling sum
is at most `M`, the anisotropic zero-field pressure satisfies: `t ↦ Ψ(K₀ + t v, 0) -
sech⁴(2M) |v|² t² / 2` is convex (`coerc_aniso_convex`). This is the signed-direction form of
claim SC-C3; it contains the coupling Hessian floor of CURVATURE-LOWER-BOUNDS-v1, since
`sech⁴(2 Σ) ≥ e^{-8 Σ}`.

The finite-volume input is `coerc_aniso_signed`; the second derivative of `log Z_Λ` along the
segment is the quadratic form `coerc_quad` (`coerc_line_hasDerivAt_log`,
`coerc_line_hasDerivAt_mean`), and the density of the bonds of each direction in a box tends
to `1` (`coerc_tendsto_card_dir_div`).
-/

open Filter Topology

namespace Ising3D

/-- The weighted energy is affine along a segment of couplings. -/
theorem coerc_wEnergy_line (Λ : Finset Site) (K₀ v : Fin 3 → ℝ) (s : ℝ) (S : Finset Site) :
    coerc_wEnergy Λ (fun d ↦ K₀ d + s * v d) S =
      coerc_wEnergy Λ K₀ S + s * coerc_wEnergy Λ v S := by
  simp only [coerc_wEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- The derivative of `log Z_Λ` along a segment of couplings is the mean of the directional
energy. -/
theorem coerc_line_hasDerivAt_log (Λ : Finset Site) (K₀ v : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (partitionFn Λ (fun d ↦ K₀ d + s * v d) 0))
      (gibbs Λ (fun d ↦ K₀ d + t * v d) 0 (coerc_wEnergy Λ v)) t := by
  have hne : Λ.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  have h := coerc_logSumExp_hasDerivAt Λ.powerset hne
    (fun S s ↦ coerc_wEnergy Λ K₀ S + s * coerc_wEnergy Λ v S) (fun S _ ↦ coerc_wEnergy Λ v S) t
    (fun S _ ↦ (hasDerivAt_mul_const _).const_add _)
  have hfun : (fun s ↦ Real.log (partitionFn Λ (fun d ↦ K₀ d + s * v d) 0)) = fun y ↦
      Real.log (∑ S ∈ Λ.powerset,
        Real.exp (coerc_wEnergy Λ K₀ S + y * coerc_wEnergy Λ v S)) := by
    funext s
    rw [coerc_partitionFn_eq]
    simp only [coerc_wEnergy_line]
  rw [hfun, coerc_gibbs_eq]
  simp only [coerc_wEnergy_line]
  exact h

/-- The derivative of the mean directional energy along a segment of couplings is the
quadratic form of the covariance matrix. -/
theorem coerc_line_hasDerivAt_mean (Λ : Finset Site) (K₀ v : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ gibbs Λ (fun d ↦ K₀ d + s * v d) 0 (coerc_wEnergy Λ v))
      (coerc_quad Λ (fun d ↦ K₀ d + t * v d) v) t := by
  have hne : Λ.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  have h := coerc_logSumExp_hasDerivAt_mean Λ.powerset hne
    (fun S s ↦ coerc_wEnergy Λ K₀ S + s * coerc_wEnergy Λ v S) (fun S _ ↦ coerc_wEnergy Λ v S)
    (fun _ _ ↦ 0) t (fun S _ ↦ (hasDerivAt_mul_const _).const_add _)
    (fun S _ ↦ hasDerivAt_const t _)
  have hfun : (fun s ↦ gibbs Λ (fun d ↦ K₀ d + s * v d) 0 (coerc_wEnergy Λ v)) = fun y ↦
      (∑ S ∈ Λ.powerset, coerc_wEnergy Λ v S *
          Real.exp (coerc_wEnergy Λ K₀ S + y * coerc_wEnergy Λ v S)) /
        ∑ S ∈ Λ.powerset, Real.exp (coerc_wEnergy Λ K₀ S + y * coerc_wEnergy Λ v S) := by
    funext s
    rw [coerc_gibbs_eq]
    simp only [coerc_wEnergy_line]
  rw [hfun]
  unfold coerc_quad
  simp only [coerc_sum_dirEnergy, coerc_gibbs_eq, coerc_wEnergy_line]
  simpa only [zero_add] using h

/-- Finite-volume form of SC-C3 along a segment: `t ↦ log Z_Λ(K₀ + t v) -
sech⁴(2M) (Σ_d v_d² |bonds_d Λ|) t² / 2` is convex on `[0, T]`. -/
theorem coerc_aniso_box_convex (Λ : Finset Site) (K₀ v : Fin 3 → ℝ) {T M : ℝ}
    (hseg : ∀ t ∈ Set.Icc 0 T, ∀ d, 0 ≤ K₀ d + t * v d)
    (hsum : ∀ t ∈ Set.Icc 0 T, ∑ d, (K₀ d + t * v d) ≤ M) :
    ConvexOn ℝ (Set.Icc 0 T) fun t ↦
      Real.log (partitionFn Λ (fun d ↦ K₀ d + t * v d) 0) -
        (∑ d, v d ^ 2 * (((bonds Λ).filter (fun b ↦ b.2 = d)).card : ℝ)) /
          Real.cosh (2 * M) ^ 4 * t ^ 2 / 2 := by
  set c : ℝ := (∑ d, v d ^ 2 * (((bonds Λ).filter (fun b ↦ b.2 = d)).card : ℝ)) /
    Real.cosh (2 * M) ^ 4 with hc
  have hsq : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * t) t := fun t ↦ by
    simpa using hasDerivAt_pow 2 t
  have hlin : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ 2 * t) 2 t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hd1 : ∀ t : ℝ, HasDerivAt
      (fun t ↦ Real.log (partitionFn Λ (fun d ↦ K₀ d + t * v d) 0) - c * t ^ 2 / 2)
      (gibbs Λ (fun d ↦ K₀ d + t * v d) 0 (coerc_wEnergy Λ v) - c * (2 * t) / 2) t := fun t ↦
    (coerc_line_hasDerivAt_log Λ K₀ v t).sub (((hsq t).const_mul c).div_const 2)
  have hd2 : ∀ t : ℝ, HasDerivAt
      (fun t ↦ gibbs Λ (fun d ↦ K₀ d + t * v d) 0 (coerc_wEnergy Λ v) - c * (2 * t) / 2)
      (coerc_quad Λ (fun d ↦ K₀ d + t * v d) v - c * 2 / 2) t := fun t ↦
    (coerc_line_hasDerivAt_mean Λ K₀ v t).sub (((hlin t).const_mul c).div_const 2)
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 T)
    (fun t _ ↦ (hd1 t).continuousAt.continuousWithinAt) (fun t _ ↦ (hd1 t).hasDerivWithinAt)
    (fun t _ ↦ (hd2 t).hasDerivWithinAt) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have ht' : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
  have hq := coerc_aniso_signed Λ (K := fun d ↦ K₀ d + t * v d) (hseg t ht') v
  have hS0 : 0 ≤ ∑ d, (K₀ d + t * v d) := Finset.sum_nonneg fun d _ ↦ hseg t ht' d
  have hSM := hsum t ht'
  have hcosh : Real.cosh (2 * ∑ d, (K₀ d + t * v d)) ≤ Real.cosh (2 * M) :=
    Real.cosh_le_cosh.2 (by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
      linarith)
  have hnum : 0 ≤ ∑ d, v d ^ 2 * (((bonds Λ).filter (fun b ↦ b.2 = d)).card : ℝ) :=
    Finset.sum_nonneg fun d _ ↦ by positivity
  have hle : c ≤ (∑ d, v d ^ 2 * (((bonds Λ).filter (fun b ↦ b.2 = d)).card : ℝ)) /
      Real.cosh (2 * ∑ d, (K₀ d + t * v d)) ^ 4 :=
    div_le_div_of_nonneg_left hnum (pow_pos (Real.cosh_pos _) 4)
      (pow_le_pow_left₀ (Real.cosh_pos _).le hcosh 4)
  linarith

/-- The bonds of direction `d` of a region correspond to the sites `x` with `x + e_d` in the
region. -/
theorem coerc_card_dir (Λ : Finset Site) (d : Fin 3) :
    ((bonds Λ).filter (fun b ↦ b.2 = d)).card =
      (Λ.filter (fun x ↦ x + unitVec d ∈ Λ)).card := by
  have e : (bonds Λ).filter (fun b ↦ b.2 = d) =
      (Λ.filter (fun x ↦ x + unitVec d ∈ Λ)).image (fun x ↦ (x, d)) := by
    ext ⟨x, e⟩
    simp only [Finset.mem_filter, mem_bonds_iff, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨x, ⟨h1, h2⟩, rfl, rfl⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl, rfl⟩
      exact ⟨⟨h1, h2⟩, rfl⟩
  rw [e, Finset.card_image_of_injective _ fun x y h ↦ (Prod.mk.inj h).1]

/-- The number of bonds of a given direction per site of a box tends to `1` as all sides tend
to infinity. -/
theorem coerc_tendsto_card_dir_div (d : Fin 3) :
    Tendsto (fun L : Fin 3 → ℕ ↦
      (((bonds (box L)).filter (fun b ↦ b.2 = d)).card : ℝ) / ((L 0 * L 1 * L 2 : ℕ) : ℝ))
      atTop (𝓝 1) := by
  have h : ∀ i : Fin 3, Tendsto (fun L : Fin 3 → ℕ ↦
      ((L i - if i = d then 1 else 0 : ℕ) : ℝ) / (L i : ℝ)) atTop (𝓝 1) :=
    fun i ↦ (tendsto_natSub_div_self_real _).comp
      (tendsto_atTop_atTop.2 fun n ↦ ⟨fun _ ↦ n, fun _ hL ↦ hL i⟩)
  have h3 := tendsto_finsetProd Finset.univ fun i _ ↦ h i
  rw [Finset.prod_const_one] at h3
  refine h3.congr fun L ↦ ?_
  rw [coerc_card_dir, filter_box_add_unitVec, card_box_eq_prod, ← card_box L, card_box_eq_prod,
    Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]

/-- **SC-C3, thermodynamic form along segments.** If `K₀ + t v` stays in the closed orthant
with coupling sum at most `M` for `t ∈ [0, T]`, then
`t ↦ Ψ(K₀ + t v, 0) - sech⁴(2M) |v|² t² / 2` is convex on `[0, T]`. -/
theorem coerc_aniso_convex (K₀ v : Fin 3 → ℝ) {T M : ℝ}
    (hseg : ∀ t ∈ Set.Icc 0 T, ∀ d, 0 ≤ K₀ d + t * v d)
    (hsum : ∀ t ∈ Set.Icc 0 T, ∑ d, (K₀ d + t * v d) ≤ M) :
    ConvexOn ℝ (Set.Icc 0 T) fun t ↦
      pressure (fun d ↦ K₀ d + t * v d) 0 -
        (∑ d, v d ^ 2) / Real.cosh (2 * M) ^ 4 * t ^ 2 / 2 := by
  refine coerc_convexOn_of_tendsto (l := atTop)
    (F := fun (L : Fin 3 → ℕ) t ↦ ((L 0 * L 1 * L 2 : ℕ) : ℝ)⁻¹ •
      (Real.log (partitionFn (box L) (fun d ↦ K₀ d + t * v d) 0) -
        (∑ d, v d ^ 2 * (((bonds (box L)).filter (fun b ↦ b.2 = d)).card : ℝ)) /
          Real.cosh (2 * M) ^ 4 * t ^ 2 / 2))
    (convex_Icc 0 T)
    (fun L ↦ (coerc_aniso_box_convex (box L) K₀ v hseg hsum).smul (by positivity))
    fun t _ ↦ ?_
  have h1 := tendsto_pressure (fun d ↦ K₀ d + t * v d) 0
  have h2 : Tendsto (fun L : Fin 3 → ℕ ↦
      (∑ d, v d ^ 2 * (((bonds (box L)).filter (fun b ↦ b.2 = d)).card : ℝ)) /
        ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop (𝓝 (∑ d, v d ^ 2)) := by
    have h := tendsto_finsetSum Finset.univ fun d _ ↦
      (coerc_tendsto_card_dir_div d).const_mul (v d ^ 2)
    simp only [mul_one] at h
    refine h.congr fun L ↦ ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  have h3 := h1.sub ((h2.div_const (Real.cosh (2 * M) ^ 4)).mul_const (t ^ 2 / 2))
  have e : pressure (fun d ↦ K₀ d + t * v d) 0 -
      (∑ d, v d ^ 2) / Real.cosh (2 * M) ^ 4 * t ^ 2 / 2 =
      pressure (fun d ↦ K₀ d + t * v d) 0 -
        (∑ d, v d ^ 2) / Real.cosh (2 * M) ^ 4 * (t ^ 2 / 2) := by ring
  rw [e]
  refine h3.congr fun L ↦ ?_
  simp only [smul_eq_mul]
  ring

end Ising3D
