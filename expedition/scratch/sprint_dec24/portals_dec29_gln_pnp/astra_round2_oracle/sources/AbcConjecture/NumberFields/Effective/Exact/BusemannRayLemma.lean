import AbcConjecture.NumberFields.Effective.Exact.StatementStages

open scoped NNReal
open Filter Topology
noncomputable section
namespace AbcNumberFields.E.Exact
open AbcFoundations HCone Hadamard

private theorem center_boxSum_center₂ {L : Type*} [RkLat L] (u w : Fil L) : u.ctr ⊞₂ w.ctr = (u ⊞₂ w).ctr := by
  rw [Fil.ctr, Fil.ctr, Fil.ctr, Fil.addConst_box, HCone.box_comm, Fil.addConst_box, HCone.box_comm,
    Fil.addConst_addConst, Fil.mean_box, neg_add_rev]

theorem sq_le_two_mul_of_convexity_ineq {r c N a b D d : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hN : 1 ≤ N) (hcN : c ≤ N * r ^ 2)
    (ha0 : 0 ≤ a) (ha : a ≤ r) (hb0 : 0 ≤ b) (hb : b ≤ (N - 1) * r) (hD : N * r ^ 2 - c ≤ r * D)
    (hcn : d ^ 2 ≤ (1 - 1 / N) * a ^ 2 + 1 / N * b ^ 2 - 1 / N * (1 - 1 / N) * D ^ 2) : d ^ 2 ≤ 2 * c := by
  have hN0 : 0 < N := by linarith
  have ht0 : 0 ≤ 1 / N := by positivity
  have ht1 : 1 / N ≤ 1 := by rw [div_le_one hN0]; exact hN
  have hs : 0 ≤ 1 - 1 / N := by linarith
  have hDl : N * r - c / r ≤ D := by
    have h : N * r - D ≤ c / r := by
      rw [le_div_iff₀ hr]
      nlinarith
    linarith
  have hDl0 : 0 ≤ N * r - c / r := by
    rw [sub_nonneg, div_le_iff₀ hr]
    nlinarith
  have hD2 : (N * r - c / r) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hDl0 hDl 2
  have ha2 : a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have hb2 : b ^ 2 ≤ ((N - 1) * r) ^ 2 := pow_le_pow_left₀ hb0 hb 2
  have key : (1 - 1 / N) * r ^ 2 + 1 / N * ((N - 1) * r) ^ 2 - 1 / N * (1 - 1 / N) * (N * r - c / r) ^ 2 =
      (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    field_simp
    ring
  have hq : 0 ≤ 1 / N * (c ^ 2 / r ^ 2) := by positivity
  have step : d ^ 2 ≤ (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    rw [← key]
    have h1 := mul_le_mul_of_nonneg_left ha2 hs
    have h2 := mul_le_mul_of_nonneg_left hb2 ht0
    have h3 := mul_le_mul_of_nonneg_left hD2 (mul_nonneg ht0 hs)
    linarith
  have h4 : (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) ≤ (1 - 1 / N) * (2 * c) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  nlinarith

section Place
variable {𝔏 : Type} [RkLat 𝔏] (v : Place 𝔏)

theorem abs_b_sub_b_le (y : Fil 𝔏) (n n' : v.T.toNormSys.X) : |v.b y n - v.b y n'| ≤ nrm y.ctr * dist n n' :=
  (v.nu_ray_laws y y).2.2.1.abs_busemann_sub_le n n'

theorem dist_nu_box_le (x Θ : Fil 𝔏) : dist (v.nu (x ⊞₂ Θ)) (v.nu x) ≤ nrm Θ.ctr := by
  refine ((v.nu_ray_laws _ _).1).trans_eq ?_
  rw [← center_boxSum_center₂, dist_comm, dist_box_self]

theorem b_nu_box_ge (x Θ T : Fil 𝔏) :
    v.b T (v.nu x) + ip T.ctr Θ.ctr - nrm T.ctr * √(2 * (v.b Θ (v.nu x) - ip x.ctr Θ.ctr)) ≤
      v.b T (v.nu (x ⊞₂ Θ)) := by
  set r := nrm Θ.ctr with hr_def
  set c := v.b Θ (v.nu x) - ip x.ctr Θ.ctr
  have hc : 0 ≤ c := by
    have := (v.busemann_nu_bounds Θ x).1
    rw [coneInner_comm] at this
    linarith
  have hT0 : 0 ≤ nrm T.ctr := dist_nonneg
  have hsq : 0 ≤ nrm T.ctr * √(2 * c) := mul_nonneg hT0 (Real.sqrt_nonneg _)
  have h01 := dist_nu_box_le v x Θ
  have hlipT := abs_b_sub_b_le v T (v.nu (x ⊞₂ Θ)) (v.nu x)
  have hipT := abs_coneInner_le T.ctr Θ.ctr
  rw [← hr_def] at h01 hipT
  rcases (show (0 : ℝ) ≤ r from dist_nonneg).eq_or_lt with hr0 | hr
  ·
    rw [← hr0] at h01 hipT
    have h0 : dist (v.nu (x ⊞₂ Θ)) (v.nu x) = 0 := le_antisymm h01 dist_nonneg
    rw [h0, mul_zero] at hlipT
    rw [mul_zero] at hipT
    have := abs_le.1 hlipT
    have := abs_le.1 hipT
    linarith
  set K := v.b T (v.nu x) - ip T.ctr x.ctr
  have bound : ∀ N : ℕ, 1 ≤ (N : ℝ) → c ≤ N * r ^ 2 →
      v.b T (v.nu x) + ip T.ctr Θ.ctr - nrm T.ctr * √(2 * c) - K / N ≤ v.b T (v.nu (x ⊞₂ Θ)) := by
    intro N hN hcN
    have hN0 : (0 : ℝ) < N := by linarith
    set p₀ := v.nu x
    set p₁ := v.nu (x ⊞₂ Θ)
    set pN := v.nu (x ⊞₂ (N : ℝ≥0) • Θ)
    have hctrN : (x ⊞₂ (N : ℝ≥0) • Θ).ctr = x.ctr ⊞₂ (N : ℝ≥0) • Θ.ctr := by
      rw [← center_boxSum_center₂, Fil.centering_smul]
    have ht : (1 / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one hN0]; exact hN⟩
    set m := geo p₀ pN (1 / N)
    have h1N : dist p₁ pN ≤ (N - 1) * r := by
      refine ((v.nu_ray_laws _ _).1).trans ?_
      rw [hctrN, ← center_boxSum_center₂]
      refine (dist_box _ _ _ _).trans ?_
      have ray : dist Θ.ctr ((N : ℝ≥0) • Θ.ctr) = nrm Θ.ctr * ((N : ℝ) - 1) := by
        have h := isRay_smul Θ.ctr 1 (N : ℝ≥0)
        simp only [one_smul, NNReal.coe_one, NNReal.coe_natCast] at h
        rw [h, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [dist_self, zero_add, ray, mul_comm]
    have hΘN : ip Θ.ctr x.ctr + N * r ^ 2 ≤ v.b Θ pN := by
      refine le_trans ?_ (v.busemann_nu_bounds Θ _).1
      rw [hctrN]
      refine le_trans ?_ (coneInner_box_superadditive _ _ _)
      rw [coneInner_smul_right, coneInner_self, NNReal.coe_natCast]
    have h0N : N * r ^ 2 - c ≤ r * dist p₀ pN := by
      have := abs_le.1 (abs_b_sub_b_le v Θ pN p₀)
      rw [coneInner_comm] at hΘN
      rw [dist_comm]
      linarith
    have cn := dist_geodesic_sq_le p₀ pN p₁ ht
    have hm : dist p₁ m ^ 2 ≤ 2 * c := by
      refine sq_le_two_mul_of_convexity_ineq hr hc hN hcN dist_nonneg ?_ dist_nonneg h1N h0N cn
      exact h01
    have hm' : dist p₁ m ≤ √(2 * c) := Real.le_sqrt_of_sq_le hm
    have conc := v.b_concave T p₀ pN (1 / N) ht
    have hTN : ip T.ctr x.ctr + N * ip T.ctr Θ.ctr ≤ v.b T pN := by
      refine le_trans ?_ (v.busemann_nu_bounds T _).1
      rw [hctrN]
      refine le_trans ?_ (coneInner_box_superadditive _ _ _)
      rw [coneInner_smul_right, NNReal.coe_natCast]
    have hlip := abs_le.1 (abs_b_sub_b_le v T m p₁)
    have hmT : nrm T.ctr * dist m p₁ ≤ nrm T.ctr * √(2 * c) := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hm' hT0
    have hTN' : 1 / N * (ip T.ctr x.ctr + N * ip T.ctr Θ.ctr) ≤ 1 / N * v.b T pN :=
      mul_le_mul_of_nonneg_left hTN ht.1
    have e1 : 1 / N * (ip T.ctr x.ctr + N * ip T.ctr Θ.ctr) = ip T.ctr x.ctr / N + ip T.ctr Θ.ctr := by
      field_simp
    have e2 : K / N = 1 / N * v.b T p₀ - ip T.ctr x.ctr / N := by
      simp only [K]; ring
    rw [e1] at hTN'
    rw [e2]
    linarith
  have lim : Tendsto (fun N : ℕ => v.b T (v.nu x) + ip T.ctr Θ.ctr - nrm T.ctr * √(2 * c) - K / N) atTop
      (𝓝 (v.b T (v.nu x) + ip T.ctr Θ.ctr - nrm T.ctr * √(2 * c))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine le_of_tendsto lim ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (c / r ^ 2))
  refine eventually_atTop.2 ⟨N₀, fun N hN => bound N ?_ ?_⟩
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    linarith [le_max_left 1 (c / r ^ 2)]
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have h := (le_max_right 1 (c / r ^ 2)).trans (hN₀.trans this)
    rwa [div_le_iff₀ (by positivity)] at h

end Place

theorem busemann_boxSum_ray_lower_bound : G1 := fun A q x Θ T => b_nu_box_ge (A.pl q) x Θ T

end AbcNumberFields.E.Exact
