import Ising.Shared.Theta.Integrality.Ring
import Ising.Shared.Theta.Integrality.Tau

/-!
# Stage C4 (integrality, part 6): the cleared jets as jets of an element of `L_N`

The gauge relation `U = (1+y)^{-(7+3μ)} V(s̃)³ V(s̃³)⁹ Ỹ^{7+10μ} Ξ^{8d}` (`d = 2^m`, transported
from `thetaTower_actual_gauge` by `φ(y) = y/(1+y)`) and the identity
`Ỹ = θ_{n,1}(s̃)/ũ_{n,1}` with `θ_{n,1} = G^{2ⁿ}` a `2ⁿ`-th power (`artTowerC4I_theta_one_pow`:
the exponents `(k² - 1)/8`, `k ≡ ±1 mod 2^{n+2}`, are divisible by `2ⁿ`) give, for
`N = 2ⁿ = 8d`,

  `U = h F^N`,  `h = (1+y)^{-(7+3μ)} V(s̃)³ V(s̃³)⁹ ũ_{n,1}^{-(7+10μ)} ∈ L_N`,

so that the first `N` normalised jets of `U` are those of `h` (`artTowerC4I_formula`), and
`S_j = π^j D^{[j]} h / h` with `π = y(1+y)` (`artTowerC4I_S_formula`). The element `h` is good
in the sense of `ArtTowerC4IntRing.lean`: theta ratios and gauge factors at the `b`- and the
`a`-point are good (`artTowerC4I_V_good`).
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-! ## `θ_{n,1}` is a `2ⁿ`-th power -/

/-- If `k² = 8e + 1` and `k ≡ ±1 (mod 2^{n+2})` then `2ⁿ ∣ e`. -/
theorem artTowerC4I_dvd_of_sq (n k e : ℕ) (hk : k ^ 2 = 8 * e + 1)
    (hmod : (k : ZMod (2 ^ (n + 2))) = ((1 : ℤ) : ZMod (2 ^ (n + 2))) ∨
      (k : ZMod (2 ^ (n + 2))) = -((1 : ℤ) : ZMod (2 ^ (n + 2)))) : 2 ^ n ∣ e := by
  have hk' : (k : ℤ) ^ 2 = 8 * e + 1 := by exact_mod_cast hk
  have hM : ((2 ^ (n + 2) : ℕ) : ℤ) = 2 ^ (n + 2) := by push_cast; ring
  suffices h : ∃ t : ℤ, (e : ℤ) = 2 ^ n * t by
    obtain ⟨t, ht⟩ := h
    have : ((2 ^ n : ℕ) : ℤ) ∣ (e : ℤ) := ⟨t, by push_cast; exact ht⟩
    exact Int.natCast_dvd_natCast.mp this
  rcases hmod with h | h
  · have h0 : (((k : ℤ) - 1 : ℤ) : ZMod (2 ^ (n + 2))) = 0 := by
      push_cast
      rw [h]
      push_cast
      ring
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    rw [hM] at ht
    refine ⟨t * (1 + 2 * 2 ^ n * t), ?_⟩
    have h8 : (8 : ℤ) * e = 8 * (2 ^ n * (t * (1 + 2 * 2 ^ n * t))) := by
      linear_combination (-1 : ℤ) * hk' + ((k : ℤ) + 1 + 2 ^ (n + 2) * t) * ht
    linarith
  · have h0 : (((k : ℤ) + 1 : ℤ) : ZMod (2 ^ (n + 2))) = 0 := by
      push_cast
      rw [h]
      push_cast
      ring
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    rw [hM] at ht
    refine ⟨t * (2 * 2 ^ n * t - 1), ?_⟩
    have h8 : (8 : ℤ) * e = 8 * (2 ^ n * (t * (2 * 2 ^ n * t - 1))) := by
      linear_combination (-1 : ℤ) * hk' + ((k : ℤ) - 1 + 2 ^ (n + 2) * t) * ht
    linarith

/-- **`θ_{n,1}` is a `2ⁿ`-th power** of a `q`-series. -/
theorem artTowerC4I_theta_one_pow (n : ℕ) :
    ∃ G : (ZMod 2)⟦X⟧, thetaTowerLevelTheta n 1 = G ^ 2 ^ n := by
  refine ⟨PowerSeries.mk fun i ↦ coeff (2 ^ n * i) (thetaTowerLevelTheta n 1), ?_⟩
  rw [← artTower_expand_two_pow]
  ext e
  rw [coeff_expand]
  split_ifs with hd
  · rw [coeff_mk, Nat.mul_div_cancel' hd]
  · rw [thetaTowerLevelTheta, thetaTowerTheta, coeff_mk]
    split_ifs with hex
    · obtain ⟨k, hk, hmod⟩ := hex
      exact absurd (artTowerC4I_dvd_of_sq n k e hk hmod) hd
    · rfl

/-! ## The gauge factors at a point -/

/-- **The gauge identity at a point**: `V(g)^d ∏_r u_{2d-r}(g)^{r²} = Δ(g)^{A_d}` (`d = 2^m`),
from `V^d ∏_r θ_{2d-r}^{r²} = q^{A_d} Θ^{8A_d + S_d}` and `S_d = Σ_r r²`. -/
theorem artTowerC4I_V_gauge (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (m : ℕ) :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (thetaTowerV m) g) ^ 2 ^ m *
      ∏ r ∈ thetaTowerOdd m, thetaTowerU g m ((2 ^ (m + 1) - r : ℕ) : ℤ) ^ (r ^ 2) =
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) g) ^
      thetaTowerA m := by
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom g hg
  have hY : φ thetaTowerJacobi ≠ 0 := by
    rw [hφ]
    exact thetaTowerField_comp_ne_zero g hg _ (by
      rw [thetaTowerField_jacobi_constantCoeff]
      exact one_ne_zero)
  have hS := (thetaTower_exponents m).2.2.2.2.1
  have h := congrArg φ (thetaTower_gauge m)
  rw [map_mul, map_pow, map_prod, map_mul, map_pow, map_pow] at h
  simp only [map_pow] at h
  simp only [thetaTowerU, ← hφ]
  rw [Finset.prod_congr rfl (fun r _ ↦ div_pow _ _ _), Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, hS, map_mul, map_pow, mul_pow, ← pow_mul, ← mul_div_assoc, h,
    pow_add]
  field_simp

/-- Odd indices `2^{m+1} - r` for odd representatives `r`. -/
theorem artTowerC4I_odd_sub (m r : ℕ) (hr : r ∈ thetaTowerOdd m) :
    Odd (((2 ^ (m + 1) - r : ℕ) : ℤ)) := by
  have h := ((thetaTowerField_mem_odd m _).mp (artTowerC4_odd_refl m r hr).1).2
  exact_mod_cast h

/-- **Gauge factors are good** at a point `g` whose `Δ(g)` is good. -/
theorem artTowerC4I_V_good (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (hg0 : g ≠ 0)
    (hΔ : artTowerC4I_Good
      (HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) g)))
    (m : ℕ) :
    artTowerC4I_Good (HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (thetaTowerV m) g)) := by
  have hU := artTowerC4I_U_good g hg hg0 hΔ
  have hP : artTowerC4I_Good (∏ r ∈ thetaTowerOdd m,
      thetaTowerU g m ((2 ^ (m + 1) - r : ℕ) : ℤ) ^ (r ^ 2)) :=
    artTowerC4I_good_prod _ _ fun r hr ↦
      artTowerC4I_good_pow (hU m _ (artTowerC4I_odd_sub m r hr)) _
  have h := artTowerC4I_V_gauge g hg m
  refine artTowerC4I_good_pow2 m ?_
  have e : HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (thetaTowerV m) g) ^ 2 ^ m =
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) g) ^
        thetaTowerA m * (∏ r ∈ thetaTowerOdd m,
          thetaTowerU g m ((2 ^ (m + 1) - r : ℕ) : ℤ) ^ (r ^ 2))⁻¹ := by
    rw [← h, mul_assoc, mul_inv_cancel₀ hP.2.1, mul_one]
  rw [e]
  exact artTowerC4I_good_mul (artTowerC4I_good_pow hΔ _) (artTowerC4I_good_inv hP)

/-! ## The jets of `U` -/

/-- `ν(F)^{2ⁿ} ≡ 1` modulo `t^{2ⁿ}` for `F ≠ 0` (characteristic two). -/
theorem artTowerC4I_frob_dvd {F : Ω} (hF : F ≠ 0) (n : ℕ) :
    (X : PowerSeries Ω) ^ 2 ^ n ∣ modTwoJetsNorm F ^ 2 ^ n - 1 := by
  have hchar := modTwo_laurent_charP
  rw [X_pow_dvd_iff]
  intro i hi
  rw [map_sub, artTower_coeff_pow_two_pow, coeff_one]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [modTwoJetsNorm_constantCoeff hF]
  · have hnd : ¬ 2 ^ n ∣ i := fun hd ↦ absurd (Nat.le_of_dvd hpos hd) (by omega)
    simp [hnd, hpos.ne']

/-- `1 + φ = (1 + y)⁻¹` in `F₂((y))`. -/
theorem artTowerC4I_one_add_Phi :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (1 + artTower_Phi) =
      algebraMap 𝔽 Ω (1 + RatFunc.X)⁻¹ := by
  have h := artTower_PhiL_X
  rw [← HahnSeries.ofPowerSeries_X, artTower_PhiL_coe, modTwoComp,
    PowerSeries.subst_X (HasSubst.of_constantCoeff_zero' artTower_Phi_constantCoeff)] at h
  have h1 : (1 + RatFunc.X : 𝔽) ≠ 0 := by
    intro h1
    have := congrArg (algebraMap 𝔽 Ω) h1
    rw [map_add, map_one, modTwo_algebraMap_X, map_zero] at this
    exact modTwoJets_one_add_ne_zero this
  have h2 : (1 + 1 : 𝔽) = 0 := by
    rw [← map_one (algebraMap (ZMod 2) 𝔽), ← map_add, show (1 + 1 : ZMod 2) = 0 from rfl,
      map_zero]
  rw [map_add, map_one, h, ← map_one (algebraMap 𝔽 Ω), ← map_add]
  congr 1
  field_simp
  linear_combination RatFunc.X * h2

/-- **The jets of `U` are those of an element of `L_N`** (`N = 2^{m+3}`): there is a good
`h ∈ L_N` with `a_j(U) = D^{[j]} h / h` for `j < N`. -/
theorem artTowerC4I_formula (m : ℕ) :
    ∃ h : Ω, h ∈ artTower_Ly (m + 3) ∧ artTowerC4I_Good h ∧
      ∀ j < 2 ^ (m + 3), modTwoJet artTower_Uy j = artTowerC4I_D j h * h⁻¹ := by
  obtain ⟨Ξ, hΞ, hJ⟩ := thetaTower_actual_gauge m
  obtain ⟨G, hG⟩ := artTowerC4I_theta_one_pow (m + 3)
  have hS0 := modTwo_S_spec.2.1
  set ψ := modTwoSubstHom artTower_Phi artTower_Phi_constantCoeff with hψdef
  have hψ : ∀ F, ψ F = modTwoComp F artTower_Phi := fun F ↦ modTwoSubstHom_apply _ _ F
  have hψX : ψ X = artTower_Phi := modTwoSubstHom_X _ _
  have hs3 : modTwoComp (modTwoS ^ 3) artTower_Phi = artTowerC4_s ^ 3 := by
    rw [← hψ, map_pow, hψ, ← artTowerC4_s]
  set e := 7 + 3 * thetaTowerMu m
  set c := 7 + 10 * thetaTowerMu m
  set Vb := modTwoComp (thetaTowerV m) artTowerC4_s
  set Va := modTwoComp (thetaTowerV m) (artTowerC4_s ^ 3)
  have hU : artTower_Uy = (1 + artTower_Phi) ^ e * Vb ^ 3 * Va ^ 9 * artTowerC4_Y ^ c *
      (ψ Ξ) ^ 2 ^ (m + 3) := by
    calc artTower_Uy = ψ (modTwoJz ^ 7) := (hψ _).symm
      _ = _ := by
        rw [hJ, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, map_pow,
          map_add, map_one, hψX, hψ (modTwoComp (thetaTowerV m) modTwoS),
          hψ (modTwoComp (thetaTowerV m) (modTwoS ^ 3)), hψ thetaTowerY, ← artTowerC4_Y_eq,
          artTowerC4_comp_assoc _ _ _ hS0 artTower_Phi_constantCoeff, ← artTowerC4_s,
          artTowerC4_comp_assoc _ _ _ modTwoGauge_S_cube_constantCoeff
            artTower_Phi_constantCoeff, hs3, show 8 * 2 ^ m = 2 ^ (m + 3) by ring]
  -- the Laurent picture
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom artTowerC4_s artTowerC4_s_constantCoeff
  set ũ := thetaTowerU artTowerC4_s (m + 3) 1
  have hũ0 : ũ ≠ 0 := artTower_U_ne_zero _ artTowerC4_s_constantCoeff artTowerC4_s_ne_zero _
    odd_one
  have hY0 : HahnSeries.ofPowerSeries ℤ (ZMod 2) artTowerC4_Y ≠ 0 :=
    thetaTowerField_comp_ne_zero _ artTowerC4_s_constantCoeff _ (by
      rw [thetaTowerField_jacobi_constantCoeff]; exact one_ne_zero)
  have hYθ : HahnSeries.ofPowerSeries ℤ (ZMod 2) artTowerC4_Y =
      φ G ^ 2 ^ (m + 3) * ũ⁻¹ := by
    have h1 : ũ = φ (thetaTowerLevelTheta (m + 3) 1) /
        HahnSeries.ofPowerSeries ℤ (ZMod 2) artTowerC4_Y := by
      rw [hφ]
      rfl
    rw [h1, hG, map_pow]
    have h2 : φ G ^ 2 ^ (m + 3) ≠ 0 := by
      intro h0
      apply hũ0
      rw [h1, hG, map_pow, h0, zero_div]
    field_simp
  set h : Ω := algebraMap 𝔽 Ω (1 + RatFunc.X)⁻¹ ^ e *
    HahnSeries.ofPowerSeries ℤ (ZMod 2) Vb ^ 3 * HahnSeries.ofPowerSeries ℤ (ZMod 2) Va ^ 9 *
      ũ⁻¹ ^ c with hdef
  set F : Ω := φ G ^ c * HahnSeries.ofPowerSeries ℤ (ZMod 2) (ψ Ξ) with hFdef
  have hUL : HahnSeries.ofPowerSeries ℤ (ZMod 2) artTower_Uy = h * F ^ 2 ^ (m + 3) := by
    rw [hU, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, map_pow,
      artTowerC4I_one_add_Phi, hYθ, hdef, hFdef]
    ring
  have hU0 : HahnSeries.ofPowerSeries ℤ (ZMod 2) artTower_Uy ≠ 0 := by
    intro h0
    have h1 : artTower_Uy = 0 := HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
    have h2 : constantCoeff artTower_Uy = 1 := by
      rw [artTower_Uy, modTwoGauge_comp_constantCoeff _ _ artTower_Phi_constantCoeff, map_pow,
        modTwoGauge_Jz_constantCoeff, one_pow]
    rw [h1, map_zero] at h2
    exact zero_ne_one h2
  refine ⟨h, ?_, ?_, ?_⟩
  · -- membership in `L_N`
    have hle := artTowerC4I_mono (show m ≤ m + 3 by omega)
    have hVb : HahnSeries.ofPowerSeries ℤ (ZMod 2) Vb ∈ artTower_Ly m := by
      have h1 := artTowerC4_PhiL_mem m (thetaTower_gauge_mem m).1
      rwa [artTower_PhiL_coe, artTowerC4_comp_assoc _ _ _ hS0 artTower_Phi_constantCoeff,
        ← artTowerC4_s] at h1
    have hVa : HahnSeries.ofPowerSeries ℤ (ZMod 2) Va ∈ artTower_Ly m := by
      have h1 := artTowerC4_PhiL_mem m (thetaTower_gauge_mem m).2
      rwa [artTower_PhiL_coe, artTowerC4_comp_assoc _ _ _ modTwoGauge_S_cube_constantCoeff
        artTower_Phi_constantCoeff, hs3] at h1
    exact mul_mem (mul_mem (mul_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _)
      (pow_mem (hle hVb) _)) (pow_mem (hle hVa) _))
      (pow_mem (inv_mem (artTowerC4_U_mem _ odd_one)) _)
  · -- goodness
    have hb := artTowerC4I_V_good _ artTowerC4_s_constantCoeff artTowerC4_s_ne_zero
      (by rw [artTowerC4I_delta_b]; exact artTowerC4I_good_b) m
    have ha := artTowerC4I_V_good _ artTowerC4I_s3_constantCoeff artTowerC4I_s3_ne_zero
      (by rw [artTowerC4I_delta_a, artTowerC4I_a]; exact artTowerC4I_good_a) m
    have hu := artTowerC4I_U_good _ artTowerC4_s_constantCoeff artTowerC4_s_ne_zero
      (by rw [artTowerC4I_delta_b]; exact artTowerC4I_good_b) (m + 3) 1 odd_one
    have h1 : artTowerC4I_Good (algebraMap 𝔽 Ω (1 + RatFunc.X)⁻¹) := by
      rw [map_inv₀]
      exact artTowerC4I_good_inv artTowerC4I_good_one_add_y
    exact artTowerC4I_good_mul (artTowerC4I_good_mul (artTowerC4I_good_mul
      (artTowerC4I_good_pow h1 _) (artTowerC4I_good_pow hb _)) (artTowerC4I_good_pow ha _))
      (artTowerC4I_good_pow (artTowerC4I_good_inv hu) _)
  · -- the jets
    intro j hj
    have hF0 : F ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by positivity), mul_zero] at hUL
      exact hU0 hUL
    obtain ⟨B, hB⟩ := artTowerC4I_frob_dvd hF0 (m + 3)
    have hmj : modTwoJet artTower_Uy j =
        coeff j (modTwoJetsNorm (HahnSeries.ofPowerSeries ℤ (ZMod 2) artTower_Uy)) := by
      rw [modTwoJetsNorm_coe, modTwoNormTaylor, coeff_mk]
    rw [hmj, hUL, modTwoJetsNorm_mul, modTwoJetsNorm_pow,
      show modTwoJetsNorm F ^ 2 ^ (m + 3) = 1 + X ^ 2 ^ (m + 3) * B by rw [← hB]; ring,
      mul_add, mul_one, map_add, mul_left_comm, coeff_X_pow_mul']
    simp only [show ¬ 2 ^ (m + 3) ≤ j by omega, ↓reduceIte, add_zero]
    rw [modTwoJetsNorm, coeff_mul_C, artTowerC4I_D]

/-- `((y(1+y) : F₂⟦y⟧) : F₂((y))) = π`. -/
theorem artTowerC4I_pi_coe :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (X * (1 + X)) = artTowerC4I_pi := by
  rw [artTowerC4I_pi_eq, map_mul (algebraMap 𝔽 Ω), map_add (algebraMap 𝔽 Ω),
    map_one (algebraMap 𝔽 Ω), modTwo_algebraMap_X, map_mul (HahnSeries.ofPowerSeries ℤ (ZMod 2)),
    map_add (HahnSeries.ofPowerSeries ℤ (ZMod 2)), map_one (HahnSeries.ofPowerSeries ℤ (ZMod 2)),
    HahnSeries.ofPowerSeries_X]

/-- **The cleared jets as jets of a good element of `L_N`**: `S_j = π^j D^{[j]} h / h`. -/
theorem artTowerC4I_S_formula (j : ℕ) :
    ∃ n, ∃ h ∈ artTower_Ly n, artTowerC4I_Good h ∧
      artTower_S j = artTowerC4I_pi ^ j * (artTowerC4I_D j h * h⁻¹) := by
  obtain ⟨h, hL, hgood, hjet⟩ := artTowerC4I_formula j
  have hj : j < 2 ^ (j + 3) := by
    have := Nat.lt_two_pow_self (n := j)
    have : 2 ^ j ≤ 2 ^ (j + 3) := Nat.pow_le_pow_right two_pos (by omega)
    omega
  refine ⟨j + 3, h, hL, hgood, ?_⟩
  rw [artTower_S, artTowerC4I_pi_coe, hjet j hj]

end Ising3D
