import Ising.Shared.Pressure.Coercivity.Finite

/-!
# Curvature floors: finite-volume convexity and the thermodynamic limit

From the variance bounds of `CoercFinite.lean`:

* `coerc_box_convex`: `log Z_Λ(K) - |bonds Λ| (1/36) log cosh 6K` is convex on `[0, ∞)`;
* `coerc_box_temp_convex`: `z ↦ log Z_Λ(K(z))` is convex on `[0, ∞)`, `K(z) = arcosh(e^z)/6`;
* `coerc_convex_sub` (SC-C2): `ψ(K) - (1/12) log cosh 6K` is convex on `[0, ∞)`;
* `coerc_strict` (SC-C2): `ψ(K) - (3/2) sech²(6M) K²` is convex on `[0, M]`;
* `coerc_temp_convex` (SC-C4): `z ↦ ψ(K(z))` is convex on `[0, ∞)`.

Convexity in the temperature coordinate `z = log cosh 6K` is proved in the form of a
three-point slope inequality in the variable `K` (`coerc_slopes_of_deriv`, by Cauchy's mean
value theorem), which avoids differentiating `arcosh` and passes to pointwise limits.
-/

open Filter Topology

namespace Ising3D

noncomputable section

/-- The temperature coordinate `z(K) = log cosh 6K`. -/
def coerc_z (K : ℝ) : ℝ := Real.log (Real.cosh (6 * K))

/-- The derivative of `K ↦ log cosh 6K` is `6 tanh 6K`. -/
theorem coerc_hasDerivAt_log_cosh_six (K : ℝ) :
    HasDerivAt (fun y ↦ Real.log (Real.cosh (6 * y))) (6 * Real.tanh (6 * K)) K := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 6 * y) 6 K := by
    simpa using (hasDerivAt_id K).const_mul (6 : ℝ)
  have h2 := h1.cosh.log (Real.cosh_pos _).ne'
  convert h2 using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  ring

/-- The derivative of the temperature coordinate is `6 tanh 6K`. -/
theorem coerc_hasDerivAt_z (K : ℝ) : HasDerivAt coerc_z (6 * Real.tanh (6 * K)) K :=
  coerc_hasDerivAt_log_cosh_six K

/-- The derivative of `K ↦ tanh 6K` is `6 sech² 6K`. -/
theorem coerc_hasDerivAt_tanh_six (K : ℝ) :
    HasDerivAt (fun y ↦ Real.tanh (6 * y)) (6 / Real.cosh (6 * K) ^ 2) K := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 6 * y) 6 K := by
    simpa using (hasDerivAt_id K).const_mul (6 : ℝ)
  have h := (coerc_hasDerivAt_tanh (6 * K)).comp K h1
  have h0 : HasDerivAt (fun y : ℝ ↦ Real.tanh (6 * y)) (1 / Real.cosh (6 * K) ^ 2 * 6) K := h
  convert h0 using 1
  ring

/-- The derivative of the comparison function `g` is `(1/2) tanh 6K`. -/
theorem coerc_hasDerivAt_g (K : ℝ) : HasDerivAt coerc_g (Real.tanh (6 * K) / 2) K := by
  have h : HasDerivAt coerc_g (6 * Real.tanh (6 * K) / 12) K :=
    (coerc_hasDerivAt_log_cosh_six K).div_const 12
  convert h using 1
  ring

/-- `tanh 6K > 0` for `K > 0`. -/
theorem coerc_tanh_six_pos {K : ℝ} (hK : 0 < K) : 0 < Real.tanh (6 * K) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos _)

/-- The temperature coordinate vanishes at `K = 0`. -/
theorem coerc_z_zero : coerc_z 0 = 0 := by simp [coerc_z]

/-- The temperature coordinate is nondecreasing on `[0, ∞)`. -/
theorem coerc_z_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : coerc_z a ≤ coerc_z b := by
  refine Real.log_le_log (Real.cosh_pos _) (Real.cosh_le_cosh.2 ?_)
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
  linarith

/-- The temperature coordinate is increasing on `[0, ∞)`. -/
theorem coerc_z_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : coerc_z a < coerc_z b := by
  refine Real.log_lt_log (Real.cosh_pos _) (Real.cosh_lt_cosh.2 ?_)
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
  linarith

/-- The temperature coordinate is nonnegative. -/
theorem coerc_z_nonneg (K : ℝ) : 0 ≤ coerc_z K := Real.log_nonneg (Real.one_le_cosh _)

/-- `K(z)` inverts the temperature coordinate: `log cosh (6 K(z)) = z` for `z ≥ 0`. -/
theorem coerc_z_Kz {z : ℝ} (hz : 0 ≤ z) : coerc_z (coerc_Kz z) = z := by
  have h1 : (1 : ℝ) ≤ Real.exp z := Real.one_le_exp hz
  rw [coerc_z, coerc_Kz, mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0), Real.cosh_arcosh h1,
    Real.log_exp]

/-- `K(z) ≥ 0` for `z ≥ 0`. -/
theorem coerc_Kz_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ coerc_Kz z :=
  div_nonneg (Real.arcosh_nonneg (Real.one_le_exp hz)) (by norm_num)

/-- `K(z)` is increasing. -/
theorem coerc_Kz_lt {z₁ z₂ : ℝ} (h : z₁ < z₂) : coerc_Kz z₁ < coerc_Kz z₂ := by
  unfold coerc_Kz
  exact div_lt_div_of_pos_right
    ((Real.arcosh_lt_arcosh (Real.exp_pos _) (Real.exp_pos _)).2 (Real.exp_lt_exp.2 h))
    (by norm_num)

/-! ### Finite-volume convexity -/

/-- Finite-volume convex subtraction: `log Z_Λ(K) - |bonds Λ| (1/36) log cosh 6K` is convex on
`[0, ∞)`. -/
theorem coerc_box_convex (Λ : Finset Site) :
    ConvexOn ℝ (Set.Ici 0) fun K ↦
      Real.log (partitionFn Λ (fun _ ↦ K) 0) -
        (bonds Λ).card * Real.log (Real.cosh (6 * K)) / 36 := by
  have hd1 : ∀ K : ℝ, HasDerivAt (fun K ↦ Real.log (partitionFn Λ (fun _ ↦ K) 0) -
        (bonds Λ).card * Real.log (Real.cosh (6 * K)) / 36)
      (gibbs Λ (fun _ ↦ K) 0 (coerc_energy Λ) -
        (bonds Λ).card * (6 * Real.tanh (6 * K)) / 36) K := fun K ↦
    (coerc_hasDerivAt_log_partitionFn Λ K).sub
      (((coerc_hasDerivAt_log_cosh_six K).const_mul _).div_const 36)
  have hd2 : ∀ K : ℝ, HasDerivAt (fun K ↦ gibbs Λ (fun _ ↦ K) 0 (coerc_energy Λ) -
        (bonds Λ).card * (6 * Real.tanh (6 * K)) / 36)
      (coerc_var Λ K - (bonds Λ).card * (6 * (6 / Real.cosh (6 * K) ^ 2)) / 36) K := fun K ↦
    (coerc_hasDerivAt_energy Λ K).sub
      ((((coerc_hasDerivAt_tanh_six K).const_mul 6).const_mul _).div_const 36)
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0)
    (fun K _ ↦ (hd1 K).continuousAt.continuousWithinAt) (fun K _ ↦ (hd1 K).hasDerivWithinAt)
    (fun K _ ↦ (hd2 K).hasDerivWithinAt) fun K hK ↦ ?_
  rw [interior_Ici] at hK
  have h := coerc_var_ge_card Λ (le_of_lt hK)
  have e : ((bonds Λ).card : ℝ) * (6 * (6 / Real.cosh (6 * K) ^ 2)) / 36 =
      (bonds Λ).card / Real.cosh (6 * K) ^ 2 := by ring
  rw [e]
  linarith

/-- **Slope inequality in the temperature coordinate.** If `F' = m`, `m' = V` and
`V ≥ (12 / sinh 12K) m` on `(0, ∞)`, then the slopes of `F` with respect to `z = log cosh 6K`
are nondecreasing: for `0 ≤ x < y < w`,
`(F y - F x) (z w - z y) ≤ (F w - F y) (z y - z x)`. -/
theorem coerc_slopes_of_deriv {F m V : ℝ → ℝ} (hF : ∀ K, HasDerivAt F (m K) K)
    (hm : ∀ K, HasDerivAt m (V K) K)
    (hV : ∀ K, 0 < K → 12 / Real.sinh (12 * K) * m K ≤ V K)
    {x y w : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyw : y < w) :
    (F y - F x) * (coerc_z w - coerc_z y) ≤ (F w - F y) * (coerc_z y - coerc_z x) := by
  set G : ℝ → ℝ := fun K ↦ m K / (6 * Real.tanh (6 * K)) with hG
  have hGd : ∀ K : ℝ, 0 < K → HasDerivAt G
      ((V K * (6 * Real.tanh (6 * K)) - m K * (6 * (6 / Real.cosh (6 * K) ^ 2))) /
        (6 * Real.tanh (6 * K)) ^ 2) K := fun K hK ↦
    (hm K).div ((coerc_hasDerivAt_tanh_six K).const_mul 6)
      (mul_pos (by norm_num) (coerc_tanh_six_pos hK)).ne'
  have hGmono : MonotoneOn G (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun K hK ↦ (hGd K hK).continuousAt.continuousWithinAt)
      (fun K hK ↦ ?_) fun K hK ↦ ?_
    · rw [interior_Ioi] at hK
      exact (hGd K hK).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi] at hK
      have hK' : 0 < K := hK
      rw [(hGd K hK').deriv]
      refine div_nonneg ?_ (sq_nonneg _)
      have hs : 0 < Real.sinh (6 * K) := Real.sinh_pos_iff.2 (by positivity)
      have hc : 0 < Real.cosh (6 * K) := Real.cosh_pos _
      have hV' := hV K hK'
      rw [show 12 * K = 2 * (6 * K) by ring, Real.sinh_two_mul] at hV'
      have e : V K * (6 * Real.tanh (6 * K)) - m K * (6 * (6 / Real.cosh (6 * K) ^ 2)) =
          6 * Real.sinh (6 * K) / Real.cosh (6 * K) *
            (V K - 12 / (2 * Real.sinh (6 * K) * Real.cosh (6 * K)) * m K) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp
        ring
      rw [e]
      exact mul_nonneg (by positivity) (sub_nonneg.2 hV')
  have hmvt : ∀ a b : ℝ, 0 ≤ a → a < b →
      ∃ ξ ∈ Set.Ioo a b, F b - F a = (coerc_z b - coerc_z a) * G ξ := by
    intro a b ha hab
    obtain ⟨ξ, hξ, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F m hab
      (fun K _ ↦ (hF K).continuousAt.continuousWithinAt) (fun K _ ↦ hF K) coerc_z
      (fun K ↦ 6 * Real.tanh (6 * K))
      (fun K _ ↦ (coerc_hasDerivAt_z K).continuousAt.continuousWithinAt)
      (fun K _ ↦ coerc_hasDerivAt_z K)
    refine ⟨ξ, hξ, ?_⟩
    have ht := coerc_tanh_six_pos (lt_of_le_of_lt ha hξ.1)
    simp only [hG]
    field_simp
    linarith
  obtain ⟨ξ₁, hξ₁, e₁⟩ := hmvt x y hx hxy
  obtain ⟨ξ₂, hξ₂, e₂⟩ := hmvt y w (hx.trans hxy.le) hyw
  have hξ : G ξ₁ ≤ G ξ₂ := hGmono (Set.mem_Ioi.2 (lt_of_le_of_lt hx hξ₁.1))
    (Set.mem_Ioi.2 (lt_trans (lt_of_le_of_lt hx hxy) hξ₂.1)) (hξ₁.2.trans hξ₂.1).le
  rw [e₁, e₂]
  have h1 := sub_nonneg.2 (coerc_z_le hx hxy.le)
  have h2 := sub_nonneg.2 (coerc_z_le (hx.trans hxy.le) hyw.le)
  nlinarith [mul_le_mul_of_nonneg_left hξ (mul_nonneg h1 h2)]

/-- A function of `K ≥ 0` whose slopes with respect to `z = log cosh 6K` are nondecreasing is
convex as a function of `z`. -/
theorem coerc_convexOn_Kz_of_slopes {F : ℝ → ℝ}
    (hF : ∀ x y w : ℝ, 0 ≤ x → x < y → y < w →
      (F y - F x) * (coerc_z w - coerc_z y) ≤ (F w - F y) * (coerc_z y - coerc_z x)) :
    ConvexOn ℝ (Set.Ici 0) fun z ↦ F (coerc_Kz z) := by
  refine convexOn_of_slope_mono_adjacent (convex_Ici 0) ?_
  intro z₁ z₂ z₃ h1 h3 h12 h23
  have h1' : 0 ≤ z₁ := h1
  have h2' : 0 ≤ z₂ := h1'.trans h12.le
  have h3' : 0 ≤ z₃ := h3
  have h := hF (coerc_Kz z₁) (coerc_Kz z₂) (coerc_Kz z₃) (coerc_Kz_nonneg h1')
    (coerc_Kz_lt h12) (coerc_Kz_lt h23)
  rw [coerc_z_Kz h1', coerc_z_Kz h2', coerc_z_Kz h3'] at h
  rw [div_le_div_iff₀ (sub_pos.2 h12) (sub_pos.2 h23)]
  linarith

/-- The slopes of `log Z_Λ` with respect to `z = log cosh 6K` are nondecreasing. -/
theorem coerc_box_slopes (Λ : Finset Site) {x y w : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hyw : y < w) :
    (Real.log (partitionFn Λ (fun _ ↦ y) 0) - Real.log (partitionFn Λ (fun _ ↦ x) 0)) *
        (coerc_z w - coerc_z y) ≤
      (Real.log (partitionFn Λ (fun _ ↦ w) 0) - Real.log (partitionFn Λ (fun _ ↦ y) 0)) *
        (coerc_z y - coerc_z x) :=
  coerc_slopes_of_deriv (F := fun K ↦ Real.log (partitionFn Λ (fun _ ↦ K) 0))
    (m := fun K ↦ gibbs Λ (fun _ ↦ K) 0 (coerc_energy Λ)) (V := coerc_var Λ)
    (coerc_hasDerivAt_log_partitionFn Λ) (coerc_hasDerivAt_energy Λ)
    (fun _ hK ↦ (coerc_var_ge_mean Λ hK).2) hx hxy hyw

/-- Finite-volume temperature coordinate: `z ↦ log Z_Λ(K(z))` is convex on `[0, ∞)`,
`K(z) = arcosh(e^z)/6`. -/
theorem coerc_box_temp_convex (Λ : Finset Site) :
    ConvexOn ℝ (Set.Ici 0) fun z ↦ Real.log (partitionFn Λ (fun _ ↦ coerc_Kz z) 0) :=
  coerc_convexOn_Kz_of_slopes (F := fun K ↦ Real.log (partitionFn Λ (fun _ ↦ K) 0))
    fun _ _ _ hx hxy hyw ↦ coerc_box_slopes Λ hx hxy hyw

/-! ### The thermodynamic limit -/

/-- A pointwise limit of convex functions is convex. -/
theorem coerc_convexOn_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {s : Set ℝ}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (hs : Convex ℝ s) (hF : ∀ i, ConvexOn ℝ s (F i))
    (h : ∀ x ∈ s, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) : ConvexOn ℝ s f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  exact le_of_tendsto_of_tendsto' (h _ (hs hx hy ha hb hab))
    (((h x hx).const_smul a).add ((h y hy).const_smul b)) fun i ↦ (hF i).2 hx hy ha hb hab

/-- **SC-C2.** `ψ(K) - (1/12) log cosh 6K` is convex on `[0, ∞)`. -/
theorem coerc_convex_sub : ConvexOn ℝ (Set.Ici 0) fun K ↦ isoPressure K - coerc_g K := by
  refine coerc_convexOn_of_tendsto (l := atTop)
    (F := fun (L : Fin 3 → ℕ) K ↦ ((L 0 * L 1 * L 2 : ℕ) : ℝ)⁻¹ •
      (Real.log (partitionFn (box L) (fun _ ↦ K) 0) -
        (bonds (box L)).card * Real.log (Real.cosh (6 * K)) / 36))
    (convex_Ici 0) (fun L ↦ (coerc_box_convex (box L)).smul (by positivity)) fun K _ ↦ ?_
  have h1 := tendsto_pressure (fun _ ↦ K) 0
  have h2 := tendsto_card_bonds_box_div.mul_const (Real.log (Real.cosh (6 * K)) / 36)
  have e : isoPressure K - coerc_g K =
      pressure (fun _ ↦ K) 0 - 3 * (Real.log (Real.cosh (6 * K)) / 36) := by
    unfold isoPressure coerc_g
    ring
  rw [e]
  refine (h1.sub h2).congr fun L ↦ ?_
  simp only [smul_eq_mul]
  ring

/-- The comparison function `g` is convex. -/
theorem coerc_g_convex : ConvexOn ℝ Set.univ coerc_g := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun K ↦ Real.tanh (6 * K) / 2)
    (f'' := fun K ↦ 6 / Real.cosh (6 * K) ^ 2 / 2) convex_univ
    (fun K _ ↦ (coerc_hasDerivAt_g K).continuousAt.continuousWithinAt)
    (fun K _ ↦ (coerc_hasDerivAt_g K).hasDerivWithinAt)
    (fun K _ ↦ ((coerc_hasDerivAt_tanh_six K).div_const 2).hasDerivWithinAt) fun K _ ↦ ?_
  have hc : 0 < Real.cosh (6 * K) := Real.cosh_pos _
  positivity

/-- The pressure is convex on `[0, ∞)`. -/
theorem coerc_isoPressure_convex : ConvexOn ℝ (Set.Ici 0) isoPressure :=
  (coerc_convex_sub.add (coerc_g_convex.subset (Set.subset_univ _) (convex_Ici 0))).congr
    fun K _ ↦ by simp only [Pi.add_apply, sub_add_cancel]

/-- **SC-C2, strict convexity.** For `M > 0`, `ψ(K) - (3/2) sech²(6M) K²` is convex on
`[0, M]`. -/
theorem coerc_strict {M : ℝ} (hM : 0 < M) :
    ConvexOn ℝ (Set.Icc 0 M) fun K ↦ isoPressure K - 3 / 2 / Real.cosh (6 * M) ^ 2 * K ^ 2 := by
  have h1 : ConvexOn ℝ (Set.Icc 0 M) fun K ↦ isoPressure K - coerc_g K :=
    coerc_convex_sub.subset Set.Icc_subset_Ici_self (convex_Icc 0 M)
  have h2 : ConvexOn ℝ (Set.Icc 0 M)
      fun K ↦ coerc_g K - 3 / 2 / Real.cosh (6 * M) ^ 2 * K ^ 2 := by
    have hsq : ∀ K : ℝ, HasDerivAt (fun K : ℝ ↦ K ^ 2) (2 * K) K := fun K ↦ by
      simpa using hasDerivAt_pow 2 K
    have hlin : ∀ K : ℝ, HasDerivAt (fun K : ℝ ↦ 2 * K) 2 K := fun K ↦ by
      simpa using (hasDerivAt_id K).const_mul (2 : ℝ)
    have hd1 : ∀ K : ℝ, HasDerivAt (fun K ↦ coerc_g K - 3 / 2 / Real.cosh (6 * M) ^ 2 * K ^ 2)
        (Real.tanh (6 * K) / 2 - 3 / 2 / Real.cosh (6 * M) ^ 2 * (2 * K)) K := fun K ↦
      (coerc_hasDerivAt_g K).sub ((hsq K).const_mul _)
    have hd2 : ∀ K : ℝ, HasDerivAt
        (fun K ↦ Real.tanh (6 * K) / 2 - 3 / 2 / Real.cosh (6 * M) ^ 2 * (2 * K))
        (6 / Real.cosh (6 * K) ^ 2 / 2 - 3 / 2 / Real.cosh (6 * M) ^ 2 * 2) K := fun K ↦
      ((coerc_hasDerivAt_tanh_six K).div_const 2).sub ((hlin K).const_mul _)
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 M)
      (fun K _ ↦ (hd1 K).continuousAt.continuousWithinAt) (fun K _ ↦ (hd1 K).hasDerivWithinAt)
      (fun K _ ↦ (hd2 K).hasDerivWithinAt) fun K hK ↦ ?_
    rw [interior_Icc] at hK
    have hc : Real.cosh (6 * K) ≤ Real.cosh (6 * M) := Real.cosh_le_cosh.2 (by
      rw [abs_of_nonneg (by linarith [hK.1]), abs_of_nonneg (by linarith)]
      linarith [hK.2])
    have hcK : 0 < Real.cosh (6 * K) := Real.cosh_pos _
    have hle : 1 / Real.cosh (6 * M) ^ 2 ≤ 1 / Real.cosh (6 * K) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hcK.le hc 2)
    have e : 6 / Real.cosh (6 * K) ^ 2 / 2 - 3 / 2 / Real.cosh (6 * M) ^ 2 * 2 =
        3 * (1 / Real.cosh (6 * K) ^ 2 - 1 / Real.cosh (6 * M) ^ 2) := by ring
    rw [e]
    linarith
  exact (h1.add h2).congr fun K _ ↦ by
    simp only [Pi.add_apply]
    ring

/-- The slopes of the pressure with respect to `z = log cosh 6K` are nondecreasing: for
`0 ≤ x < y < w`, `(ψ(y) - ψ(x)) (z(w) - z(y)) ≤ (ψ(w) - ψ(y)) (z(y) - z(x))`. -/
theorem coerc_isoPressure_slopes {x y w : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyw : y < w) :
    (isoPressure y - isoPressure x) * (coerc_z w - coerc_z y) ≤
      (isoPressure w - isoPressure y) * (coerc_z y - coerc_z x) := by
  have t := fun K : ℝ ↦ tendsto_pressure (fun _ ↦ K) 0
  refine le_of_tendsto_of_tendsto' (((t y).sub (t x)).mul_const _)
    (((t w).sub (t y)).mul_const _) fun L ↦ ?_
  have h := coerc_box_slopes (box L) hx hxy hyw
  have hN : (0 : ℝ) ≤ (((L 0 * L 1 * L 2 : ℕ) : ℝ))⁻¹ := by positivity
  have h' := mul_le_mul_of_nonneg_left h hN
  calc _ = (((L 0 * L 1 * L 2 : ℕ) : ℝ))⁻¹ *
        ((Real.log (partitionFn (box L) (fun _ ↦ y) 0) -
          Real.log (partitionFn (box L) (fun _ ↦ x) 0)) * (coerc_z w - coerc_z y)) := by ring
    _ ≤ _ := h'
    _ = _ := by ring

/-- **SC-C4.** The pressure is convex in the temperature coordinate `z = log cosh 6K`. -/
theorem coerc_temp_convex : ConvexOn ℝ (Set.Ici 0) fun z ↦ isoPressure (coerc_Kz z) :=
  coerc_convexOn_Kz_of_slopes fun _ _ _ hx hxy hyw ↦ coerc_isoPressure_slopes hx hxy hyw

end

end Ising3D
