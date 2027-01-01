import Ising.Shared.Analyticity.BlockDynamics.BlockConst
import Ising.Shared.Lattice.GibbsStates.GibbsBetaMono

/-!
# The constants of the Ott route satisfy their requirements

* `ottConst_blockOK_l`: below the critical coupling, the block radius `ottConst_l β` satisfies
  `ottConst_blockOK` (finite susceptibility and `θ ≤ 1/8`).
* `ottConst_q_pos`, `ottConst_q_le_half`, `ottConst_lam_pos`, `ottConst_lam_lt_one`,
  `ottConst_delta_pos`, `ottConst_delta_lt_one`: elementary bounds.
* `ottConst_sweepOK_S`: the number of sweeps `ottConst_S β l` satisfies `ottConst_sweepOK`.
* `ottConst_exists_scaleOK`: some scale `L` satisfies `ottConst_scaleOK` (the bad-box probability
  `ottConst_eps l L (ottConst_K l L)` tends to `0` as `L → ∞`), hence so does `ottConst_L β`
  (`ottConst_scaleOK_L`).
* `ottConst_K_pos`, `ottConst_epsz_pos`: the slab height is at least `1` and the radius in the
  complex coupling is positive.
-/

open Filter Topology

namespace Ising3D

/-- **Existence of the block radius.** For `0 < β < β_c` the susceptibility is finite and
`l = ottConst_l β` satisfies `48 χ ≤ 2 l + 1`, that is `θ = 6 χ / (2 l + 1) ≤ 1/8`. -/
theorem ottConst_blockOK_l {β : ℝ} (hβ : 0 < β) (hβc : β < criticalCoupling) :
    ottConst_blockOK β (ottConst_l β) := by
  refine ⟨hβ, summable_twoPoint_of_lt_criticalCoupling hβ.le hβc, ?_⟩
  have h := Nat.le_ceil (24 * ottConst_chi β)
  unfold ottConst_l
  linarith

/-- The exclusion volume `m` is at least `125`. -/
theorem ottConst_m_ge (l : ℕ) : 125 ≤ ottConst_m l := by
  unfold ottConst_m
  calc 125 = 5 ^ 3 := by norm_num
    _ ≤ (4 * l + 5) ^ 3 := Nat.pow_le_pow_left (by omega) 3

/-- The coin parameter `q` is positive. -/
theorem ottConst_q_pos (l : ℕ) : 0 < ottConst_q l := by
  have h : (0 : ℝ) < ottConst_m l := by exact_mod_cast (by have := ottConst_m_ge l; omega)
  unfold ottConst_q
  positivity

/-- The coin parameter `q` is at most `1/2`. -/
theorem ottConst_q_le_half (l : ℕ) : ottConst_q l ≤ 1 / 2 := by
  have h : (125 : ℝ) ≤ ottConst_m l := by exact_mod_cast ottConst_m_ge l
  unfold ottConst_q
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- `b q ≤ 1/2`: a block is smaller than the exclusion volume. -/
theorem ottConst_b_mul_q_le (l : ℕ) : (ottConst_b l : ℝ) * ottConst_q l ≤ 1 / 2 := by
  have hbm : (ottConst_b l : ℝ) ≤ ottConst_m l := by
    unfold ottConst_b ottConst_m
    exact_mod_cast Nat.pow_le_pow_left (by omega : 2 * l + 1 ≤ 4 * l + 5) 3
  have hm : (0 : ℝ) < ottConst_m l := by
    exact_mod_cast (by have := ottConst_m_ge l; omega : 0 < ottConst_m l)
  unfold ottConst_q
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The contraction factor `λ` is positive. -/
theorem ottConst_lam_pos (l : ℕ) : 0 < ottConst_lam l := by
  have h := ottConst_b_mul_q_le l
  unfold ottConst_lam
  linarith

/-- The contraction factor `λ` is smaller than `1`. -/
theorem ottConst_lam_lt_one (l : ℕ) : ottConst_lam l < 1 := by
  have hb : (0 : ℝ) < ottConst_b l := by
    unfold ottConst_b
    positivity
  have h := mul_pos hb (ottConst_q_pos l)
  unfold ottConst_lam
  linarith

/-- `δ` is positive. -/
theorem ottConst_delta_pos (β : ℝ) : 0 < ottConst_delta β := by
  unfold ottConst_delta ottConst_thr
  norm_num
  exact div_pos (Real.exp_pos _) (mul_pos two_pos (Real.cosh_pos _))

/-- `δ` is smaller than `1`. -/
theorem ottConst_delta_lt_one (β : ℝ) : ottConst_delta β < 1 := by
  unfold ottConst_delta ottConst_thr
  norm_num
  rw [div_lt_one (mul_pos two_pos (Real.cosh_pos _)), Real.cosh_eq]
  linarith [Real.exp_pos (β * 6)]

/-- **The number of sweeps.** `S = ottConst_S β l` satisfies `ε_S ≤ 1 / (16 (2 l + 3)³)`. -/
theorem ottConst_sweepOK_S (β : ℝ) (l : ℕ) : ottConst_sweepOK β l (ottConst_S β l) := by
  have hδ0 := ottConst_delta_pos β
  have hδ1 := ottConst_delta_lt_one β
  set x : ℝ := ottConst_delta β ^ ottConst_b l with hx
  have hx0 : 0 < x := pow_pos hδ0 _
  have hx1 : x ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
  have hA : (0 : ℝ) < 16 * (2 * (l : ℝ) + 3) ^ 3 := by positivity
  have hS : Real.log (16 * (2 * (l : ℝ) + 3) ^ 3) ≤ x * (ottConst_S β l : ℝ) := by
    have h := Nat.le_ceil (Real.log (16 * (2 * (l : ℝ) + 3) ^ 3) / x)
    rw [div_le_iff₀ hx0] at h
    unfold ottConst_S
    rw [← hx]
    linarith
  unfold ottConst_sweepOK ottConst_epsS
  rw [← hx]
  calc (1 - x) ^ ottConst_S β l ≤ Real.exp (-x) ^ ottConst_S β l :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) _
    _ = Real.exp (-(x * (ottConst_S β l : ℝ))) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
    _ ≤ Real.exp (-Real.log (16 * (2 * (l : ℝ) + 3) ^ 3)) := Real.exp_le_exp.2 (by linarith)
    _ = 1 / (16 * (2 * (l : ℝ) + 3) ^ 3) := by rw [Real.exp_neg, Real.exp_log hA, one_div]

/-- The slab height `K(L)` is at least `1`. -/
theorem ottConst_K_pos (l L : ℕ) : 1 ≤ ottConst_K l L :=
  Nat.le_add_left 1 _

/-- The slab height `K = K(L)` satisfies `L ≤ a K` and `K < L / a + 2`, where `a = -log λ`. -/
theorem ottConst_K_bounds (l L : ℕ) :
    (L : ℝ) ≤ -Real.log (ottConst_lam l) * ottConst_K l L ∧
      (ottConst_K l L : ℝ) < L / -Real.log (ottConst_lam l) + 2 := by
  have ha0 : 0 < -Real.log (ottConst_lam l) := by
    linarith [Real.log_neg (ottConst_lam_pos l) (ottConst_lam_lt_one l)]
  have h1 := Nat.le_ceil ((L : ℝ) / -Real.log (ottConst_lam l))
  have h2 := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg L) ha0.le)
  rw [div_le_iff₀ ha0] at h1
  unfold ottConst_K
  push_cast
  constructor <;> nlinarith

/-- The slab height is long enough for the contraction: `λ^{K(L)} ≤ e^{-L}`. -/
theorem ottConst_lam_pow_K_le (l L : ℕ) : ottConst_lam l ^ ottConst_K l L ≤ Real.exp (-L) := by
  calc ottConst_lam l ^ ottConst_K l L
      = Real.exp (-(-Real.log (ottConst_lam l) * ottConst_K l L)) := by
        rw [neg_mul, neg_neg, mul_comm (Real.log _), Real.exp_natCast_mul,
          Real.exp_log (ottConst_lam_pos l)]
    _ ≤ Real.exp (-L) := Real.exp_le_exp.2 (neg_le_neg (ottConst_K_bounds l L).1)

/-- Along the scales `L = (4 l + 4) m`, the bad-box bound `ottConst_eps l L (ottConst_K l L)` is
at most `C m⁴ e^{-m} + C' m⁴ λ^m` for `m ≥ 2`, hence tends to `0`. -/
theorem ottConst_eps_tendsto_zero (l : ℕ) :
    Tendsto (fun m : ℕ ↦ ottConst_eps l ((4 * l + 4) * m) (ottConst_K l ((4 * l + 4) * m)))
      atTop (𝓝 0) := by
  have hl0 := ottConst_lam_pos l
  have hl1 := ottConst_lam_lt_one l
  have ha0 : 0 < -Real.log (ottConst_lam l) := by
    linarith [Real.log_neg hl0 hl1]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -Real.log (ottConst_lam l) := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = ottConst_lam l := ⟨_, rfl⟩
  obtain ⟨r, hr'⟩ : ∃ r : ℝ, r = ((4 * l + 4 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hr : (4 : ℝ) ≤ r := by
    rw [hr']
    push_cast
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  rw [← ha] at ha0
  rw [← hlam] at hl0 hl1
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 64 * r ^ 3 * (r / a + 2) := ⟨_, rfl⟩
  have he1 : |Real.exp (-1)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    norm_num
  have hg : Tendsto (fun m : ℕ ↦ C * ((m : ℝ) ^ 4 * Real.exp (-1) ^ m) +
      4 * C / lam ^ 2 * ((m : ℝ) ^ 4 * lam ^ m)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 he1
    have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (r := lam)
      (by rw [abs_of_pos hl0]; exact hl1)
    simpa using (h1.const_mul C).add (h2.const_mul (4 * C / lam ^ 2))
  refine squeeze_zero' (Eventually.of_forall fun m ↦ ?_) ?_ hg
  · have := ottConst_lam_pos l
    unfold ottConst_eps
    positivity
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = (4 * l + 4) * m := ⟨_, rfl⟩
  rw [← hL]
  have hLr : (L : ℝ) = r * m := by rw [hL, hr']; push_cast; ring
  have hexp : L / 2 / (2 * l + 2) = m := by
    rw [Nat.div_div_eq_div_mul, hL, show (4 * l + 4) * m = 2 * (2 * l + 2) * m by ring,
      Nat.mul_div_cancel_left _ (by positivity)]
  have hKb := ottConst_K_bounds l L
  rw [← ha] at hKb
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ottConst_K l L := ⟨_, rfl⟩
  rw [← hK] at hKb ⊢
  have hKle : (K : ℝ) ≤ (r / a + 2) * m := by
    have h2 : (L : ℝ) / a ≤ r / a * m := by rw [hLr, mul_div_right_comm]
    nlinarith [hKb.2]
  have hlamK : lam ^ K ≤ Real.exp (-1) ^ m := by
    calc lam ^ K ≤ Real.exp (-L) := by rw [hlam, hK]; exact ottConst_lam_pow_K_le l L
      _ ≤ Real.exp (-(m : ℝ)) := by
          rw [Real.exp_le_exp, hLr]
          nlinarith
      _ = Real.exp (-1) ^ m := by rw [← Real.exp_natCast_mul]; ring_nf
  have hP : (3 * (L : ℝ) + 1) ^ 3 ≤ 64 * r ^ 3 * m ^ 3 := by
    have h1 : 3 * (L : ℝ) + 1 ≤ 4 * (r * m) := by nlinarith
    calc (3 * (L : ℝ) + 1) ^ 3 ≤ (4 * (r * m)) ^ 3 := by gcongr
      _ = 64 * r ^ 3 * m ^ 3 := by ring
  have hpow : lam ^ (m - 2) = lam ^ m / lam ^ 2 := by
    rw [pow_sub₀ lam hl0.ne' hm, div_eq_mul_inv]
  unfold ottConst_eps
  rw [hexp, ← hlam, hpow]
  calc (3 * (L : ℝ) + 1) ^ 3 * K * (lam ^ K + 4 * (lam ^ m / lam ^ 2))
      ≤ (64 * r ^ 3 * m ^ 3) * ((r / a + 2) * m) *
          (Real.exp (-1) ^ m + 4 * (lam ^ m / lam ^ 2)) := by gcongr
    _ = C * ((m : ℝ) ^ 4 * Real.exp (-1) ^ m) + 4 * C / lam ^ 2 * ((m : ℝ) ^ 4 * lam ^ m) := by
        rw [hC]
        ring

/-- If `0 < ε` and `12800 ε^{1/375} ≤ e^{-125 · 2731}`, then `L` satisfies the smallness
requirements of `ottConst_scaleOK`. -/
theorem ottConst_scale_of_p_le {l L K : ℕ} (heps : 0 < ottConst_eps l L K)
    (hp : 12800 * ottConst_p l L K ≤ Real.exp (-(125 * 2731))) :
    Real.log 2 ≤ ottConst_c l L K ∧
      2 * Real.exp (-ottConst_cL l L K) * 26 ^ 2 * Real.exp 27 ≤ 1 / 2 := by
  have hp0 : 0 < 12800 * ottConst_p l L K := by
    unfold ottConst_p
    positivity
  have hc : 125 * 2731 ≤ ottConst_c l L K := by
    have h := Real.log_le_log hp0 hp
    rw [Real.log_exp] at h
    unfold ottConst_c
    linarith
  refine ⟨?_, ?_⟩
  · have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    linarith
  · have hx : 2731 - 27 ≤ ottConst_cL l L K - 27 := by
      unfold ottConst_cL
      linarith
    have he := Real.add_one_le_exp (ottConst_cL l L K - 27)
    have hpos := Real.exp_pos (ottConst_cL l L K - 27)
    calc 2 * Real.exp (-ottConst_cL l L K) * 26 ^ 2 * Real.exp 27
        = 1352 / Real.exp (ottConst_cL l L K - 27) := by
          have h1 : Real.exp (-ottConst_cL l L K) * Real.exp 27 *
              Real.exp (ottConst_cL l L K - 27) = 1 := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
            ring_nf
          rw [eq_div_iff hpos.ne']
          linear_combination 1352 * h1
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ hpos]
          linarith

/-- **Existence of the scale.** For every block radius `l` some `L` satisfies
`ottConst_scaleOK l L`: as `L → ∞` (with `K = ottConst_K l L`, which grows linearly in `L`),
`ottConst_eps l L K ≤ (3 L + 1)³ K (e^{-L} + 4 λ^{L / (4 l + 4) - 4}) → 0`, hence
`ottConst_c l L K → +∞`. -/
theorem ottConst_exists_scaleOK (l : ℕ) : ∃ L : ℕ, ottConst_scaleOK l L := by
  have ht : 0 < Real.exp (-(125 * 2731)) / 12800 := by positivity
  have hp : Tendsto (fun m : ℕ ↦ ottConst_p l ((4 * l + 4) * m)
      (ottConst_K l ((4 * l + 4) * m))) atTop (𝓝 0) := by
    have h := (ottConst_eps_tendsto_zero l).rpow_const (p := 1 / 375) (Or.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at h
  obtain ⟨m, hm1, hm⟩ := ((eventually_ge_atTop 1).and (hp.eventually_lt_const ht)).exists
  have hl0 := ottConst_lam_pos l
  have hK : (0 : ℝ) < ottConst_K l ((4 * l + 4) * m) := by
    exact_mod_cast ottConst_K_pos l _
  have heps : 0 < ottConst_eps l ((4 * l + 4) * m) (ottConst_K l ((4 * l + 4) * m)) := by
    unfold ottConst_eps
    positivity
  refine ⟨(4 * l + 4) * m, ?_, ottConst_scale_of_p_le heps ?_⟩
  · nlinarith
  · rw [lt_div_iff₀ (by norm_num)] at hm
    linarith

/-- The scale `L = ottConst_L β` satisfies its requirements. -/
theorem ottConst_scaleOK_L (β : ℝ) : ottConst_scaleOK (ottConst_l β) (ottConst_L β) :=
  Nat.sInf_mem (s := {L : ℕ | ottConst_scaleOK (ottConst_l β) L})
    (ottConst_exists_scaleOK (ottConst_l β))

/-- The radius `ε_z` in the complex coupling is positive. -/
theorem ottConst_epsz_pos (l L K : ℕ) : 0 < ottConst_epsz l L K := by
  unfold ottConst_epsz
  exact div_pos (Real.log_pos (by linarith [Real.exp_pos (-ottConst_aL l L K)])) (by positivity)

end Ising3D
