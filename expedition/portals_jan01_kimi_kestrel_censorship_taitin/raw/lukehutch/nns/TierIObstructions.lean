import NoNakedSingularities.PhysicalScales
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Tier I Obstructions: Standard Quantum Mechanics and General Relativity

Proves four independent physical obstructions to OpenAI Family 390's vacuum naked-singularity
constructions using only standard quantum mechanics and classical general relativity (zero
holographic or speculative quantum-gravity axioms):

1. **Gravitational pair-creation vacuum breakdown (`thm:vacuum_pair_breakdown`)**: Discrete
   self-similar (DSS) echo cascades `R(n) = R₀ e^{-nL}` break strict pure vacuum `T_{μν} = 0`
   at `ƛ_{C,e}` strictly before `ℓ_P` with exact gap `L⁻¹ ln(m_P / m_e)`, cap Paper V's
   emitter curvature profile `|K(ρ)|` under any proper-time floor `ρ ≥ ρ_min > 0`, and bound
   single-particle vacuum decoupling on any Killing-horizon branch (`α_gap > 0`).
2. **Isaacson--Planck wave-packet occupation collapse (`thm:graviton_occupation_breakdown`)**:
   Graviton occupation number `N_occ = κ_GW h^{3γ+1} R² / (64 π² ℓ_P²)` with explicit focusing
   and cell-geometry factor `κ_GW > 0`, geometric-mean floor `h ≥ √(8 π ℓ_P / (√κ_GW R))`,
   global delocalized floor `h^{1+α_S} ≥ 4 π c_S ℓ_P² / R²`, and certified collapse across:
   - `l ≥ 1`, solar mass `R ≤ 10³⁹ ℓ_P`, `κ_GW ≤ 10⁴⁰` (`N_occ < 1`);
   - `l ≥ 1`, Hubble scale `R ≤ 10⁶¹ ℓ_P`, `κ_GW ≤ 1` (`N_occ < 1`);
   - `l ≥ 2`, Hubble scale `R ≤ 10⁶¹ ℓ_P`, `κ_GW ≤ 10¹⁰⁰` (`N_occ < 1`, immune to `O(1)` factors);
   - `l ≥ 3`, Hubble scale `R ≤ 10⁶¹ ℓ_P`: sub-Planckian physical wavelength `h_l R < ℓ_P`;
   - `l ≥ 5`, Hubble scale `R ≤ 10⁶¹ ℓ_P`: global `γ`-free graviton starvation `E_BH(R) / E₁ < 1`.
3. **Margolus--Levitin and pure-scale obstructions to Paper I's embedded Turing machine and
   calendar (`thm:ml_zeno_refutation`)**: Non-collapsed step ceiling `1 + R c T / (π ℓ_P²)`,
   double-log floor on `h`, certified cycle contradiction (`e¹⁶ > ln(10⁶¹)`), pure-scale
   single-plate contradiction (`6 P · 2¹⁰²⁴ > ln(10⁶¹)`), certified single-plate Margolus--Levitin
   contradiction (`2¹⁰²⁴ > 1 + 10¹²² / 3`), exact blackbody Hawking-lifetime operation budget
   `480 (R_s / ℓ_P)⁴` (via FTC integral `∫₀¹ (1 - s)^{1/3} ds = 3/4`), Israel thin-shell mass
   identity, GR time-dilation back-pressure bounds with exact `u → 1⁻` limit `0`, and
   Wigner--Salecker operational floor.
4. **Canonical minimal kugelblitz floor (`thm:kugelblitz_floor`)**: Compton self-utilization
   `u_self(M) = 2 (M / m_P)² ≥ 1` enforces `M ≥ m_P / √2`, `R_s ≥ √2 ℓ_P`, `A_hor ≥ 8 π ℓ_P²`,
   `A_hor / ℓ_P² ≥ 8 π`, and semiclassical Bekenstein--Hawking entropy `S_BH / k_B ≥ 2 π`.
-/

namespace NoNakedSingularities

open PhysConsts Real Filter

section DSSAndVacuumBreakdown

/-- Physical length scale at logarithmic shrinking-chamber time `τ`: `R(τ) = R₀ e^{-τ}`. -/
noncomputable def dssScale (R0 τ : ℝ) : ℝ := R0 * Real.exp (-τ)

/-- Kretschmann scaling under an echo `τ ↦ τ + L` (`E_L^* g_b = e^{-2L} g_b`). -/
theorem dss_kretschmann_scaling (K0 L τ : ℝ) :
    K0 * Real.exp (4 * (τ + L)) = Real.exp (4 * L) * (K0 * Real.exp (4 * τ)) := by
  rw [mul_add, Real.exp_add]
  ring

/-- Exact echo-count threshold where `R₀ e^{-nL}` falls strictly below a cutoff `r_c > 0`. -/
theorem dss_below_cutoff_iff {R0 L rc n : ℝ} (hR0 : 0 < R0) (hL : 0 < L) (hrc : 0 < rc) :
    R0 * Real.exp (-(n * L)) < rc ↔ (1 / L) * Real.log (R0 / rc) < n := by
  have h1 : R0 * Real.exp (-(n * L)) < rc ↔ Real.exp (-(n * L)) < rc / R0 := by
    rw [lt_div_iff₀ hR0, mul_comm]
  rw [h1]
  have h2 : Real.exp (-(n * L)) < rc / R0 ↔ -(n * L) < Real.log (rc / R0) := by
    constructor
    · intro h
      have := Real.log_lt_log (Real.exp_pos _) h
      rwa [Real.log_exp] at this
    · intro h
      have := Real.exp_lt_exp.mpr h
      rwa [Real.exp_log (div_pos hrc hR0)] at this
  rw [h2, Real.log_div (ne_of_gt hrc) (ne_of_gt hR0),
      Real.log_div (ne_of_gt hR0) (ne_of_gt hrc)]
  rw [one_div, inv_mul_lt_iff₀ hL]
  constructor <;> intro h <;> linarith

/-- Pure vacuum (`R ≥ ƛ_{C,e}`) terminates strictly before the Planck scale (`R ≥ ℓ_P`)
whenever `m_e < m_P`, with exact echo gap `(1/L) ln(m_P / m_e)`. -/
theorem pair_echo_cap_before_planck (P : PhysConsts) {R0 L : ℝ}
    (hR0 : 0 < R0) (hL : 0 < L) (hme_lt : P.m_e < P.mP) :
    (1 / L) * Real.log (R0 / P.lP) - (1 / L) * Real.log (R0 / P.lambda_Ce) =
      (1 / L) * Real.log (P.mP / P.m_e) ∧
    0 < (1 / L) * Real.log (P.mP / P.m_e) := by
  have hl : P.lP ≠ 0 := ne_of_gt P.lP_pos
  have hlc : P.lambda_Ce ≠ 0 := ne_of_gt P.lambda_Ce_pos
  have hR0ne : R0 ≠ 0 := ne_of_gt hR0
  have hrat : P.lambda_Ce / P.lP = P.mP / P.m_e := P.compton_planck_ratio
  have heq :
      (1 / L) * Real.log (R0 / P.lP) - (1 / L) * Real.log (R0 / P.lambda_Ce) =
      (1 / L) * Real.log (P.mP / P.m_e) := by
    rw [← mul_sub, ← Real.log_div (ne_of_gt (div_pos hR0 P.lP_pos))
      (ne_of_gt (div_pos hR0 P.lambda_Ce_pos))]
    have hdiv : (R0 / P.lP) / (R0 / P.lambda_Ce) = P.lambda_Ce / P.lP := by
      field_simp [hl, hlc, hR0ne]
    rw [hdiv, hrat]
  refine ⟨heq, ?_⟩
  have hgt1 : 1 < P.mP / P.m_e := (one_lt_div P.me_pos).mpr hme_lt
  exact mul_pos (one_div_pos.mpr hL) (Real.log_pos hgt1)

/-- Along any Paper V emitter profile `|K(ρ)| = K₀ ρ^{-ν}` (`ν > 0`), any proper-time
floor `ρ ≥ ρ_min > 0` caps curvature at `K₀ ρ_min^{-ν}` and refutes unbounded growth. -/
theorem emitter_curvature_bounded {K0 ν ρ_min : ℝ} (hK0 : 0 < K0) (hν : 0 < ν) (hρ : 0 < ρ_min) :
    (∀ ρ, ρ_min ≤ ρ → K0 * ρ ^ (-ν) ≤ K0 * ρ_min ^ (-ν)) ∧
    ¬ (∀ Y : ℝ, ∃ ρ, ρ_min ≤ ρ ∧ Y < K0 * ρ ^ (-ν)) := by
  have hbound : ∀ ρ, ρ_min ≤ ρ → K0 * ρ ^ (-ν) ≤ K0 * ρ_min ^ (-ν) := by
    intro ρ hle
    have hρpos : 0 < ρ := lt_of_lt_of_le hρ hle
    have hpow : ρ_min ^ ν ≤ ρ ^ ν := Real.rpow_le_rpow (le_of_lt hρ) hle (le_of_lt hν)
    have hinv : ρ ^ (-ν) ≤ ρ_min ^ (-ν) := by
      rw [Real.rpow_neg (le_of_lt hρpos), Real.rpow_neg (le_of_lt hρ)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hρ ν) hpow
    exact mul_le_mul_of_nonneg_left hinv (le_of_lt hK0)
  refine ⟨hbound, ?_⟩
  intro hunb
  rcases hunb (K0 * ρ_min ^ (-ν)) with ⟨ρ, hle, hlt⟩
  linarith [hbound ρ hle]

/-- Near-horizon Tolman--Unruh single-particle validity floor `α_gap = ħ κ_hor / (4 π m c³)`
on a Killing-horizon branch of surface gravity `κ_hor > 0`. -/
theorem tolman_unruh_gap_pos (P : PhysConsts) {κ_hor m : ℝ} (hκ : 0 < κ_hor) (hm : 0 < m) :
    let T_Haw := P.hbar * κ_hor / (2 * Real.pi * P.c * P.kB)
    let α_gap := P.kB * T_Haw / (2 * m * P.c ^ 2)
    α_gap = P.hbar * κ_hor / (4 * Real.pi * m * P.c ^ 3) ∧ 0 < α_gap := by
  intro T_Haw α_gap
  have hc : P.c ≠ 0 := ne_of_gt P.c_pos
  have hkB : P.kB ≠ 0 := ne_of_gt P.kB_pos
  have hmne : m ≠ 0 := ne_of_gt hm
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have heq : α_gap = P.hbar * κ_hor / (4 * Real.pi * m * P.c ^ 3) := by
    dsimp [α_gap, T_Haw]
    field_simp [hc, hkB, hmne, hpi]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  positivity [P.hbar_pos, hκ, Real.pi_pos, hm, P.c_pos]

end DSSAndVacuumBreakdown

section IsaacsonWaveOccupation

/-- Isaacson high-frequency gravitational-wave energy density focusing light at radius `R`
with dimensionless focusing and geometry factor `κ_GW > 0` (`κ_GW = 4` for unit focusing
`Ric_{kk} = R⁻²` in a single plane wave): `u_GW = κ_GW c⁴ / (32 π G R²)`. -/
noncomputable def u_GW (P : PhysConsts) (κ_GW R : ℝ) : ℝ :=
  κ_GW * P.c ^ 4 / (32 * Real.pi * P.G * R ^ 2)

/-- Wave-packet energy inside a localized coherence cell of linear size `h^γ R`. -/
noncomputable def E_cell (P : PhysConsts) (κ_GW R h γ : ℝ) : ℝ :=
  u_GW P κ_GW R * (h ^ γ * R) ^ 3

/-- Single-graviton energy at wavelength `λ_phys = h R`: `E₁ = 2 π ħ c / (h R)`. -/
noncomputable def E_one_graviton (P : PhysConsts) (R h : ℝ) : ℝ :=
  2 * Real.pi * P.hbar * P.c / (h * R)

/-- Graviton occupation number per localized coherence cell `(h^γ R)³` with explicit
focusing and cell-geometry prefactor `κ_GW > 0`. -/
theorem graviton_occupation_identity (P : PhysConsts) {κ_GW R h γ : ℝ}
    (hR : 0 < R) (hh : 0 < h) :
    E_cell P κ_GW R h γ / E_one_graviton P R h =
      κ_GW * h ^ (3 * γ + 1) * R ^ 2 / (64 * Real.pi ^ 2 * P.lP ^ 2) := by
  unfold E_cell u_GW E_one_graviton
  rw [P.lP_sq]
  have hG : P.G ≠ 0 := ne_of_gt P.G_pos
  have hc : P.c ≠ 0 := ne_of_gt P.c_pos
  have hbar : P.hbar ≠ 0 := ne_of_gt P.hbar_pos
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hRne : R ≠ 0 := ne_of_gt hR
  have hhne : h ≠ 0 := ne_of_gt hh
  have hpow : (h ^ γ) ^ 3 * h = h ^ (3 * γ + 1) := by
    rw [← Real.rpow_natCast (h ^ γ) 3, ← Real.rpow_mul (le_of_lt hh)]
    have : γ * (3 : ℕ) = 3 * γ := by push_cast; ring
    rw [this, Real.rpow_add hh, Real.rpow_one]
  rw [mul_pow]
  calc
    κ_GW * P.c ^ 4 / (32 * Real.pi * P.G * R ^ 2) * ((h ^ γ) ^ 3 * R ^ 3) /
        (2 * Real.pi * P.hbar * P.c / (h * R))
        = κ_GW * ((h ^ γ) ^ 3 * h) * (P.c ^ 3 * R ^ 2) / (64 * Real.pi ^ 2 * P.hbar * P.G) := by
          field_simp [hG, hc, hbar, hpi, hRne, hhne]; ring
    _ = κ_GW * h ^ (3 * γ + 1) * R ^ 2 / (64 * Real.pi ^ 2 * (P.hbar * P.G / P.c ^ 3)) := by
          rw [hpow]; field_simp [hG, hc, hbar, hpi]

/-- Wavelength-scale coherence cell (`γ = 1`): square factorization and geometric-mean
CKN wavelength floor `N_occ ≥ 1 ↔ h ≥ √(8 π ℓ_P / (√κ_GW R))`. -/
theorem graviton_occupation_gamma1_floor (P : PhysConsts) {κ_GW R h : ℝ}
    (hκ : 0 < κ_GW) (hR : 0 < R) (hh : 0 < h) :
    E_cell P κ_GW R h 1 / E_one_graviton P R h =
      κ_GW * (h ^ 2 * R / (8 * Real.pi * P.lP)) ^ 2 ∧
    (1 ≤ E_cell P κ_GW R h 1 / E_one_graviton P R h ↔
      Real.sqrt (8 * Real.pi * P.lP / (Real.sqrt κ_GW * R)) ≤ h) := by
  have hid := graviton_occupation_identity P (κ_GW := κ_GW) hR hh (γ := 1)
  have hexp : (3 : ℝ) * 1 + 1 = (4 : ℕ) := by norm_num
  rw [hexp, Real.rpow_natCast] at hid
  have hsq : κ_GW * h ^ 4 * R ^ 2 / (64 * Real.pi ^ 2 * P.lP ^ 2) =
      κ_GW * (h ^ 2 * R / (8 * Real.pi * P.lP)) ^ 2 := by
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hl : P.lP ≠ 0 := ne_of_gt P.lP_pos
    field_simp [hpi, hl]; ring
  rw [hid, hsq]
  refine ⟨rfl, ?_⟩
  have hsqκ : (Real.sqrt κ_GW) ^ 2 = κ_GW := Real.sq_sqrt (le_of_lt hκ)
  have hrtκ : 0 < Real.sqrt κ_GW := Real.sqrt_pos.mpr hκ
  have hrew : κ_GW * (h ^ 2 * R / (8 * Real.pi * P.lP)) ^ 2 =
      (Real.sqrt κ_GW * h ^ 2 * R / (8 * Real.pi * P.lP)) ^ 2 := by
    have hmul_div : Real.sqrt κ_GW * h ^ 2 * R / (8 * Real.pi * P.lP) =
        Real.sqrt κ_GW * (h ^ 2 * R / (8 * Real.pi * P.lP)) := by ring
    rw [hmul_div, mul_pow, hsqκ]
  rw [hrew]
  have hposA : 0 ≤ Real.sqrt κ_GW * h ^ 2 * R / (8 * Real.pi * P.lP) := by
    positivity [hrtκ, hh, hR, Real.pi_pos, P.lP_pos]
  have hden : 0 < 8 * Real.pi * P.lP := by positivity [Real.pi_pos, P.lP_pos]
  have h1 : 1 ≤ (Real.sqrt κ_GW * h ^ 2 * R / (8 * Real.pi * P.lP)) ^ 2 ↔
      1 ≤ Real.sqrt κ_GW * h ^ 2 * R / (8 * Real.pi * P.lP) := by
    constructor <;> intro hle <;> nlinarith
  rw [h1, one_le_div hden]
  have hden2 : 0 < Real.sqrt κ_GW * R := mul_pos hrtκ hR
  have h2 : 8 * Real.pi * P.lP ≤ Real.sqrt κ_GW * h ^ 2 * R ↔
      8 * Real.pi * P.lP / (Real.sqrt κ_GW * R) ≤ h ^ 2 := by
    rw [div_le_iff₀ hden2]
    have : h ^ 2 * (Real.sqrt κ_GW * R) = Real.sqrt κ_GW * h ^ 2 * R := by ring
    rw [this]
  rw [h2]
  constructor
  · intro hle
    exact Real.sqrt_le_iff.mpr ⟨le_of_lt hh, hle⟩
  · intro hle
    have hsq2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (by positivity [Real.pi_pos, P.lP_pos, hden2])] at hsq2

/-- Global delocalized (`γ = 0`) graviton-per-tape-bit floor: even spending the entire
black-hole energy ceiling `E_BH(R)` across `S_UTM = c_S h^{-α_S}` independent spectral bits
forces `h^{1 + α_S} ≥ 4 π c_S ℓ_P² / R²`. -/
theorem global_tape_occupation_floor (P : PhysConsts) {R h cS αS : ℝ}
    (hR : 0 < R) (hh : 0 < h) (hcS : 0 < cS) :
    P.E_BH R / E_one_graviton P R h = h * R ^ 2 / (4 * Real.pi * P.lP ^ 2) ∧
    (cS * h ^ (-αS) ≤ P.E_BH R / E_one_graviton P R h ↔
      4 * Real.pi * cS * P.lP ^ 2 / R ^ 2 ≤ h ^ (1 + αS)) := by
  have hratio : P.E_BH R / E_one_graviton P R h = h * R ^ 2 / (4 * Real.pi * P.lP ^ 2) := by
    rw [P.E_BH_in_lP]
    unfold E_one_graviton
    have hc : P.c ≠ 0 := ne_of_gt P.c_pos
    have hbar : P.hbar ≠ 0 := ne_of_gt P.hbar_pos
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hl : P.lP ≠ 0 := ne_of_gt P.lP_pos
    have hRne : R ≠ 0 := ne_of_gt hR
    have hhne : h ≠ 0 := ne_of_gt hh
    field_simp [hc, hbar, hpi, hl, hRne, hhne]
    ring
  refine ⟨hratio, ?_⟩
  rw [hratio]
  have hden1 : 0 < 4 * Real.pi * P.lP ^ 2 := by positivity [Real.pi_pos, P.lP_pos]
  have hden2 : 0 < R ^ 2 := pow_pos hR 2
  have hpow_pos : 0 < h ^ αS := Real.rpow_pos_of_pos hh αS
  have hadd : h ^ (1 + αS) = h * h ^ αS := by
    rw [Real.rpow_add hh, Real.rpow_one]
  rw [Real.rpow_neg (le_of_lt hh), hadd, le_div_iff₀ hden1, div_le_iff₀ hden2]
  constructor
  · intro hle
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hpow_pos)
    have hcancel : cS * (h ^ αS)⁻¹ * (4 * Real.pi * P.lP ^ 2) * h ^ αS =
        4 * Real.pi * cS * P.lP ^ 2 := by
      have hpne : h ^ αS ≠ 0 := ne_of_gt hpow_pos
      field_simp [hpne]
    linarith [hcancel, hmul]
  · intro hle
    have hdiv := mul_le_mul_of_nonneg_right hle (le_of_lt (inv_pos.mpr hpow_pos))
    have hcancel : h * h ^ αS * R ^ 2 * (h ^ αS)⁻¹ = h * R ^ 2 := by
      have hpne : h ^ αS ≠ 0 := ne_of_gt hpow_pos
      field_simp [hpne]
    have hleft : 4 * Real.pi * cS * P.lP ^ 2 * (h ^ αS)⁻¹ =
        cS * (h ^ αS)⁻¹ * (4 * Real.pi * P.lP ^ 2) := by ring
    linarith [hcancel, hleft, hdiv]

/-- Reusable power scaling helper: `10^{3k} < 2^{10k}` for every `k > 0`. -/
private lemma rpow10_3k_lt_rpow2_10k {k : ℝ} (hk : 0 < k) :
    (10 : ℝ) ^ (3 * k) < (2 : ℝ) ^ (10 * k) := by
  have h1 : (10 : ℝ) ^ (3 : ℝ) < (2 : ℝ) ^ (10 : ℝ) := by norm_num
  have h2 : ((10 : ℝ) ^ (3 : ℝ)) ^ k < ((2 : ℝ) ^ (10 : ℝ)) ^ k :=
    Real.rpow_lt_rpow (by positivity) h1 hk
  rwa [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at h2

/-- Certified solar-scale sub-single-graviton collapse for any active year `l ≥ 1`,
`b_Y ≥ 100`, `R ≤ 10³⁹ ℓ_P` (exceeding `R_{s,☉} ≈ 1.83 × 10³⁸ ℓ_P`), and ANY geometry
factor `0 < κ_GW ≤ 10⁴⁰` (40+ orders of magnitude immune to `O(1)` conventions). -/
theorem f390_year1_solar_sub_single_graviton (P : PhysConsts) {κ_GW R : ℝ} {bY l : ℕ}
    (hκ_pos : 0 < κ_GW) (hκ_le : κ_GW ≤ (10 : ℝ) ^ (40 : ℝ))
    (hR_pos : 0 < R) (hR_sun : R ≤ (10 : ℝ) ^ (39 : ℝ) * P.lP)
    (hbY : 100 ≤ bY) (hl : 1 ≤ l) :
    let h_l : ℝ := (2 : ℝ) ^ (-((bY * l : ℕ) : ℝ))
    E_cell P κ_GW R h_l 1 / E_one_graviton P R h_l < 1 := by
  intro h_l
  have hh_pos : 0 < h_l := Real.rpow_pos_of_pos (by norm_num) _
  rw [(graviton_occupation_gamma1_floor P hκ_pos hR_pos hh_pos).1]
  have h100 : (100 : ℝ) ≤ ((bY * l : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith : 100 ≤ bY * l)
  have hh_le : h_l ≤ (2 : ℝ) ^ (-(100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  have hh2_le : h_l ^ 2 ≤ ((2 : ℝ) ^ (200 : ℝ))⁻¹ := by
    have hsq := pow_le_pow_left₀ (le_of_lt hh_pos) hh_le 2
    have heq : ((2 : ℝ) ^ (-(100 : ℝ))) ^ 2 = ((2 : ℝ) ^ (200 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(100 : ℝ))) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show -(100 : ℝ) * (2 : ℕ) = -(200 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]
    exact heq ▸ hsq
  have h60 : (10 : ℝ) ^ (60 : ℝ) < (2 : ℝ) ^ (200 : ℝ) := by
    have h := rpow10_3k_lt_rpow2_10k (k := 20) (by norm_num)
    rw [show (3 : ℝ) * 20 = 60 by norm_num, show (10 : ℝ) * 20 = 200 by norm_num] at h
    exact h
  have hinv_lt : ((2 : ℝ) ^ (200 : ℝ))⁻¹ < ((10 : ℝ) ^ (60 : ℝ))⁻¹ :=
    inv_strictAnti₀ (Real.rpow_pos_of_pos (by norm_num) _) h60
  have hfrac_le : h_l ^ 2 * R / (8 * Real.pi * P.lP) < (10 : ℝ) ^ (-(21 : ℝ)) := by
    have hden_gt : P.lP < 8 * Real.pi * P.lP := by nlinarith [P.lP_pos, Real.pi_gt_three]
    have hnum_lt : h_l ^ 2 * R < ((10 : ℝ) ^ (60 : ℝ))⁻¹ * ((10 : ℝ) ^ (39 : ℝ) * P.lP) := by
      have h1 : h_l ^ 2 * R ≤ ((2 : ℝ) ^ (200 : ℝ))⁻¹ * ((10 : ℝ) ^ (39 : ℝ) * P.lP) :=
        mul_le_mul hh2_le hR_sun (le_of_lt hR_pos)
          (inv_nonneg.mpr (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)))
      have h2 : ((2 : ℝ) ^ (200 : ℝ))⁻¹ * ((10 : ℝ) ^ (39 : ℝ) * P.lP) <
          ((10 : ℝ) ^ (60 : ℝ))⁻¹ * ((10 : ℝ) ^ (39 : ℝ) * P.lP) :=
        mul_lt_mul_of_pos_right hinv_lt
          (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) P.lP_pos)
      exact lt_of_le_of_lt h1 h2
    have hsimp : ((10 : ℝ) ^ (60 : ℝ))⁻¹ * ((10 : ℝ) ^ (39 : ℝ) * P.lP) =
        (10 : ℝ) ^ (-(21 : ℝ)) * P.lP := by
      rw [← mul_assoc, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
      norm_num
    rw [hsimp] at hnum_lt
    rw [div_lt_iff₀ (by positivity [Real.pi_pos, P.lP_pos])]
    have hpos : 0 < (10 : ℝ) ^ (-(21 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    nlinarith [mul_lt_mul_of_pos_left hden_gt hpos]
  have hsq_lt : (h_l ^ 2 * R / (8 * Real.pi * P.lP)) ^ 2 < (10 : ℝ) ^ (-(42 : ℝ)) := by
    have h0 : 0 ≤ h_l ^ 2 * R / (8 * Real.pi * P.lP) := by
      positivity [hh_pos, hR_pos, Real.pi_pos, P.lP_pos]
    have hsq := pow_lt_pow_left₀ hfrac_le h0 (by norm_num : 2 ≠ 0)
    have heq : ((10 : ℝ) ^ (-(21 : ℝ))) ^ 2 = (10 : ℝ) ^ (-(42 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    exact heq ▸ hsq
  have hprod : κ_GW * (h_l ^ 2 * R / (8 * Real.pi * P.lP)) ^ 2 <
      (10 : ℝ) ^ (40 : ℝ) * (10 : ℝ) ^ (-(42 : ℝ)) := by
    calc κ_GW * (h_l ^ 2 * R / (8 * Real.pi * P.lP)) ^ 2
        < κ_GW * (10 : ℝ) ^ (-(42 : ℝ)) := mul_lt_mul_of_pos_left hsq_lt hκ_pos
      _ ≤ (10 : ℝ) ^ (40 : ℝ) * (10 : ℝ) ^ (-(42 : ℝ)) :=
          mul_le_mul_of_nonneg_right hκ_le (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
  have hlt1 : (10 : ℝ) ^ (40 : ℝ) * (10 : ℝ) ^ (-(42 : ℝ)) < 1 := by
    rw [← Real.rpow_add (by norm_num), show (40 : ℝ) + -(42 : ℝ) = -(2 : ℝ) by norm_num]
    norm_num
  exact lt_trans hprod hlt1

/-- Certified Year-1 Hubble sub-single-graviton bound for `κ_GW ≤ 1`, `b_Y ≥ 100`, `l ≥ 1`,
and `R ≤ 10⁶¹ ℓ_P`. (At `l = 1` and `R = R_H`, `N_occ = 0.0443 κ_GW` is `O(1)`-sensitive;
see `f390_year2_hubble_sub_single_graviton` for the `κ_GW ≤ 10¹⁰⁰`-immune Year-2 bound.) -/
theorem f390_year1_hubble_sub_single_graviton (P : PhysConsts) {κ_GW R : ℝ} {bY l : ℕ}
    (hκ_pos : 0 < κ_GW) (hκ_le : κ_GW ≤ 1)
    (hR_pos : 0 < R) (hR_hub : R ≤ (10 : ℝ) ^ (61 : ℝ) * P.lP)
    (hbY : 100 ≤ bY) (hl : 1 ≤ l) :
    let h_l : ℝ := (2 : ℝ) ^ (-((bY * l : ℕ) : ℝ))
    E_cell P κ_GW R h_l 1 / E_one_graviton P R h_l < 1 := by
  intro h_l
  have hh_pos : 0 < h_l := Real.rpow_pos_of_pos (by norm_num) _
  rw [(graviton_occupation_gamma1_floor P hκ_pos hR_pos hh_pos).1]
  have h100 : (100 : ℝ) ≤ ((bY * l : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith : 100 ≤ bY * l)
  have hh_le : h_l ≤ (2 : ℝ) ^ (-(100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  have hh2_le : h_l ^ 2 ≤ ((2 : ℝ) ^ (200 : ℝ))⁻¹ := by
    have hsq := pow_le_pow_left₀ (le_of_lt hh_pos) hh_le 2
    have heq : ((2 : ℝ) ^ (-(100 : ℝ))) ^ 2 = ((2 : ℝ) ^ (200 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show -(100 : ℝ) * (2 : ℕ) = -(200 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]
    exact heq ▸ hsq
  have h60 : (10 : ℝ) ^ (60 : ℝ) < (2 : ℝ) ^ (200 : ℝ) := by
    have h := rpow10_3k_lt_rpow2_10k (k := 20) (by norm_num)
    rw [show (3 : ℝ) * 20 = 60 by norm_num, show (10 : ℝ) * 20 = 200 by norm_num] at h
    exact h
  have h61 : (10 : ℝ) ^ (61 : ℝ) < 24 * (2 : ℝ) ^ (200 : ℝ) := by
    have heq : (10 : ℝ) ^ (61 : ℝ) = (10 : ℝ) ^ (60 : ℝ) * 10 := by
      rw [show (61 : ℝ) = 60 + 1 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
    have h200 : (0 : ℝ) < (2 : ℝ) ^ (200 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hden_gt : 24 * P.lP < 8 * Real.pi * P.lP := by
    nlinarith [P.lP_pos, Real.pi_gt_three]
  have hnum_le : h_l ^ 2 * R ≤ ((2 : ℝ) ^ (200 : ℝ))⁻¹ * ((10 : ℝ) ^ (61 : ℝ) * P.lP) :=
    mul_le_mul hh2_le hR_hub (le_of_lt hR_pos)
      (inv_nonneg.mpr (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)))
  have hstrict : ((2 : ℝ) ^ (200 : ℝ))⁻¹ * (10 : ℝ) ^ (61 : ℝ) < 24 := by
    rw [inv_mul_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
    linarith
  have hmul : ((2 : ℝ) ^ (200 : ℝ))⁻¹ * ((10 : ℝ) ^ (61 : ℝ) * P.lP) < 24 * P.lP := by
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right hstrict P.lP_pos
  have hfrac_lt : h_l ^ 2 * R / (8 * Real.pi * P.lP) < 1 := by
    rw [div_lt_one (by positivity [Real.pi_pos, P.lP_pos])]
    linarith
  have hnonneg : 0 ≤ h_l ^ 2 * R / (8 * Real.pi * P.lP) := by
    positivity [hh_pos, hR_pos, Real.pi_pos, P.lP_pos]
  have hsq_lt : (h_l ^ 2 * R / (8 * Real.pi * P.lP)) ^ 2 < 1 := by nlinarith
  nlinarith [sq_nonneg (h_l ^ 2 * R / (8 * Real.pi * P.lP))]

/-- Certified Year-2+ Hubble sub-single-graviton collapse immune to 100 orders of magnitude of
`O(1)` geometry factors: for `b_Y ≥ 100`, `l ≥ 2`, `R ≤ 10⁶¹ ℓ_P`, and ANY `0 < κ_GW ≤ 10¹⁰⁰`,
the wavelength-scale occupation number satisfies `N_occ < 1`. -/
theorem f390_year2_hubble_sub_single_graviton (P : PhysConsts) {κ_GW R : ℝ} {bY l : ℕ}
    (hκ_pos : 0 < κ_GW) (hκ_le : κ_GW ≤ (10 : ℝ) ^ (100 : ℝ))
    (hR_pos : 0 < R) (hR_hub : R ≤ (10 : ℝ) ^ (61 : ℝ) * P.lP)
    (hbY : 100 ≤ bY) (hl : 2 ≤ l) :
    let h_l : ℝ := (2 : ℝ) ^ (-((bY * l : ℕ) : ℝ))
    E_cell P κ_GW R h_l 1 / E_one_graviton P R h_l < 1 := by
  intro h_l
  have hh_pos : 0 < h_l := Real.rpow_pos_of_pos (by norm_num) _
  rw [(graviton_occupation_gamma1_floor P hκ_pos hR_pos hh_pos).1]
  have h200 : (200 : ℝ) ≤ ((bY * l : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith : 200 ≤ bY * l)
  have hh_le : h_l ≤ (2 : ℝ) ^ (-(200 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  have hh2_le : h_l ^ 2 ≤ ((2 : ℝ) ^ (400 : ℝ))⁻¹ := by
    have hsq := pow_le_pow_left₀ (le_of_lt hh_pos) hh_le 2
    have heq : ((2 : ℝ) ^ (-(200 : ℝ))) ^ 2 = ((2 : ℝ) ^ (400 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show -(200 : ℝ) * (2 : ℕ) = -(400 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]
    exact heq ▸ hsq
  have h120 : (10 : ℝ) ^ (120 : ℝ) < (2 : ℝ) ^ (400 : ℝ) := by
    have h := rpow10_3k_lt_rpow2_10k (k := 40) (by norm_num)
    rw [show (3 : ℝ) * 40 = 120 by norm_num, show (10 : ℝ) * 40 = 400 by norm_num] at h
    exact h
  have hinv_lt : ((2 : ℝ) ^ (400 : ℝ))⁻¹ < ((10 : ℝ) ^ (120 : ℝ))⁻¹ :=
    inv_strictAnti₀ (Real.rpow_pos_of_pos (by norm_num) _) h120
  have hfrac_lt : h_l ^ 2 * R / (8 * Real.pi * P.lP) < (10 : ℝ) ^ (-(59 : ℝ)) := by
    have hden_gt : P.lP < 8 * Real.pi * P.lP := by nlinarith [P.lP_pos, Real.pi_gt_three]
    have hnum_lt : h_l ^ 2 * R < ((10 : ℝ) ^ (120 : ℝ))⁻¹ * ((10 : ℝ) ^ (61 : ℝ) * P.lP) := by
      have h1 : h_l ^ 2 * R ≤ ((2 : ℝ) ^ (400 : ℝ))⁻¹ * ((10 : ℝ) ^ (61 : ℝ) * P.lP) :=
        mul_le_mul hh2_le hR_hub (le_of_lt hR_pos)
          (inv_nonneg.mpr (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)))
      have h2 : ((2 : ℝ) ^ (400 : ℝ))⁻¹ * ((10 : ℝ) ^ (61 : ℝ) * P.lP) <
          ((10 : ℝ) ^ (120 : ℝ))⁻¹ * ((10 : ℝ) ^ (61 : ℝ) * P.lP) :=
        mul_lt_mul_of_pos_right hinv_lt
          (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) P.lP_pos)
      exact lt_of_le_of_lt h1 h2
    have hsimp : ((10 : ℝ) ^ (120 : ℝ))⁻¹ * ((10 : ℝ) ^ (61 : ℝ) * P.lP) =
        (10 : ℝ) ^ (-(59 : ℝ)) * P.lP := by
      rw [← mul_assoc, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
      norm_num
    rw [hsimp] at hnum_lt
    rw [div_lt_iff₀ (by positivity [Real.pi_pos, P.lP_pos])]
    have hpos : 0 < (10 : ℝ) ^ (-(59 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    nlinarith [mul_lt_mul_of_pos_left hden_gt hpos]
  have hsq_lt : (h_l ^ 2 * R / (8 * Real.pi * P.lP)) ^ 2 < (10 : ℝ) ^ (-(118 : ℝ)) := by
    have h0 : 0 ≤ h_l ^ 2 * R / (8 * Real.pi * P.lP) := by
      positivity [hh_pos, hR_pos, Real.pi_pos, P.lP_pos]
    have hsq := pow_lt_pow_left₀ hfrac_lt h0 (by norm_num : 2 ≠ 0)
    have heq : ((10 : ℝ) ^ (-(59 : ℝ))) ^ 2 = (10 : ℝ) ^ (-(118 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    exact heq ▸ hsq
  have hprod : κ_GW * (h_l ^ 2 * R / (8 * Real.pi * P.lP)) ^ 2 <
      (10 : ℝ) ^ (100 : ℝ) * (10 : ℝ) ^ (-(118 : ℝ)) := by
    calc κ_GW * (h_l ^ 2 * R / (8 * Real.pi * P.lP)) ^ 2
        < κ_GW * (10 : ℝ) ^ (-(118 : ℝ)) := mul_lt_mul_of_pos_left hsq_lt hκ_pos
      _ ≤ (10 : ℝ) ^ (100 : ℝ) * (10 : ℝ) ^ (-(118 : ℝ)) :=
          mul_le_mul_of_nonneg_right hκ_le (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
  have hlt1 : (10 : ℝ) ^ (100 : ℝ) * (10 : ℝ) ^ (-(118 : ℝ)) < 1 := by
    rw [← Real.rpow_add (by norm_num), show (100 : ℝ) + -(118 : ℝ) = -(18 : ℝ) by norm_num]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  exact lt_trans hprod hlt1

/-- Certified Year-3+ sub-Planckian physical wavelength even at the Hubble radius:
for `b_Y ≥ 100`, `l ≥ 3`, and `R ≤ 10⁶¹ ℓ_P`, `λ_phys = h_l R < ℓ_P` (eliminating wave
propagation independently of `κ_GW` and localization exponent `γ`). -/
theorem f390_year3_hubble_sub_planck_wavelength (P : PhysConsts) {R : ℝ} {bY l : ℕ}
    (hR_pos : 0 < R) (hR_hub : R ≤ (10 : ℝ) ^ (61 : ℝ) * P.lP)
    (hbY : 100 ≤ bY) (hl : 3 ≤ l) :
    let h_l : ℝ := (2 : ℝ) ^ (-((bY * l : ℕ) : ℝ))
    h_l * R < P.lP := by
  intro h_l
  have h300 : (300 : ℝ) ≤ ((bY * l : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith : 300 ≤ bY * l)
  have hh_le : h_l ≤ ((2 : ℝ) ^ (300 : ℝ))⁻¹ := by
    dsimp [h_l]
    rw [← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  have h90 : (10 : ℝ) ^ (90 : ℝ) < (2 : ℝ) ^ (300 : ℝ) := by
    have h := rpow10_3k_lt_rpow2_10k (k := 30) (by norm_num)
    rw [show (3 : ℝ) * 30 = 90 by norm_num, show (10 : ℝ) * 30 = 300 by norm_num] at h
    exact h
  have h61 : (10 : ℝ) ^ (61 : ℝ) < (2 : ℝ) ^ (300 : ℝ) :=
    lt_trans (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)) h90
  have hprod_le : h_l * R ≤ ((2 : ℝ) ^ (300 : ℝ))⁻¹ * ((10 : ℝ) ^ (61 : ℝ) * P.lP) :=
    mul_le_mul hh_le hR_hub (le_of_lt hR_pos)
      (inv_nonneg.mpr (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)))
  have hlt1 : ((2 : ℝ) ^ (300 : ℝ))⁻¹ * (10 : ℝ) ^ (61 : ℝ) < 1 := by
    rw [inv_mul_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), mul_one]
    exact h61
  have hmul : ((2 : ℝ) ^ (300 : ℝ))⁻¹ * ((10 : ℝ) ^ (61 : ℝ) * P.lP) < P.lP := by
    rw [← mul_assoc]
    have h2 := mul_lt_mul_of_pos_right hlt1 P.lP_pos
    rwa [one_mul] at h2
  exact lt_of_le_of_lt hprod_le hmul

/-- Certified Year-5+ global `γ`-free graviton starvation at the Hubble radius: for `b_Y ≥ 100`,
`l ≥ 5`, and `R ≤ 10⁶¹ ℓ_P`, even the entire black-hole energy `E_BH(R)` supplies strictly fewer
than one graviton (`E_BH(R) / E₁(R, h_l) < 1`), independent of localization `γ` or `κ_GW`. -/
theorem f390_year5_hubble_global_sub_single_graviton (P : PhysConsts) {R : ℝ} {bY l : ℕ}
    (hR_pos : 0 < R) (hR_hub : R ≤ (10 : ℝ) ^ (61 : ℝ) * P.lP)
    (hbY : 100 ≤ bY) (hl : 5 ≤ l) :
    let h_l : ℝ := (2 : ℝ) ^ (-((bY * l : ℕ) : ℝ))
    P.E_BH R / E_one_graviton P R h_l < 1 := by
  intro h_l
  have hh_pos : 0 < h_l := Real.rpow_pos_of_pos (by norm_num) _
  rw [(global_tape_occupation_floor P hR_pos hh_pos (cS := 1) (αS := 1) (by norm_num)).1]
  have h500 : (500 : ℝ) ≤ ((bY * l : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith : 500 ≤ bY * l)
  have hh_le : h_l ≤ ((2 : ℝ) ^ (500 : ℝ))⁻¹ := by
    dsimp [h_l]
    rw [← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  have hR2_le : R ^ 2 ≤ (10 : ℝ) ^ (122 : ℝ) * P.lP ^ 2 := by
    have hsq := pow_le_pow_left₀ (le_of_lt hR_pos) hR_hub 2
    rw [mul_pow, ← Real.rpow_natCast ((10 : ℝ) ^ (61 : ℝ)) 2,
        ← Real.rpow_mul (by norm_num)] at hsq
    rw [show (61 : ℝ) * (2 : ℕ) = 122 by norm_num] at hsq
    exact hsq
  have h150 : (10 : ℝ) ^ (150 : ℝ) < (2 : ℝ) ^ (500 : ℝ) := by
    have h := rpow10_3k_lt_rpow2_10k (k := 50) (by norm_num)
    rw [show (3 : ℝ) * 50 = 150 by norm_num, show (10 : ℝ) * 50 = 500 by norm_num] at h
    exact h
  have h122 : (10 : ℝ) ^ (122 : ℝ) < (2 : ℝ) ^ (500 : ℝ) :=
    lt_trans (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)) h150
  have hnum_le : h_l * R ^ 2 ≤ ((2 : ℝ) ^ (500 : ℝ))⁻¹ * ((10 : ℝ) ^ (122 : ℝ) * P.lP ^ 2) :=
    mul_le_mul hh_le hR2_le (sq_nonneg R)
      (inv_nonneg.mpr (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)))
  have hlt1 : ((2 : ℝ) ^ (500 : ℝ))⁻¹ * (10 : ℝ) ^ (122 : ℝ) < 1 := by
    rw [inv_mul_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), mul_one]
    exact h122
  have hden_gt : P.lP ^ 2 < 4 * Real.pi * P.lP ^ 2 := by
    nlinarith [pow_pos P.lP_pos 2, Real.pi_gt_three]
  have hnum_lt : h_l * R ^ 2 < 4 * Real.pi * P.lP ^ 2 := by
    have h1 : ((2 : ℝ) ^ (500 : ℝ))⁻¹ * ((10 : ℝ) ^ (122 : ℝ) * P.lP ^ 2) < P.lP ^ 2 := by
      rw [← mul_assoc]
      have h2 := mul_lt_mul_of_pos_right hlt1 (pow_pos P.lP_pos 2)
      rwa [one_mul] at h2
    linarith
  exact (div_lt_one (by positivity [Real.pi_pos, P.lP_pos])).mpr hnum_lt

end IsaacsonWaveOccupation

section MargolusLevitinAndZeno

/-- Non-collapsed Margolus--Levitin step ceiling `1 + 2ET/(πħ) < 1 + R c T / (π ℓ_P²)`. -/
theorem ml_step_ceiling (P : PhysConsts) {E R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hnc : E < P.E_BH R) :
    1 + 2 * E * T / (Real.pi * P.hbar) < 1 + R * P.c * T / (Real.pi * P.lP ^ 2) := by
  have h1 : 2 * E * T / (Real.pi * P.hbar) = (2 * E / (Real.pi * P.hbar)) * T := by ring
  rw [h1, P.ml_rate_in_Phi_vac E R (ne_of_gt hR)]
  have hu : P.compactness E R < 1 := (P.compactness_lt_one_iff hR).mpr hnc
  have hrate_pos : 0 < P.c ^ 2 * R / (Real.pi * P.Phi_vac) := by
    positivity [P.c_pos, hR, Real.pi_pos, P.Phi_vac_pos]
  have hlt : P.compactness E R * (P.c ^ 2 * R / (Real.pi * P.Phi_vac)) * T <
      1 * (P.c ^ 2 * R / (Real.pi * P.Phi_vac)) * T :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hu hrate_pos) hT
  have heq : 1 * (P.c ^ 2 * R / (Real.pi * P.Phi_vac)) * T =
      R * P.c * T / (Real.pi * P.lP ^ 2) := by
    rw [one_mul, ← mul_div_right_comm, P.hubble_ceiling_eq]
  rw [← heq]
  linarith [hlt]

/-- Double-logarithmic wavelength floor enforced by Margolus--Levitin on any exponential step
cost `exp(h^{-α_T}) ≤ 1 + R c T / (π ℓ_P²)` (`T > 0`). -/
theorem ml_double_log_wavelength_floor (P : PhysConsts) {R T h αT : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hh : 0 < h) (hα : 0 < αT)
    (hstep : Real.exp (h ^ (-αT)) ≤ 1 + R * P.c * T / (Real.pi * P.lP ^ 2)) :
    h ^ (-αT) ≤ Real.log (1 + R * P.c * T / (Real.pi * P.lP ^ 2)) ∧
    (Real.log (1 + R * P.c * T / (Real.pi * P.lP ^ 2))) ^ (-(1 / αT)) ≤ h := by
  have hpos_term : 0 < R * P.c * T / (Real.pi * P.lP ^ 2) := by
    positivity [hR, P.c_pos, hT, Real.pi_pos, P.lP_pos]
  have hlog : 0 < Real.log (1 + R * P.c * T / (Real.pi * P.lP ^ 2)) :=
    Real.log_pos (by linarith)
  have hlog_le : h ^ (-αT) ≤ Real.log (1 + R * P.c * T / (Real.pi * P.lP ^ 2)) := by
    have := Real.log_le_log (Real.exp_pos _) hstep
    rwa [Real.log_exp] at this
  refine ⟨hlog_le, ?_⟩
  have hpow_pos : 0 < h ^ (-αT) := Real.rpow_pos_of_pos hh (-αT)
  have hinv_pos : 0 < 1 / αT := one_div_pos.mpr hα
  have h1 := Real.rpow_le_rpow (le_of_lt hpow_pos) hlog_le (le_of_lt hinv_pos)
  have h2 : (h ^ (-αT)) ^ (1 / αT) = h⁻¹ := by
    rw [← Real.rpow_mul (le_of_lt hh)]
    have hαne : αT ≠ 0 := ne_of_gt hα
    have hexp : -αT * (1 / αT) = -1 := by field_simp [hαne]
    rw [hexp, Real.rpow_neg_one]
  rw [h2] at h1
  rw [Real.rpow_neg (le_of_lt hlog)]
  have := inv_anti₀ (inv_pos.mpr hh) h1
  rwa [inv_inv] at this

/-- Helper bound `ln(10⁶¹) < 141`. -/
private lemma log_rpow10_61_lt_141 : Real.log ((10 : ℝ) ^ (61 : ℝ)) < 141 := by
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 10)]
  have hlog10_lt : Real.log 10 < (231 : ℝ) / 100 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (231 : ℝ) / 100) 8
    simp [Finset.sum_range_succ, Nat.factorial] at h
    norm_num at h
    linarith
  linarith

/-- Certified active-year cycle-count scale contradiction (Paper I Prop. 5.1(2) & Sec. Va2):
for any active year `l ≥ 1`, `b_Y ≥ 100`, and integer echo period `P_echo ≥ 1`, the year spans
at least `P_echo * exp(h_l^{-0.04}) ≥ exp 16` e-folds, exceeding `ln(10⁶¹) < 141`. -/
theorem f390_year1_cycles_exceed_hubble_efolds {bY l P_echo : ℕ}
    (hbY : 100 ≤ bY) (hl : 1 ≤ l) (hP : 1 ≤ P_echo) :
    let h_l : ℝ := (2 : ℝ) ^ (-((bY * l : ℕ) : ℝ))
    Real.log ((10 : ℝ) ^ (61 : ℝ)) < (P_echo : ℝ) * Real.exp (h_l ^ (-(1 / 25 : ℝ))) := by
  intro h_l
  have h100 : (100 : ℝ) ≤ ((bY * l : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith : 100 ≤ bY * l)
  have h16_le : (16 : ℝ) ≤ h_l ^ (-(1 / 25 : ℝ)) := by
    dsimp [h_l]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (4 : ℝ) ≤ -((bY * l : ℕ) : ℝ) * -(1 / 25 : ℝ) := by linarith
    have h4 : (2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (-((bY * l : ℕ) : ℝ) * -(1 / 25 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    have h24 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
    linarith
  have hP1 : (1 : ℝ) ≤ (P_echo : ℝ) := by exact_mod_cast hP
  have hexp_mono : Real.exp 16 ≤ Real.exp (h_l ^ (-(1 / 25 : ℝ))) :=
    Real.exp_le_exp.mpr h16_le
  have hgt : (141 : ℝ) < Real.exp 16 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 16) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    norm_num at h
    linarith
  have hprod : Real.exp (h_l ^ (-(1 / 25 : ℝ))) ≤ (P_echo : ℝ) * Real.exp (h_l ^ (-(1 / 25 : ℝ))) := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hP1 (le_of_lt (Real.exp_pos (h_l ^ (-(1 / 25 : ℝ)))))
  exact lt_of_lt_of_le (lt_trans log_rpow10_61_lt_141 hgt) (le_trans hexp_mono hprod)

/-- Exact power comparison `1 + 10¹²² / 3 < 2¹⁰²⁴` via real powers (zero large-literal expansion). -/
private lemma hubble_ml_lt_rpow2_1024 :
    1 + (10 : ℝ) ^ (122 : ℝ) / 3 < (2 : ℝ) ^ (1024 : ℝ) := by
  have h123 : (10 : ℝ) ^ (123 : ℝ) < (2 : ℝ) ^ (410 : ℝ) := by
    have h := rpow10_3k_lt_rpow2_10k (k := 41) (by norm_num)
    rw [show (3 : ℝ) * 41 = 123 by norm_num, show (10 : ℝ) * 41 = 410 by norm_num] at h
    exact h
  have h410 : (2 : ℝ) ^ (410 : ℝ) ≤ (2 : ℝ) ^ (1024 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h122 : (10 : ℝ) ^ (123 : ℝ) = (10 : ℝ) ^ (122 : ℝ) * 10 := by
    rw [show (123 : ℝ) = 122 + 1 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have h1_le : (1 : ℝ) ≤ (10 : ℝ) ^ (122 : ℝ) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  have hlt1 : 1 + (10 : ℝ) ^ (122 : ℝ) / 3 < (10 : ℝ) ^ (122 : ℝ) * 10 := by linarith
  have hlt2 : 1 + (10 : ℝ) ^ (122 : ℝ) / 3 < (10 : ℝ) ^ (123 : ℝ) := h122.symm ▸ hlt1
  exact lt_of_lt_of_le (lt_trans hlt2 h123) h410

/-- Certified pure-scale single-plate contradiction (Paper I Sec. Vb2.1--Vb2.2): even without
invoking Margolus--Levitin, a single ordinary plate of `M_l = 2^{h_l^{-1/10}}` macros (each
spanning `T_l ≥ 6 P_echo` cycles) shrinks the chamber by `Δτ_plate ≥ 6 P_echo · 2¹⁰²⁴`,
exceeding `ln(10⁶¹) < 141` by over 307 orders of magnitude. -/
theorem f390_plate_efolds_exceed_hubble {bY l P_echo : ℕ}
    (hbY : 100 ≤ bY) (hl : 1 ≤ l) (hP : 1 ≤ P_echo) :
    let h_l : ℝ := (2 : ℝ) ^ (-((bY * l : ℕ) : ℝ))
    Real.log ((10 : ℝ) ^ (61 : ℝ)) < 6 * (P_echo : ℝ) * (2 : ℝ) ^ (h_l ^ (-(1 / 10 : ℝ))) := by
  intro h_l
  have h100 : (100 : ℝ) ≤ ((bY * l : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith : 100 ≤ bY * l)
  have h1024_le : (1024 : ℝ) ≤ h_l ^ (-(1 / 10 : ℝ)) := by
    dsimp [h_l]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (10 : ℝ) ≤ -((bY * l : ℕ) : ℝ) * -(1 / 10 : ℝ) := by linarith
    have h10 : (2 : ℝ) ^ (10 : ℝ) ≤ (2 : ℝ) ^ (-((bY * l : ℕ) : ℝ) * -(1 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    have h210 : (2 : ℝ) ^ (10 : ℝ) = 1024 := by norm_num
    linarith
  have hpow_mono : (2 : ℝ) ^ (1024 : ℝ) ≤ (2 : ℝ) ^ (h_l ^ (-(1 / 10 : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1024_le
  have h141_lt : (141 : ℝ) < (2 : ℝ) ^ (1024 : ℝ) := by
    have h10_122 : (141 : ℝ) < 1 + (10 : ℝ) ^ (122 : ℝ) / 3 := by
      have h3 : (10 : ℝ) ^ (3 : ℝ) ≤ (10 : ℝ) ^ (122 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h1000 : (10 : ℝ) ^ (3 : ℝ) = 1000 := by norm_num
      linarith
    exact lt_trans h10_122 hubble_ml_lt_rpow2_1024
  have hP1 : (1 : ℝ) ≤ (P_echo : ℝ) := by exact_mod_cast hP
  have h6P : (1 : ℝ) ≤ 6 * (P_echo : ℝ) := by linarith
  have hpow_pos : 0 < (2 : ℝ) ^ (h_l ^ (-(1 / 10 : ℝ))) := by positivity
  have hmul : (2 : ℝ) ^ (h_l ^ (-(1 / 10 : ℝ))) ≤
      6 * (P_echo : ℝ) * (2 : ℝ) ^ (h_l ^ (-(1 / 10 : ℝ))) := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right h6P (le_of_lt hpow_pos)
  exact lt_of_lt_of_le (lt_trans log_rpow10_61_lt_141 h141_lt) (le_trans hpow_mono hmul)

/-- Certified single-plate Margolus--Levitin contradiction (Paper I Sec. Vb2.2 & Sec. Vh2.3):
for `b_Y ≥ 100` and any active year `l ≥ 1`, a single plate executes `M_l = 2^{h_l^{-1/10}} ≥ 2¹⁰²⁴`
macro ticks (each flipping site 0 of the carry-ripple counter in Sec. Vh2.3), exceeding the
Margolus--Levitin step budget of the entire Hubble spacetime (`R, c T ≤ 10⁶¹ ℓ_P`). -/
theorem f390_year1_plate_macros_exceed_hubble_ml (P : PhysConsts) {R T : ℝ} {bY l : ℕ}
    (hR_hub : R ≤ (10 : ℝ) ^ (61 : ℝ) * P.lP)
    (hT_nonneg : 0 ≤ T) (hT_hub : P.c * T ≤ (10 : ℝ) ^ (61 : ℝ) * P.lP)
    (hbY : 100 ≤ bY) (hl : 1 ≤ l) :
    let h_l : ℝ := (2 : ℝ) ^ (-((bY * l : ℕ) : ℝ))
    1 + R * P.c * T / (Real.pi * P.lP ^ 2) < (2 : ℝ) ^ (h_l ^ (-(1 / 10 : ℝ))) := by
  intro h_l
  have h100 : (100 : ℝ) ≤ ((bY * l : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith : 100 ≤ bY * l)
  have h1024_le : (1024 : ℝ) ≤ h_l ^ (-(1 / 10 : ℝ)) := by
    dsimp [h_l]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (10 : ℝ) ≤ -((bY * l : ℕ) : ℝ) * -(1 / 10 : ℝ) := by linarith
    have h10 : (2 : ℝ) ^ (10 : ℝ) ≤ (2 : ℝ) ^ (-((bY * l : ℕ) : ℝ) * -(1 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    have h210 : (2 : ℝ) ^ (10 : ℝ) = 1024 := by norm_num
    linarith
  have hpow_mono : (2 : ℝ) ^ (1024 : ℝ) ≤ (2 : ℝ) ^ (h_l ^ (-(1 / 10 : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1024_le
  have hnum : R * (P.c * T) ≤ (10 : ℝ) ^ (122 : ℝ) * P.lP ^ 2 := by
    have hmul := mul_le_mul hR_hub hT_hub (mul_nonneg (le_of_lt P.c_pos) hT_nonneg)
      (mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) (le_of_lt P.lP_pos))
    have h61_2 : (10 : ℝ) ^ (61 : ℝ) * (10 : ℝ) ^ (61 : ℝ) = (10 : ℝ) ^ (122 : ℝ) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
      norm_num
    have heq : (10 : ℝ) ^ (61 : ℝ) * P.lP * ((10 : ℝ) ^ (61 : ℝ) * P.lP) =
        (10 : ℝ) ^ (122 : ℝ) * P.lP ^ 2 := by
      calc (10 : ℝ) ^ (61 : ℝ) * P.lP * ((10 : ℝ) ^ (61 : ℝ) * P.lP)
          = ((10 : ℝ) ^ (61 : ℝ) * (10 : ℝ) ^ (61 : ℝ)) * P.lP ^ 2 := by ring
        _ = (10 : ℝ) ^ (122 : ℝ) * P.lP ^ 2 := by rw [h61_2]
    linarith
  have hden : 3 * P.lP ^ 2 < Real.pi * P.lP ^ 2 :=
    mul_lt_mul_of_pos_right Real.pi_gt_three (pow_pos P.lP_pos 2)
  have hfrac : R * P.c * T / (Real.pi * P.lP ^ 2) ≤ (10 : ℝ) ^ (122 : ℝ) / 3 := by
    have h1 : R * P.c * T = R * (P.c * T) := by ring
    rw [h1]
    have hle1 : R * (P.c * T) / (Real.pi * P.lP ^ 2) ≤
        ((10 : ℝ) ^ (122 : ℝ) * P.lP ^ 2) / (3 * P.lP ^ 2) := by
      calc
        R * (P.c * T) / (Real.pi * P.lP ^ 2)
            ≤ ((10 : ℝ) ^ (122 : ℝ) * P.lP ^ 2) / (Real.pi * P.lP ^ 2) :=
              div_le_div_of_nonneg_right hnum (by positivity [Real.pi_pos, P.lP_pos])
        _ ≤ ((10 : ℝ) ^ (122 : ℝ) * P.lP ^ 2) / (3 * P.lP ^ 2) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) (sq_nonneg P.lP))
                (by positivity [P.lP_pos]) (le_of_lt hden)
    have hcancel : ((10 : ℝ) ^ (122 : ℝ) * P.lP ^ 2) / (3 * P.lP ^ 2) =
        (10 : ℝ) ^ (122 : ℝ) / 3 := by
      have hl2 : P.lP ^ 2 ≠ 0 := ne_of_gt (pow_pos P.lP_pos 2)
      exact mul_div_mul_right ((10 : ℝ) ^ (122 : ℝ)) 3 hl2
    linarith
  have h1 : 1 + R * P.c * T / (Real.pi * P.lP ^ 2) ≤ 1 + (10 : ℝ) ^ (122 : ℝ) / 3 := by
    linarith [hfrac]
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le hubble_ml_lt_rpow2_1024 hpow_mono)

/-- Exact evaporation mass-loss integral `∫₀¹ (1 - s)^{1/3} ds = 3/4` via the Fundamental
Theorem of Calculus, yielding the 2-polarization unit-greybody blackbody Hawking-lifetime
operation budget `480 (R_s / ℓ_P)⁴`. -/
theorem hawking_ml_budget_identity (P : PhysConsts) {Rs : ℝ} (hRs : 0 < Rs) :
    (∫ s in (0 : ℝ)..1, (1 - s) ^ ((1 : ℝ) / 3)) = 3 / 4 ∧
    (3 / 4 : ℝ) * (P.c ^ 2 * Rs / (Real.pi * P.Phi_vac)) *
      (640 * Real.pi * Rs ^ 3 / (P.c * P.lP ^ 2)) = 480 * (Rs / P.lP) ^ 4 := by
  have hint : (∫ s in (0 : ℝ)..1, (1 - s) ^ ((1 : ℝ) / 3)) = 3 / 4 := by
    let F : ℝ → ℝ := fun s => -(3 / 4 : ℝ) * (1 - s) ^ ((4 : ℝ) / 3)
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - s) ^ ((1 : ℝ) / 3)) s := by
      intro s _
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ ((4 : ℝ) / 3))
          (((4 : ℝ) / 3) * (1 - s) ^ (((4 : ℝ) / 3) - 1) * (-1)) s := by
        have hp : (1 : ℝ) ≤ (4 : ℝ) / 3 := by norm_num
        exact (Real.hasDerivAt_rpow_const (x := 1 - s) (p := (4 : ℝ) / 3) (Or.inr hp)).comp s h1
      have h3 := h2.const_mul (-(3 / 4 : ℝ))
      convert h3 using 1
      have hexp : (4 : ℝ) / 3 - 1 = 1 / 3 := by norm_num
      rw [hexp]
      ring
    have hcont : ContinuousOn (fun s : ℝ => (1 - s) ^ ((1 : ℝ) / 3)) (Set.uIcc 0 1) := by
      refine Continuous.continuousOn ?_
      exact (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by norm_num))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp [F]
    norm_num
  refine ⟨hint, ?_⟩
  unfold Phi_vac
  have hc : P.c ≠ 0 := ne_of_gt P.c_pos
  have hl : P.lP ≠ 0 := ne_of_gt P.lP_pos
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hRne : Rs ≠ 0 := ne_of_gt hRs
  field_simp [hc, hl, hpi, hRne]
  ring

/-- Israel thin-shell proper-mass derivation: from `M_ADM = M_prop - G M_prop² / (2 c² R)`
(`0 < G M_prop / (c² R) < 1`), compactness `u = R_s(M_ADM) / R` satisfies
`1 - G M_prop / (c² R) = √(1 - u)`, hence redshifted shell rate `α (2 M_prop c² / (π ħ))`
equals `2 √(1 - u) (1 - √(1 - u)) (c² R / (π Φ_vac))`. -/
theorem israel_thin_shell_rate_derivation (P : PhysConsts) {R M_prop : ℝ}
    (hR : 0 < R) (hsub : P.G * M_prop / (P.c ^ 2 * R) < 1) :
    let M_adm := M_prop - P.G * M_prop ^ 2 / (2 * P.c ^ 2 * R)
    let u := P.R_s M_adm / R
    let α := Real.sqrt (1 - u)
    α = 1 - P.G * M_prop / (P.c ^ 2 * R) ∧
    α * (2 * (M_prop * P.c ^ 2) / (Real.pi * P.hbar)) =
      2 * α * (1 - α) * (P.c ^ 2 * R / (Real.pi * P.Phi_vac)) := by
  intro M_adm u α
  have hG : P.G ≠ 0 := ne_of_gt P.G_pos
  have hc : P.c ≠ 0 := ne_of_gt P.c_pos
  have hRne : R ≠ 0 := ne_of_gt hR
  have hbar : P.hbar ≠ 0 := ne_of_gt P.hbar_pos
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have h1mu : 1 - u = (1 - P.G * M_prop / (P.c ^ 2 * R)) ^ 2 := by
    dsimp [u, M_adm]
    unfold R_s
    field_simp [hG, hc, hRne]
    ring
  have hα_eq : α = 1 - P.G * M_prop / (P.c ^ 2 * R) := by
    dsimp [α]
    rw [h1mu]
    exact Real.sqrt_sq (by linarith)
  refine ⟨hα_eq, ?_⟩
  rw [P.Phi_vac_eq, hα_eq]
  field_simp [hG, hc, hRne, hbar, hpi]
  ring

/-- GR gravitational time-dilation back-pressure ceilings for the Israel thin shell and
surface test clock: strictly below the ADM rate `u` on `(0, 1)`, capped at `1/2` and
`2/(3√3)` respectively, and tending to `0` as `u → 1⁻`. -/
theorem gr_backpressure_ceilings {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    let α := Real.sqrt (1 - u)
    2 * α * (1 - α) ≤ 1 / 2 ∧
    2 * α * (1 - α) < u ∧
    u * α ≤ 2 / (3 * Real.sqrt 3) ∧
    u * α < u := by
  intro α
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hα_sq : α ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have hα_lt1 : α < 1 := by
    have : α ^ 2 < 1 ^ 2 := by linarith
    nlinarith
  have hshell_cap : 2 * α * (1 - α) ≤ 1 / 2 := by
    nlinarith [sq_nonneg (2 * α - 1)]
  have hshell_lt : 2 * α * (1 - α) < u := by
    have hu_eq : u = 1 - α ^ 2 := by linarith
    rw [hu_eq]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hα_lt1)]
  have htest_cap : u * α ≤ 2 / (3 * Real.sqrt 3) := by
    have hnonneg : 0 ≤ u * α := mul_nonneg (le_of_lt hu0) (le_of_lt hα_pos)
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpoly : (u * α) ^ 2 ≤ 4 / 27 := by
      have : (u * α) ^ 2 = u ^ 2 * (1 - u) := by rw [mul_pow, hα_sq]
      rw [this]
      nlinarith [sq_nonneg (3 * u - 2),
        mul_nonneg (sq_nonneg (3 * u - 2)) (by linarith : 0 ≤ 3 * u + 1)]
    have hrhs_sq : (2 / (3 * Real.sqrt 3)) ^ 2 = 4 / 27 := by
      rw [div_pow, mul_pow, hsq3]; norm_num
    have hrhs_pos : 0 ≤ 2 / (3 * Real.sqrt 3) := by positivity
    nlinarith
  have htest_lt : u * α < u := by nlinarith
  exact ⟨hshell_cap, hshell_lt, htest_cap, htest_lt⟩

/-- Exact horizon-throttling limits: both coordinate rate factors vanish as `u → 1⁻`. -/
theorem gr_backpressure_horizon_limits :
    Tendsto (fun u : ℝ => 2 * Real.sqrt (1 - u) * (1 - Real.sqrt (1 - u)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) ∧
    Tendsto (fun u : ℝ => u * Real.sqrt (1 - u))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hcont1 : Continuous (fun u : ℝ => 2 * Real.sqrt (1 - u) * (1 - Real.sqrt (1 - u))) := by
    fun_prop
  have hcont2 : Continuous (fun u : ℝ => u * Real.sqrt (1 - u)) := by
    fun_prop
  have h1 : Tendsto (fun u : ℝ => 2 * Real.sqrt (1 - u) * (1 - Real.sqrt (1 - u)))
      (nhds 1) (nhds 0) := by
    simpa using hcont1.tendsto (1 : ℝ)
  have h2 : Tendsto (fun u : ℝ => u * Real.sqrt (1 - u)) (nhds 1) (nhds 0) := by
    simpa using hcont2.tendsto (1 : ℝ)
  exact ⟨h1.mono_left nhdsWithin_le_nhds, h2.mono_left nhdsWithin_le_nhds⟩

/-- Wigner--Salecker operational measurement floor: eliminating probe mass `m > 0` between
quantum packet spreading `δR² ≥ 2 ħ R / (m c)` and non-collapse readout `δR > 2 G m / c²`
enforces `δR³ > 4 ℓ_P² R`. -/
theorem wigner_salecker_floor (P : PhysConsts) {R m δR : ℝ}
    (hR : 0 < R) (hm : 0 < m) (hδ : 0 < δR)
    (hQM : 2 * P.hbar * R / (m * P.c) ≤ δR ^ 2)
    (hGR : 2 * P.G * m / P.c ^ 2 < δR) :
    4 * P.lP ^ 2 * R < δR ^ 3 := by
  have h2 : 0 < 2 * P.G * m / P.c ^ 2 := by positivity [P.G_pos, hm, P.c_pos]
  have hmul : (2 * P.hbar * R / (m * P.c)) * (2 * P.G * m / P.c ^ 2) < δR ^ 2 * δR :=
    mul_lt_mul' hQM hGR (le_of_lt h2) (by positivity)
  have heq : (2 * P.hbar * R / (m * P.c)) * (2 * P.G * m / P.c ^ 2) = 4 * P.lP ^ 2 * R := by
    rw [P.lP_sq]
    have hmne : m ≠ 0 := ne_of_gt hm
    have hc : P.c ≠ 0 := ne_of_gt P.c_pos
    field_simp [hmne, hc]
    ring
  have hcube : δR ^ 2 * δR = δR ^ 3 := by ring
  linarith

end MargolusLevitinAndZeno

section KugelblitzFloor

/-- Canonical minimal kugelblitz Compton-saturation floor (strictly Tier I, zero holographic
axioms): `u_self(M) = R_s(M) / ƛ_C(M) = 2 (M / m_P)²`, enforcing observer-independent horizon
floors `M ≥ m_P / √2`, `R_s ≥ √2 ℓ_P`, `A_hor ≥ 8 π ℓ_P²`, `A_hor / ℓ_P² ≥ 8 π`, and
semiclassical Bekenstein--Hawking entropy `S_BH(M) / k_B = A_hor(M) / (4 ℓ_P²) ≥ 2 π`. -/
theorem kugelblitz_compton_floor (P : PhysConsts) {M : ℝ} (hM : 0 < M) :
    P.R_s M / P.lambda_C M = 2 * (M / P.mP) ^ 2 ∧
    (1 ≤ P.R_s M / P.lambda_C M ↔ P.mP / Real.sqrt 2 ≤ M) ∧
    (P.mP / Real.sqrt 2 ≤ M →
      Real.sqrt 2 * P.lP ≤ P.R_s M ∧
      8 * Real.pi * P.lP ^ 2 ≤ 4 * Real.pi * (P.R_s M) ^ 2 ∧
      8 * Real.pi ≤ 4 * Real.pi * (P.R_s M) ^ 2 / P.lP ^ 2 ∧
      2 * Real.pi ≤ 4 * Real.pi * (P.R_s M) ^ 2 / (4 * P.lP ^ 2)) := by
  have huself : P.R_s M / P.lambda_C M = 2 * (M / P.mP) ^ 2 := by
    unfold R_s lambda_C
    rw [div_pow, P.mP_sq]
    have hG : P.G ≠ 0 := ne_of_gt P.G_pos
    have hc : P.c ≠ 0 := ne_of_gt P.c_pos
    have hbar : P.hbar ≠ 0 := ne_of_gt P.hbar_pos
    have hMne : M ≠ 0 := ne_of_gt hM
    field_simp [hG, hc, hbar, hMne]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hiff : 1 ≤ P.R_s M / P.lambda_C M ↔ P.mP / Real.sqrt 2 ≤ M := by
    rw [huself]
    have hmP2 : 0 < P.mP ^ 2 := pow_pos P.mP_pos 2
    have hmPne : P.mP ≠ 0 := ne_of_gt P.mP_pos
    constructor
    · intro hle
      rw [div_pow] at hle
      have h1 : P.mP ^ 2 ≤ 2 * M ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hmP2)
        have hcancel : 2 * (M ^ 2 / P.mP ^ 2) * P.mP ^ 2 = 2 * M ^ 2 := by
          field_simp [hmPne]
        linarith
      have hsq : (P.mP / Real.sqrt 2) ^ 2 ≤ M ^ 2 := by
        rw [div_pow, hsq2]; linarith
      nlinarith [div_pos P.mP_pos hsqrt2_pos, hM]
    · intro hle
      have hsq := pow_le_pow_left₀ (le_of_lt (div_pos P.mP_pos hsqrt2_pos)) hle 2
      rw [div_pow, hsq2] at hsq
      rw [div_pow, ← mul_div_assoc, one_le_div hmP2]
      linarith
  refine ⟨huself, hiff, ?_⟩
  intro hMmin
  have hRs_min : Real.sqrt 2 * P.lP ≤ P.R_s M := by
    have hRs_eq : P.R_s (P.mP / Real.sqrt 2) = Real.sqrt 2 * P.lP := by
      unfold R_s
      have h1 : P.G * P.mP / P.c ^ 2 = P.lP := by
        have hsq : (P.G * P.mP / P.c ^ 2) ^ 2 = P.lP ^ 2 := by
          rw [div_pow, mul_pow, P.mP_sq, P.lP_sq]
          have hG : P.G ≠ 0 := ne_of_gt P.G_pos
          have hc : P.c ≠ 0 := ne_of_gt P.c_pos
          field_simp [hG, hc]
        have hpos : 0 ≤ P.G * P.mP / P.c ^ 2 := by positivity [P.G_pos, P.mP_pos, P.c_pos]
        nlinarith [P.lP_pos]
      have hsne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt2_pos
      calc
        2 * P.G * (P.mP / Real.sqrt 2) / P.c ^ 2
            = (2 / Real.sqrt 2) * (P.G * P.mP / P.c ^ 2) := by ring
        _ = Real.sqrt 2 * P.lP := by
            rw [h1]
            have : 2 / Real.sqrt 2 = Real.sqrt 2 := by
              rw [div_eq_iff hsne]; linarith [hsq2]
            rw [this]
    have hmono : P.R_s (P.mP / Real.sqrt 2) ≤ P.R_s M := by
      unfold R_s
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMmin (by positivity [P.G_pos])) (by positivity [P.c_pos])
    linarith
  have hRs2 : 2 * P.lP ^ 2 ≤ (P.R_s M) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity [P.lP_pos]) hRs_min 2
    rw [mul_pow, hsq2] at hsq
    exact hsq
  have hA : 8 * Real.pi * P.lP ^ 2 ≤ 4 * Real.pi * (P.R_s M) ^ 2 := by
    nlinarith [Real.pi_pos, hRs2]
  have hNpix : 8 * Real.pi ≤ 4 * Real.pi * (P.R_s M) ^ 2 / P.lP ^ 2 := by
    rw [le_div_iff₀ (pow_pos P.lP_pos 2)]
    linarith
  have hSBH : 2 * Real.pi ≤ 4 * Real.pi * (P.R_s M) ^ 2 / (4 * P.lP ^ 2) := by
    rw [le_div_iff₀ (by positivity [P.lP_pos])]
    linarith
  exact ⟨hRs_min, hA, hNpix, hSBH⟩

end KugelblitzFloor

end NoNakedSingularities
