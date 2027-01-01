import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Physical Scales and Non-Collapse Preliminaries

Defines positive SI physical constants (`hbar`, `G`, `c`, `kB`, `m_e`), derived Planck scales
(`lP`, `tP`, `mP`, `EP`, `TP`, `Phi_vac`, `eta`), electron Compton wavelength `lambda_Ce`,
Schwarzschild horizon radius `R_s`, black-hole energy ceiling `E_BH`, and gravitational
compactness `u`, and proves all foundational exact identities used by Tiers I and II.
-/

namespace NoNakedSingularities

/-- Positive physical constants in SI units. -/
structure PhysConsts where
  hbar : ℝ
  G : ℝ
  c : ℝ
  kB : ℝ
  m_e : ℝ
  hbar_pos : 0 < hbar
  G_pos : 0 < G
  c_pos : 0 < c
  kB_pos : 0 < kB
  me_pos : 0 < m_e

namespace PhysConsts

variable (P : PhysConsts)

/-- Planck length `ℓ_P = √(ħ G / c³)`. -/
noncomputable def lP : ℝ := Real.sqrt (P.hbar * P.G / P.c ^ 3)

/-- Planck time `t_P = ℓ_P / c`. -/
noncomputable def tP : ℝ := P.lP / P.c

/-- Planck mass `m_P = √(ħ c / G)`. -/
noncomputable def mP : ℝ := Real.sqrt (P.hbar * P.c / P.G)

/-- Planck energy `E_P = m_P c²`. -/
noncomputable def EP : ℝ := P.mP * P.c ^ 2

/-- Planck temperature `T_P = E_P / k_B`. -/
noncomputable def TP : ℝ := P.EP / P.kB

/-- Vacuum Planck aperture `Φ_vac = ℓ_P² c`. -/
noncomputable def Phi_vac : ℝ := P.lP ^ 2 * P.c

/-- Universal holographic horizon area capacity `η = 1 / (4 ℓ_P²)`. -/
noncomputable def eta : ℝ := 1 / (4 * P.lP ^ 2)

/-- Reduced electron Compton wavelength `ƛ_{C,e} = ħ / (m_e c)`. -/
noncomputable def lambda_Ce : ℝ := P.hbar / (P.m_e * P.c)

/-- Reduced Compton wavelength of an arbitrary mass `M`. -/
noncomputable def lambda_C (M : ℝ) : ℝ := P.hbar / (M * P.c)

/-- Schwarzschild radius `R_s(M) = 2 G M / c²`. -/
noncomputable def R_s (M : ℝ) : ℝ := 2 * P.G * M / P.c ^ 2

/-- Schwarzschild black-hole energy ceiling `E_BH(R) = c⁴ R / (2 G)`. -/
noncomputable def E_BH (R : ℝ) : ℝ := P.c ^ 4 * R / (2 * P.G)

/-- Gravitational compactness load `u(E, R) = 2 G E / (c⁴ R)`. -/
noncomputable def compactness (E R : ℝ) : ℝ := 2 * P.G * E / (P.c ^ 4 * R)

lemma lP_sq : P.lP ^ 2 = P.hbar * P.G / P.c ^ 3 := by
  unfold lP
  exact Real.sq_sqrt (by positivity [P.hbar_pos, P.G_pos, P.c_pos])

lemma lP_pos : 0 < P.lP := by
  unfold lP
  exact Real.sqrt_pos.mpr (by positivity [P.hbar_pos, P.G_pos, P.c_pos])

lemma tP_pos : 0 < P.tP := by
  unfold tP
  exact div_pos P.lP_pos P.c_pos

lemma mP_sq : P.mP ^ 2 = P.hbar * P.c / P.G := by
  unfold mP
  exact Real.sq_sqrt (by positivity [P.hbar_pos, P.G_pos, P.c_pos])

lemma mP_pos : 0 < P.mP := by
  unfold mP
  exact Real.sqrt_pos.mpr (by positivity [P.hbar_pos, P.G_pos, P.c_pos])

lemma EP_pos : 0 < P.EP := mul_pos P.mP_pos (pow_pos P.c_pos 2)

lemma TP_pos : 0 < P.TP := div_pos P.EP_pos P.kB_pos

lemma Phi_vac_eq : P.Phi_vac = P.hbar * P.G / P.c ^ 2 := by
  unfold Phi_vac
  rw [P.lP_sq]
  have hc : P.c ≠ 0 := ne_of_gt P.c_pos
  field_simp [hc]

lemma Phi_vac_pos : 0 < P.Phi_vac := by
  rw [P.Phi_vac_eq]
  positivity [P.hbar_pos, P.G_pos, P.c_pos]

lemma hbar_from_Phi_vac : P.hbar = (P.c ^ 2 / P.G) * P.Phi_vac := by
  rw [P.Phi_vac_eq]
  have hG : P.G ≠ 0 := ne_of_gt P.G_pos
  have hc : P.c ≠ 0 := ne_of_gt P.c_pos
  field_simp [hG, hc]

lemma eta_pos : 0 < P.eta := by
  unfold eta
  positivity [P.lP_pos]

lemma eta_Phi_vac : P.eta = P.c / (4 * P.Phi_vac) := by
  unfold eta Phi_vac
  have hl : P.lP ≠ 0 := ne_of_gt P.lP_pos
  have hc : P.c ≠ 0 := ne_of_gt P.c_pos
  field_simp [hl, hc]

lemma lambda_Ce_pos : 0 < P.lambda_Ce := by
  unfold lambda_Ce
  positivity [P.hbar_pos, P.me_pos, P.c_pos]

lemma R_s_pos {M : ℝ} (hM : 0 < M) : 0 < P.R_s M := by
  unfold R_s
  positivity [P.G_pos, hM, P.c_pos]

lemma lambda_C_pos {M : ℝ} (hM : 0 < M) : 0 < P.lambda_C M := by
  unfold lambda_C
  positivity [P.hbar_pos, hM, P.c_pos]

lemma mP_mul_lP : P.mP * P.lP = P.hbar / P.c := by
  have hsq : (P.mP * P.lP) ^ 2 = (P.hbar / P.c) ^ 2 := by
    rw [mul_pow, P.mP_sq, P.lP_sq]
    have hG : P.G ≠ 0 := ne_of_gt P.G_pos
    have hc : P.c ≠ 0 := ne_of_gt P.c_pos
    field_simp [hG, hc]
  have h1 : 0 ≤ P.mP * P.lP := le_of_lt (mul_pos P.mP_pos P.lP_pos)
  have h2 : 0 ≤ P.hbar / P.c := le_of_lt (div_pos P.hbar_pos P.c_pos)
  nlinarith

lemma compton_planck_ratio : P.lambda_Ce / P.lP = P.mP / P.m_e := by
  unfold lambda_Ce
  have hl : P.lP ≠ 0 := ne_of_gt P.lP_pos
  have hc : P.c ≠ 0 := ne_of_gt P.c_pos
  have hme : P.m_e ≠ 0 := ne_of_gt P.me_pos
  have hml : P.mP * P.lP = P.hbar / P.c := P.mP_mul_lP
  field_simp [hl, hc, hme]
  have : P.mP * P.lP * P.c = P.hbar := by
    rw [hml]
    field_simp [hc]
  linarith

lemma E_BH_pos {R : ℝ} (hR : 0 < R) : 0 < P.E_BH R := by
  unfold E_BH
  positivity [P.c_pos, P.G_pos, hR]

lemma E_BH_in_lP (R : ℝ) : P.E_BH R = P.hbar * P.c * R / (2 * P.lP ^ 2) := by
  unfold E_BH
  rw [P.lP_sq]
  have hG : P.G ≠ 0 := ne_of_gt P.G_pos
  have hc : P.c ≠ 0 := ne_of_gt P.c_pos
  have hbar : P.hbar ≠ 0 := ne_of_gt P.hbar_pos
  field_simp [hG, hc, hbar]

/-- Exact identity `u(E, R) = R_s(E / c²) / R`. -/
lemma compactness_eq_Rs_div_R (E R : ℝ) :
    P.compactness E R = P.R_s (E / P.c ^ 2) / R := by
  unfold compactness R_s
  have hc : P.c ≠ 0 := ne_of_gt P.c_pos
  field_simp [hc]

lemma compactness_lt_one_iff {E R : ℝ} (hR : 0 < R) :
    P.compactness E R < 1 ↔ E < P.E_BH R := by
  unfold compactness E_BH
  have hG : 0 < P.G := P.G_pos
  have hc4 : 0 < P.c ^ 4 := pow_pos P.c_pos 4
  have hden1 : 0 < P.c ^ 4 * R := mul_pos hc4 hR
  have hden2 : 0 < 2 * P.G := by linarith
  rw [div_lt_one hden1, lt_div_iff₀ hden2]
  constructor <;> intro h <;> linarith

lemma ml_rate_in_Phi_vac (E R : ℝ) (hR : R ≠ 0) :
    2 * E / (Real.pi * P.hbar) =
      P.compactness E R * (P.c ^ 2 * R / (Real.pi * P.Phi_vac)) := by
  unfold compactness
  rw [P.Phi_vac_eq]
  have hG : P.G ≠ 0 := ne_of_gt P.G_pos
  have hc : P.c ≠ 0 := ne_of_gt P.c_pos
  have hbar : P.hbar ≠ 0 := ne_of_gt P.hbar_pos
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hG, hc, hbar, hpi, hR]

lemma hubble_ceiling_eq (R T : ℝ) :
    P.c ^ 2 * R * T / (Real.pi * P.Phi_vac) = R * P.c * T / (Real.pi * P.lP ^ 2) := by
  unfold Phi_vac
  have hc : P.c ≠ 0 := ne_of_gt P.c_pos
  have hl : P.lP ≠ 0 := ne_of_gt P.lP_pos
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hc, hl, hpi]

end PhysConsts
end NoNakedSingularities
