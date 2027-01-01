import Ising.PaperII.MagneticField.AnalyticDomain.Limit
import Ising.PaperII.Moments.Tori.Partition
import Ising.PaperII.Moments.Tori.Pressure

/-!
# Identification of `Φ` with the physical pressure (stage ExAK, tex l.4012)

Paper: `cubic_ising_onsager.tex`, l.4012, last sentence: "For real physical parameters in this
neighborhood the normalized logarithm is the one in (field:normalization)." Here
`v = tanh K`, `q = tanh² h` with real `K`, `h` and `|tanh K| < 1/512` (then `q ∈ [0, 1)`, so
`(v, q) ∈ exAK_D`).

* `exAK_ph_logPa_ofReal`: at real points of `exAK_D` the polynomial `P_L` is positive and the
  holomorphic logarithm `exAK_logPa L` is its real logarithm;
* `exAK_physical_finite`: in finite volume, `log P_L(tanh K, tanh² h) =
  log Z_{T_L}(K, h) - N (log 2 + 3 log cosh K + log cosh h)`, by eq. `field:normalization`;
* `exAK_physical_of_torus_pressure`: if the torus pressures converge to the library pressure,
  then `Φ(tanh K, tanh² h) = ψ₃(K, h) - log 2 - 3 log cosh K - log cosh h`;
* `exAK_Phia_eq_pressure`: the same identity without hypothesis, by the torus pressure limit
  `exAH_torus_field_pressure` of stage ExAH.

Proof of the first statement: at a real point the Taylor series of `exAK_logPa L` has real
terms, so the logarithm is real, and its exponential is `P_L`.
-/

set_option autoImplicit false

namespace Ising3D

open Filter Topology

/-- The value of `P_L` at a real point, computed in `ℂ`, is the cast of the real value. -/
theorem exAK_ph_aeval_ofReal (L : ℕ) [NeZero L] (v q : ℝ) :
    MvPolynomial.aeval ![(v : ℂ), (q : ℂ)] (exAI_P L) =
      ((MvPolynomial.aeval ![v, q] (exAI_P L) : ℝ) : ℂ) := by
  have h : (![(v : ℂ), (q : ℂ)] : Fin 2 → ℂ) = fun i ↦ ((![v, q] i : ℝ) : ℂ) := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact MvPolynomial.aeval_algebraMap_apply (R := ℤ) (A := ℝ) (B := ℂ) ![v, q] (exAI_P L)

/-- A real point `(v, q)` with `|v| < 1/512`, `|q| < 2` lies in the polydisc `exAK_D`. -/
theorem exAK_ph_mem_D {v q : ℝ} (hv : |v| < 1 / 512) (hq : |q| < 2) :
    ((v : ℂ), (q : ℂ)) ∈ exAK_D := by
  refine ⟨?_, ?_⟩
  · show ‖(v : ℂ)‖ < 1 / 512
    rwa [Complex.norm_real, Real.norm_eq_abs]
  · show ‖(q : ℂ)‖ < 2
    rwa [Complex.norm_real, Real.norm_eq_abs]

/-- **Real points** (tex l.4012). For `L ≥ 2` and real `v`, `q` with `|v| < 1/512`, `|q| < 2`:
`P_L(v, q) > 0`, and the holomorphic logarithm normalised at `v = 0` is the real logarithm,
`exAK_logPa L (v, q) = log P_L(v, q)`. -/
theorem exAK_ph_logPa_ofReal {L : ℕ} [NeZero L] (hL : 2 ≤ L) {v q : ℝ} (hv : |v| < 1 / 512)
    (hq : |q| < 2) :
    0 < MvPolynomial.aeval ![v, q] (exAI_P L) ∧
      exAK_logPa L ((v : ℂ), (q : ℂ)) =
        ((Real.log (MvPolynomial.aeval ![v, q] (exAI_P L)) : ℝ) : ℂ) := by
  have hpD := exAK_ph_mem_D hv hq
  have hsum := exAK_tr_hasSum_logPa hL hpD
  set s : ℝ := ∑' e : ℕ × ℕ,
    ((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2)
      (exAI_logP L) : ℚ) : ℝ) * v ^ e.1 * q ^ e.2 with hs_def
  have hs : exAK_logPa L ((v : ℂ), (q : ℂ)) = (s : ℂ) := by
    rw [← hsum.tsum_eq, hs_def, Complex.ofReal_tsum]
    refine tsum_congr fun e ↦ ?_
    push_cast
    rfl
  have hexp : Complex.exp (exAK_logPa L ((v : ℂ), (q : ℂ))) =
      MvPolynomial.aeval ![(v : ℂ), (q : ℂ)] (exAI_P L) :=
    exAK_exp_logPa hL (hpD.1.le.trans (by norm_num)) hpD.2.le
  rw [hs, exAK_ph_aeval_ofReal, ← Complex.ofReal_exp] at hexp
  have hreal : Real.exp s = MvPolynomial.aeval ![v, q] (exAI_P L) :=
    Complex.ofReal_injective hexp
  refine ⟨hreal ▸ Real.exp_pos s, ?_⟩
  rw [hs, ← hreal, Real.log_exp]

/-- For real `K`, `h` with `|tanh K| < 1/512` the point `(tanh K, tanh² h)` lies in `exAK_D`
(`tanh² h < 1`). -/
theorem exAK_ph_abs_tanh_sq_lt (h : ℝ) : |Real.tanh h ^ 2| < 2 := by
  have h1 := Real.abs_tanh_lt_one h
  rw [abs_pow]
  nlinarith [abs_nonneg (Real.tanh h)]

/-- **The normalised logarithm in finite volume** (tex l.4012, eq. `field:normalization`). For
`L ≥ 3` and real `K`, `h` with `|tanh K| < 1/512`, the holomorphic logarithm of `P_L` at
`(tanh K, tanh² h)` is the one of eq. `field:normalization`:
`log P_L(tanh K, tanh² h) = log Z_{T_L}(K, h) - N (log 2 + 3 log cosh K + log cosh h)`,
`N = L³`. -/
theorem exAK_physical_finite {L : ℕ} [NeZero L] (hL : 3 ≤ L) (K h : ℝ)
    (hK : |Real.tanh K| < 1 / 512) :
    exAK_logPa L ((Real.tanh K : ℂ), ((Real.tanh h ^ 2 : ℝ) : ℂ)) =
      ((Real.log (quickSb_Z (Finset.univ : Finset (InfraSite L)) (infraEdges L) id
          (fun _ ↦ K) (fun _ ↦ h)) -
        (L : ℝ) ^ 3 * (Real.log 2 + 3 * Real.log (Real.cosh K) + Real.log (Real.cosh h)) :
          ℝ) : ℂ) := by
  obtain ⟨hpos, hlog⟩ := exAK_ph_logPa_ofReal (L := L) (by omega) hK
    (exAK_ph_abs_tanh_sq_lt h)
  have hc1 : 0 < Real.cosh K := Real.cosh_pos K
  have hc2 : 0 < Real.cosh h := Real.cosh_pos h
  rw [hlog, exAI_nm_partition hL K h,
    Real.log_mul (by positivity) hpos.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  congr 1
  push_cast
  ring

/-- **Identification with the physical pressure, given the torus pressure limit.** Let `K`, `h`
be real with `|tanh K| < 1/512`, and suppose that the torus pressures converge to the library
pressure, `L⁻³ log Z_{T_L}(K, h) → ψ₃(K, h)` along `L = n + 3`. Then
`Φ(tanh K, tanh² h) = ψ₃(K, h) - log 2 - 3 log cosh K - log cosh h`. -/
theorem exAK_physical_of_torus_pressure (K h : ℝ) (hK : |Real.tanh K| < 1 / 512)
    (hlim : Tendsto (fun n : ℕ ↦
      Real.log (quickSb_Z (Finset.univ : Finset (InfraSite (n + 3))) (infraEdges (n + 3)) id
        (fun _ ↦ K) (fun _ ↦ h)) / ((n + 3 : ℕ) : ℝ) ^ 3) atTop
      (𝓝 (pressure (fun _ ↦ K) h))) :
    exAK_Phia ((Real.tanh K : ℂ), ((Real.tanh h ^ 2 : ℝ) : ℂ)) =
      ((pressure (fun _ ↦ K) h - Real.log 2 - 3 * Real.log (Real.cosh K) -
        Real.log (Real.cosh h) : ℝ) : ℂ) := by
  have hpD := exAK_ph_mem_D hK (exAK_ph_abs_tanh_sq_lt h)
  have h1 := exAK_tendstoLocallyUniformlyOn.tendsto_at hpD
  have h2 : Tendsto (fun n : ℕ ↦ ((Real.log (quickSb_Z
      (Finset.univ : Finset (InfraSite (n + 3))) (infraEdges (n + 3)) id
        (fun _ ↦ K) (fun _ ↦ h)) / ((n + 3 : ℕ) : ℝ) ^ 3 -
      (Real.log 2 + 3 * Real.log (Real.cosh K) + Real.log (Real.cosh h)) : ℝ) : ℂ)) atTop
      (𝓝 ((pressure (fun _ ↦ K) h -
        (Real.log 2 + 3 * Real.log (Real.cosh K) + Real.log (Real.cosh h)) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hlim.sub_const _)
  have heq : ∀ n : ℕ, exAK_logPa (n + 3) ((Real.tanh K : ℂ), ((Real.tanh h ^ 2 : ℝ) : ℂ)) /
      ((n + 3 : ℕ) : ℂ) ^ 3 = ((Real.log (quickSb_Z
        (Finset.univ : Finset (InfraSite (n + 3))) (infraEdges (n + 3)) id
          (fun _ ↦ K) (fun _ ↦ h)) / ((n + 3 : ℕ) : ℝ) ^ 3 -
        (Real.log 2 + 3 * Real.log (Real.cosh K) + Real.log (Real.cosh h)) : ℝ) : ℂ) := by
    intro n
    rw [exAK_physical_finite (L := n + 3) (by omega) K h hK]
    have hn : (n : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : n + 3 ≠ 0)
    push_cast
    field_simp
  rw [tendsto_nhds_unique (h1.congr heq) h2]
  congr 1
  ring

/-- **Identification of `Φ` with the physical pressure** (tex l.4012). For real `K`, `h` with
`|tanh K| < 1/512`, `Φ(tanh K, tanh² h) = ψ₃(K, h) - log 2 - 3 log cosh K - log cosh h`, where
`ψ₃(K, h) = pressure (fun _ ↦ K) h` is the library pressure (the torus pressure limit is
`exAH_torus_field_pressure`). -/
theorem exAK_Phia_eq_pressure (K h : ℝ) (hK : |Real.tanh K| < 1 / 512) :
    exAK_Phia ((Real.tanh K : ℂ), ((Real.tanh h ^ 2 : ℝ) : ℂ)) =
      ((pressure (fun _ ↦ K) h - Real.log 2 - 3 * Real.log (Real.cosh K) -
        Real.log (Real.cosh h) : ℝ) : ℂ) := by
  refine exAK_physical_of_torus_pressure K h hK ?_
  have hH := (exAH_torus_field_pressure K h).comp (tendsto_add_atTop_nat 2)
  refine hH.congr fun n ↦ ?_
  show Real.log (exAH_Z (n + 3) K h) / ((n + 3 : ℕ) : ℝ) ^ 3 = _
  rw [exAH_Z_eq_quickSb (n + 3) (by omega)]

end Ising3D
