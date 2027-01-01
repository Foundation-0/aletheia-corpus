import Ising.Shared.Analyticity.Polymers.ExpPolymer
import Ising.Shared.Analyticity.Polymers.ExpBound
import Ising.Shared.Analyticity.Pressure.BridgeMain

/-!
# Ott's theorem: the pressure of the Ising model on `ℤ³` is analytic below the critical coupling

Final assembly of the stages A–I (S. Ott, "Weak mixing and analyticity of the pressure in the
Ising model", CMP 2020, with weak mixing and the Martinelli–Olivieri theorem replaced by the
Ding–Song–Sun inequality and a block dynamics).

* `ottMain_Xi_ne_zero`: for admissible constants and `‖z‖ ≤ ε_z`, the polymer partition function
  of the coarse lattice does not vanish (G2 + Dobrushin's criterion `ottPolymer_Xi_ne_zero`);
* `ottMain_partitionFn_ne_zero`: hence `Z_{Λ_N}(β + z) ≠ 0` (G1);
* `ottMain_zeroFree`: for `0 < β₀ < β_c` there are `ε > 0` and `s ≥ 1` such that the
  complex-coupling partition function of every cube of side `N s` has no zero for `‖z‖ < ε`;
* `ott_analyticOnNhd_reducedPressure`: the reduced pressure is real-analytic on `(0, t_c)`
  (through `ottBridge_analyticOnNhd_reducedPressure_of_zeroFree`, stages H and I).
-/

namespace Ising3D

/-- **Zero-freeness of the polymer partition function.** For admissible constants and
`‖z‖ ≤ ε_z`, Dobrushin's criterion applies to the polymer model of G1 with the activity bound
G2 (`ρ = 2 e^{-c_L}`, at most `26` ∗-neighbours). -/
theorem ottMain_Xi_ne_zero {β : ℝ} {l S L K N M : ℕ} (hB : ottConst_blockOK β l)
    (hS : ottConst_sweepOK β l S) (hL : 3 * l + 1 ≤ L)
    (hc : Real.log 2 ≤ ottConst_c l L K)
    (hsmall : 2 * Real.exp (-ottConst_cL l L K) * 26 ^ 2 * Real.exp 27 ≤ 1 / 2)
    (hM : N ^ 3 + 3 ≤ M) {z : ℂ} (hz : ‖z‖ ≤ ottConst_epsz l L K) :
    ottPolymer_Xi ottBox_starGraph
      (ottPolymer_trunc ottBox_starGraph (ottExp_activity β l S L K N M z))
      (ottBox_coarse N) ≠ 0 := by
  have hρ0 : (0 : ℝ) ≤ 2 * Real.exp (-ottConst_cL l L K) := by positivity
  have hρ : 2 * Real.exp (-ottConst_cL l L K) * ((26 : ℕ) : ℝ) ^ 2 *
      Real.exp (((26 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
    have e : ((26 : ℕ) : ℝ) + 1 = 27 := by norm_num
    rw [e]
    exact_mod_cast hsmall
  have hcrit := ottPolymer_crit_trunc_of_small ottBox_starGraph (Λ := ottBox_coarse N)
    (Δ := 26) (by norm_num) (fun v _ ↦ ottBox_starGraph_degree_le _ v) hρ0 hρ
    (ottExp_activity β l S L K N M z)
    (fun γ hγ _ ↦ ottExp_norm_activity_le hB hS hL hc hM hz hγ)
  exact ottPolymer_Xi_ne_zero ottBox_starGraph _ one_pos hcrit subset_rfl

/-- **Zero-freeness of the partition function of a cube.** For admissible constants, `K ≥ 1` and
`‖z‖ ≤ ε_z`: `Z_{Λ_N}(β + z) ≠ 0`. -/
theorem ottMain_partitionFn_ne_zero {β : ℝ} {l S L K N M : ℕ} (hB : ottConst_blockOK β l)
    (hS : ottConst_sweepOK β l S) (hL : 3 * l + 1 ≤ L) (hK : 1 ≤ K)
    (hc : Real.log 2 ≤ ottConst_c l L K)
    (hsmall : 2 * Real.exp (-ottConst_cL l L K) * 26 ^ 2 * Real.exp 27 ≤ 1 / 2)
    (hM : N ^ 3 + 3 ≤ M) {z : ℂ} (hz : ‖z‖ ≤ ottConst_epsz l L K) :
    ottLimitPartitionFn (ottBox_region L N) (fun _ ↦ (β : ℂ) + z) 0 ≠ 0 := by
  rw [ottExp_polymer_form β hK hL N M z]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (partitionFn_pos _ _ 0).ne')
    (ottMain_Xi_ne_zero hB hS hL hc hsmall hM hz)

/-- **Zero-free disc, uniformly in the volume.** For `0 < β₀ < β_c` there are `ε > 0` and
`s ≥ 1` such that the complex-coupling partition function of every cube of side `N s`, `N ≥ 1`,
has no zero in the disc `‖z‖ < ε` around `β₀`. -/
theorem ottMain_zeroFree {β₀ : ℝ} (hβ : 0 < β₀) (hβc : β₀ < criticalCoupling) :
    ∃ (ε : ℝ) (s : ℕ), 0 < ε ∧ 1 ≤ s ∧ ∀ N : ℕ, 1 ≤ N → ∀ z : ℂ, ‖z‖ < ε →
      ottLimitPartitionFn (box ![N * s, N * s, N * s]) (fun _ ↦ (β₀ : ℂ) + z) 0 ≠ 0 := by
  obtain ⟨hL, hc, hsmall⟩ := ottConst_scaleOK_L β₀
  refine ⟨ottConst_epsz (ottConst_l β₀) (ottConst_L β₀)
      (ottConst_K (ottConst_l β₀) (ottConst_L β₀)),
    2 * ottConst_L β₀ + 1, ottConst_epsz_pos _ _ _, by omega, fun N _ z hz ↦ ?_⟩
  exact ottMain_partitionFn_ne_zero (S := ottConst_S β₀ (ottConst_l β₀)) (M := ottConst_M N)
    (ottConst_blockOK_l hβ hβc) (ottConst_sweepOK_S β₀ _) (by omega) (ottConst_K_pos _ _) hc
    hsmall le_rfl hz.le

/-- **Ott's theorem.** The reduced pressure of the nearest-neighbour Ising model on `ℤ³` at zero
field is real-analytic on `(0, t_c)`: the pressure is analytic below the critical coupling. -/
theorem ott_analyticOnNhd_reducedPressure :
    AnalyticOnNhd ℝ reducedPressure (Set.Ioo 0 criticalT) :=
  ottBridge_analyticOnNhd_reducedPressure_of_zeroFree fun _ h1 h2 ↦ ottMain_zeroFree h1 h2

end Ising3D
