import Ising.PaperII.Results.Definitions.FitFamilies
import Ising.PaperII.Numerics.Estimates.Heat
import Ising.PaperII.Numerics.HeatFits.Core
import Ising.PaperII.Numerics.HeatFits.Certificate01
import Ising.PaperII.Numerics.HeatFits.Certificate02
import Ising.PaperII.Numerics.HeatFits.Certificate03
import Ising.PaperII.Numerics.HeatFits.Certificate04
import Ising.PaperII.Numerics.HeatFits.Certificate05
import Ising.PaperII.Numerics.HeatFits.Certificate06
import Ising.PaperII.Numerics.HeatFits.Certificate07
import Ising.PaperII.Numerics.HeatFits.Certificate08
import Ising.PaperII.Numerics.HeatFits.Certificate09
import Ising.PaperII.Numerics.HeatFits.Certificate10
import Ising.PaperII.Numerics.HeatFits.Certificate11
import Ising.PaperII.Numerics.HeatFits.Certificate12
import Ising.PaperII.Numerics.HeatFits.Certificate13
/-!
# Paper II, appendix D.2: the specific-heat range over the family of fits (C76)

The statement is word for word the challenge theorem of `IsingGaloisPressure/Challenge.lean`.

Proof: each of the 144 fits has a certificate (files `P2CHNumRangeHeatC*`, checked by the kernel)
that, by `chRH_aux_check_sound` (`P2CHNumRangeHeatCore`), gives an exponent of the fit and places
all its exponents in a bracket: `(0.085355, 0.11753)` for every fit, `(0.085355, 0.085365)` for the
fit of the low end point and `(0.117525, 0.11753)` for that of the high end point.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries

noncomputable section

namespace IsingGalois

/-- The correction sets of `heatCorrections` as `20 δ`. -/
def chRH_aux_nss : List (List ℤ) := [[0], [0, 20], [0, 8], [0, 10], [0, 12], [0, 13], [0, 15],
  [0, 8, 20], [0, 10, 20], [0, 12, 20], [0, 13, 20], [0, 15, 20]]

/-- The 144 fits in rational form, in the order of `heatFits`. -/
def chRH_aux_keys : List chRH_aux_Key :=
  ([218094273 / 1000000000, 1090489147 / 5000000000] : List ℚ).flatMap fun vq ↦
    ([6, 8, 10] : List ℕ).flatMap fun w ↦ chRH_aux_nss.flatMap fun ns ↦
      [true, false].map fun rel ↦ ⟨vq, ns, w, rel⟩

/-- The family of fits is that of the rational keys. -/
lemma chRH_aux_heatFits_eq : heatFits = chRH_aux_keys.map chRH_aux_Key.toFit := by
  have h1 : ([0.2180942730, 0.2180978294] : List ℝ) =
      ([218094273 / 1000000000, 1090489147 / 5000000000] : List ℚ).map
        (fun q : ℚ ↦ (q : ℝ)) := by
    norm_num
  have h2 : heatCorrections = chRH_aux_nss.map (List.map fun n : ℤ ↦ (n : ℝ) / 20) := by
    norm_num [heatCorrections, chRH_aux_nss]
  rw [heatFits, h1, h2, chRH_aux_keys]
  simp only [List.flatMap_map, List.map_flatMap, List.map_map]
  rfl

/-- All the certificates, in the order of `heatFits`. -/
def chRH_aux_certs : List chRH_aux_Cert :=
  chRH_aux_certs01 ++ chRH_aux_certs02 ++ chRH_aux_certs03 ++ chRH_aux_certs04 ++
    chRH_aux_certs05 ++ chRH_aux_certs06 ++ chRH_aux_certs07 ++ chRH_aux_certs08 ++
    chRH_aux_certs09 ++ chRH_aux_certs10 ++ chRH_aux_certs11 ++ chRH_aux_certs12 ++ chRH_aux_certs13

/-- Every certificate passes the kernel check. -/
lemma chRH_aux_certs_ok : chRH_aux_certs.all chRH_aux_check = true := by
  simp only [chRH_aux_certs, List.all_append,
    chRH_aux_certs01_ok, chRH_aux_certs02_ok, chRH_aux_certs03_ok, chRH_aux_certs04_ok,
    chRH_aux_certs05_ok, chRH_aux_certs06_ok, chRH_aux_certs07_ok, chRH_aux_certs08_ok,
    chRH_aux_certs09_ok, chRH_aux_certs10_ok, chRH_aux_certs11_ok, chRH_aux_certs12_ok,
    chRH_aux_certs13_ok,
    Bool.and_self]

set_option maxRecDepth 100000 in
/-- The certificates are those of the 144 fits, in order. -/
lemma chRH_aux_certs_keys : chRH_aux_certs.map chRH_aux_Cert.key = chRH_aux_keys := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Every bracket lies in `[0.085355, 0.11753]`. -/
lemma chRH_aux_certs_bounds : chRH_aux_certs.all
    (fun c ↦ decide (85355000000 ≤ c.A) && decide (c.B ≤ 117530000000)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Some bracket ends at `0.085365` (the low end point fit). -/
lemma chRH_aux_certs_low : chRH_aux_certs.any (fun c ↦ decide (c.B = 85365000000)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Some bracket starts at `0.117525` (the high end point fit). -/
lemma chRH_aux_certs_high : chRH_aux_certs.any (fun c ↦ decide (c.A = 117525000000)) = true := by
  decide +kernel

/-- **C76 (appendix D.2, the specific-heat range `[0.08536, 0.11753]` over the family).** The
family of fits of ref. [DataSet] has 144 members (two values of `tanh K_c`, the windows of `6`, `8`
and `10` coefficients ending at `z^16`, twelve correction sets, relative and absolute residuals);
the higher value of `tanh K_c` is the D.1 estimate with `(δ, w) = (1.00, 5)` to ten digits; every
fit has an exponent (a minimiser of its profile over the scanned exponents `-0.25 ≤ α ≤ 0.42`);
and the least and the greatest exponent over the family round to `0.08536` and `0.11753`. Both
end points come from fits with absolute residuals, a variation that the paper's sentence ("varying
the corrections, the fitted interval and the critical coupling") does not list. -/
theorem specific_heat_range :
    heatFits.length = 144 ∧ RoundsTo (tanhKcEst 1.00 5) 2180978294 10 ∧
      (∀ f ∈ heatFits, ∃ α, f.IsExponent α) ∧
      RoundsTo (sInf heatExponents) 8536 5 ∧ RoundsTo (sSup heatExponents) 11753 5 := by
  have hok : ∀ c ∈ chRH_aux_certs, chRH_aux_check c = true := by
    have := chRH_aux_certs_ok
    rw [List.all_eq_true] at this
    exact this
  have hcert : ∀ f ∈ heatFits, ∃ c ∈ chRH_aux_certs, c.key.toFit = f := by
    intro f hf
    rw [chRH_aux_heatFits_eq, ← chRH_aux_certs_keys, List.map_map, List.mem_map] at hf
    exact hf
  have hfit : ∀ c ∈ chRH_aux_certs, c.key.toFit ∈ heatFits := by
    intro c hc
    rw [chRH_aux_heatFits_eq, ← chRH_aux_certs_keys, List.map_map]
    exact List.mem_map_of_mem hc
  have hbd : ∀ c ∈ chRH_aux_certs, 85355000000 ≤ c.A ∧ c.B ≤ 117530000000 := by
    have := chRH_aux_certs_bounds
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  have hin : ∀ α ∈ heatExponents, (0.085355 : ℝ) < α ∧ α < 0.11753 := by
    rintro α ⟨f, hf, hα⟩
    obtain ⟨c, hc, rfl⟩ := hcert f hf
    obtain ⟨h1, h2⟩ := (chRH_aux_check_sound c (hok c hc)).2 α hα
    obtain ⟨hA, hB⟩ := hbd c hc
    have hA' : (85355000000 : ℝ) ≤ c.A := by exact_mod_cast hA
    have hB' : (c.B : ℝ) ≤ 117530000000 := by exact_mod_cast hB
    constructor
    · have : (0.085355 : ℝ) ≤ (c.A : ℝ) / 10 ^ 12 := by
        rw [le_div_iff₀ (by norm_num)]
        linarith
      linarith
    · have : (c.B : ℝ) / 10 ^ 12 ≤ 0.11753 := by
        rw [div_le_iff₀ (by norm_num)]
        linarith
      linarith
  obtain ⟨clo, hclo, hlo⟩ : ∃ c ∈ chRH_aux_certs, c.B = 85365000000 := by
    have := chRH_aux_certs_low
    simpa only [List.any_eq_true, decide_eq_true_eq] using this
  obtain ⟨chi, hchi, hhi⟩ : ∃ c ∈ chRH_aux_certs, c.A = 117525000000 := by
    have := chRH_aux_certs_high
    simpa only [List.any_eq_true, decide_eq_true_eq] using this
  obtain ⟨αlo, ⟨-, hαlo⟩, hlo_exp⟩ := (chRH_aux_check_sound clo (hok clo hclo)).1
  obtain ⟨αhi, ⟨hαhi, -⟩, hhi_exp⟩ := (chRH_aux_check_sound chi (hok chi hchi)).1
  have hlo_mem : αlo ∈ heatExponents := ⟨_, hfit clo hclo, hlo_exp⟩
  have hhi_mem : αhi ∈ heatExponents := ⟨_, hfit chi hchi, hhi_exp⟩
  rw [hlo] at hαlo
  rw [hhi] at hαhi
  have hne : heatExponents.Nonempty := ⟨αlo, hlo_mem⟩
  have hbb : BddBelow heatExponents := ⟨0.085355, fun α hα ↦ (hin α hα).1.le⟩
  have hba : BddAbove heatExponents := ⟨0.11753, fun α hα ↦ (hin α hα).2.le⟩
  refine ⟨?_, chNH_aux_d1, fun f hf ↦ ?_, ?_, ?_⟩
  · rw [chRH_aux_heatFits_eq, List.length_map]
    rfl
  · obtain ⟨c, hc, rfl⟩ := hcert f hf
    obtain ⟨α, -, hα⟩ := (chRH_aux_check_sound c (hok c hc)).1
    exact ⟨α, hα⟩
  · refine ⟨?_, ?_⟩
    · refine le_csInf hne fun α hα ↦ ?_
      have := (hin α hα).1
      norm_num at this ⊢
      linarith
    · refine (csInf_le hbb hlo_mem).trans_lt ?_
      norm_num at hαlo ⊢
      linarith
  · refine ⟨?_, ?_⟩
    · refine le_trans ?_ (le_csSup hba hhi_mem)
      norm_num at hαhi ⊢
      linarith
    · refine (csSup_le hne fun α hα ↦ (hin α hα).2.le).trans_lt ?_
      norm_num

end IsingGalois
