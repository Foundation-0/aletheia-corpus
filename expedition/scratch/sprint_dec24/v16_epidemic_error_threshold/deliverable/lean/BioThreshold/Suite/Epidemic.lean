import BioThreshold.Checker
/- Written by verify_bio_threshold.py. The kernel recomputes every verdict. -/
namespace BioThreshold.Suite

/-! ### Genuine certificates -/

def sis_endemic : SisCert :=
  ⟨1/2,
   1/5,
   5/2,
   3/5,
   false⟩
theorem sis_endemic_verdict : sis_endemic.faults = [] := by decide +kernel
theorem sis_endemic_claim : sis_endemic.Claim := sis_endemic.sound sis_endemic_verdict

def sis_critical : SisCert :=
  ⟨1/3,
   1/3,
   1,
   0,
   true⟩
theorem sis_critical_verdict : sis_critical.faults = [] := by decide +kernel
theorem sis_critical_claim : sis_critical.Claim := sis_critical.sound sis_critical_verdict

def sis_extinct : SisCert :=
  ⟨1/5,
   1/2,
   2/5,
   0,
   true⟩
theorem sis_extinct_verdict : sis_extinct.faults = [] := by decide +kernel
theorem sis_extinct_claim : sis_extinct.Claim := sis_extinct.sound sis_extinct_verdict

def network_critical : NetworkCert 2 :=
  ⟨#v[#v[3/20, 2/25], #v[1/10, 3/25]],
   #v[1/4, 1/5],
   #v[1, 1],
   1,
   true⟩
theorem network_critical_verdict : network_critical.faults = [] := by decide +kernel
theorem network_critical_claim : network_critical.Claim := network_critical.sound network_critical_verdict

def network_endemic : NetworkCert 3 :=
  ⟨#v[#v[1/5, 1/12, 1/8], #v[1/10, 1/6, 1/8], #v[1/10, 1/12, 1/4]],
   #v[1/5, 1/6, 1/4],
   #v[1, 1, 1],
   2,
   false⟩
theorem network_endemic_verdict : network_endemic.faults = [] := by decide +kernel
theorem network_endemic_claim : network_endemic.Claim := network_endemic.sound network_endemic_verdict

def network_extinct : NetworkCert 2 :=
  ⟨#v[#v[1/8, 1/12], #v[1/16, 1/6]],
   #v[1/4, 1/3],
   #v[1, 1],
   3/4,
   true⟩
theorem network_extinct_verdict : network_extinct.faults = [] := by decide +kernel
theorem network_extinct_claim : network_extinct.Claim := network_extinct.sound network_extinct_verdict

def sir_double : SirCert :=
  ⟨1/2,
   1/4,
   99/100,
   1/100,
   15,
   19,
   33673/200000,
   84183/500000,
   120,
   46197/250000,
   184789/1000000⟩
theorem sir_double_verdict : sir_double.faults = [] := by decide +kernel
theorem sir_double_claim : sir_double.Claim := sir_double.sound sir_double_verdict

def sir_triple : SirCert :=
  ⟨3/5,
   1/5,
   99/100,
   1/100,
   15,
   15,
   328523/1000000,
   82131/250000,
   120,
   46041/1000000,
   23021/500000⟩
theorem sir_triple_verdict : sir_triple.faults = [] := by decide +kernel
theorem sir_triple_claim : sir_triple.Claim := sir_triple.sound sir_triple_verdict

def sir_fast : SirCert :=
  ⟨4/5,
   2/5,
   49/50,
   1/50,
   15,
   10,
   36127/200000,
   45159/250000,
   80,
   34207/200000,
   42759/250000⟩
theorem sir_fast_verdict : sir_fast.faults = [] := by decide +kernel
theorem sir_fast_claim : sir_fast.Claim := sir_fast.sound sir_fast_verdict

def timing_at_peak : TimingCert :=
  ⟨4/5,
   2/5,
   49/50,
   1/50,
   1/4,
   12,
   10,
   10,
   12,
   60,
   1553/5000⟩
theorem timing_at_peak_verdict : timing_at_peak.faults = [] := by decide +kernel
theorem timing_at_peak_claim : timing_at_peak.Claim := timing_at_peak.sound timing_at_peak_verdict

def timing_before_peak : TimingCert :=
  ⟨1/2,
   1/4,
   99/100,
   1/100,
   1/4,
   12,
   19,
   18,
   23,
   90,
   3189/10000⟩
theorem timing_before_peak_verdict : timing_before_peak.faults = [] := by decide +kernel
theorem timing_before_peak_claim : timing_before_peak.Claim := timing_before_peak.sound timing_before_peak_verdict

def timing_slow : TimingCert :=
  ⟨2/5,
   1/5,
   99/100,
   1/100,
   1/4,
   12,
   23,
   23,
   29,
   120,
   801/2500⟩
theorem timing_slow_verdict : timing_slow.faults = [] := by decide +kernel
theorem timing_slow_claim : timing_slow.Claim := timing_slow.sound timing_slow_verdict

/-! ### Tampered certificates -/

def bad_sis_rate : SisCert :=
  ⟨3/2,
   1/5,
   15/2,
   13/15,
   false⟩
theorem bad_sis_rate_verdict : bad_sis_rate.faults = [.rateRange] := by decide +kernel

def bad_sis_ratio : SisCert :=
  ⟨1/2,
   1/5,
   2,
   3/5,
   false⟩
theorem bad_sis_ratio_verdict : bad_sis_ratio.faults = [.ratioMismatch] := by decide +kernel

def bad_sis_level : SisCert :=
  ⟨1/2,
   1/5,
   5/2,
   1/2,
   false⟩
theorem bad_sis_level_verdict : bad_sis_level.faults = [.levelMismatch] := by decide +kernel

def bad_sis_verdict : SisCert :=
  ⟨1/3,
   1/3,
   1,
   0,
   false⟩
theorem bad_sis_verdict_verdict : bad_sis_verdict.faults = [.verdictMismatch] := by decide +kernel

def bad_network_entry : NetworkCert 2 :=
  ⟨#v[#v[1/8, -1/12], #v[1/16, 1/6]],
   #v[1/4, 1/3],
   #v[1, 1],
   3/4,
   true⟩
theorem bad_network_entry_verdict : bad_network_entry.faults = [.entryNegative, .eigenFails] := by decide +kernel

def bad_network_rate : NetworkCert 2 :=
  ⟨#v[#v[3/20, 2/25], #v[1/10, 3/25]],
   #v[1, 1/5],
   #v[1, 1],
   1,
   true⟩
theorem bad_network_rate_verdict : bad_network_rate.faults = [.rateRange, .eigenFails] := by decide +kernel

def bad_network_self : NetworkCert 2 :=
  ⟨#v[#v[0, 1/5], #v[1/4, 0]],
   #v[1/4, 1/5],
   #v[1, 1],
   1,
   true⟩
theorem bad_network_self_verdict : bad_network_self.faults = [.selfTransmission] := by decide +kernel

def bad_network_weight : NetworkCert 2 :=
  ⟨#v[#v[3/20, 2/25], #v[1/10, 3/25]],
   #v[1/4, 1/5],
   #v[0, 0],
   1,
   true⟩
theorem bad_network_weight_verdict : bad_network_weight.faults = [.weightNotPositive] := by decide +kernel

def bad_network_number : NetworkCert 3 :=
  ⟨#v[#v[1/5, 1/12, 1/8], #v[1/10, 1/6, 1/8], #v[1/10, 1/12, 1/4]],
   #v[1/5, 1/6, 1/4],
   #v[1, 1, 1],
   3,
   false⟩
theorem bad_network_number_verdict : bad_network_number.faults = [.eigenFails] := by decide +kernel

def bad_network_verdict : NetworkCert 3 :=
  ⟨#v[#v[1/5, 1/12, 1/8], #v[1/10, 1/6, 1/8], #v[1/10, 1/12, 1/4]],
   #v[1/5, 1/6, 1/4],
   #v[1, 1, 1],
   2,
   true⟩
theorem bad_network_verdict_verdict : bad_network_verdict.faults = [.verdictMismatch] := by decide +kernel

def bad_sir_rate : SirCert :=
  ⟨1/2,
   0,
   99/100,
   1/100,
   15,
   19,
   33673/200000,
   84183/500000,
   120,
   46197/250000,
   184789/1000000⟩
theorem bad_sir_rate_verdict : bad_sir_rate.faults = [.rateRange, .crossingWrong, .peakBracket, .horizonShort, .finalBracket] := by decide +kernel

def bad_sir_state : SirCert :=
  ⟨4/5,
   2/5,
   49/50,
   3/50,
   15,
   10,
   36127/200000,
   45159/250000,
   80,
   34207/200000,
   42759/250000⟩
theorem bad_sir_state_verdict : bad_sir_state.faults = [.stateRange, .crossingWrong, .peakBracket, .finalBracket] := by decide +kernel

def bad_sir_no_outbreak : SirCert :=
  ⟨1/5,
   1/4,
   99/100,
   1/100,
   15,
   19,
   33673/200000,
   84183/500000,
   120,
   46197/250000,
   184789/1000000⟩
theorem bad_sir_no_outbreak_verdict : bad_sir_no_outbreak.faults = [.noOutbreak, .crossingWrong, .peakBracket, .finalBracket] := by decide +kernel

def bad_sir_step : SirCert :=
  ⟨1/2,
   1/4,
   99/100,
   1/100,
   15,
   18,
   33673/200000,
   84183/500000,
   120,
   46197/250000,
   184789/1000000⟩
theorem bad_sir_step_verdict : bad_sir_step.faults = [.crossingWrong, .peakBracket] := by decide +kernel

def bad_sir_peak : SirCert :=
  ⟨3/5,
   1/5,
   99/100,
   1/100,
   15,
   15,
   328523/1000000,
   3/10,
   120,
   46041/1000000,
   23021/500000⟩
theorem bad_sir_peak_verdict : bad_sir_peak.faults = [.peakBracket] := by decide +kernel

def bad_sir_horizon : SirCert :=
  ⟨3/5,
   1/5,
   99/100,
   1/100,
   15,
   15,
   328523/1000000,
   82131/250000,
   15,
   46041/1000000,
   23021/500000⟩
theorem bad_sir_horizon_verdict : bad_sir_horizon.faults = [.horizonShort, .finalBracket] := by decide +kernel

def bad_sir_final : SirCert :=
  ⟨1/2,
   1/4,
   99/100,
   1/100,
   15,
   19,
   33673/200000,
   84183/500000,
   120,
   46197/250000,
   1/2⟩
theorem bad_sir_final_verdict : bad_sir_final.faults = [.finalBracket] := by decide +kernel

def bad_timing_rate : TimingCert :=
  ⟨4/5,
   0,
   49/50,
   1/50,
   1/4,
   12,
   10,
   10,
   12,
   60,
   1553/5000⟩
theorem bad_timing_rate_verdict : bad_timing_rate.faults = [.rateRange, .crossingWrong, .bestNotProved] := by decide +kernel

def bad_timing_state : TimingCert :=
  ⟨4/5,
   2/5,
   1,
   1/50,
   1/4,
   12,
   10,
   10,
   12,
   60,
   1553/5000⟩
theorem bad_timing_state_verdict : bad_timing_state.faults = [.stateRange, .bestNotProved] := by decide +kernel

def bad_timing_keep : TimingCert :=
  ⟨4/5,
   2/5,
   49/50,
   1/50,
   0,
   12,
   10,
   10,
   12,
   60,
   1553/5000⟩
theorem bad_timing_keep_verdict : bad_timing_keep.faults = [.keepRange, .rivalTooGood] := by decide +kernel

def bad_timing_crossing : TimingCert :=
  ⟨1/2,
   1/4,
   99/100,
   1/100,
   1/4,
   12,
   18,
   18,
   23,
   90,
   3189/10000⟩
theorem bad_timing_crossing_verdict : bad_timing_crossing.faults = [.crossingWrong] := by decide +kernel

def bad_timing_level : TimingCert :=
  ⟨4/5,
   2/5,
   49/50,
   1/50,
   1/4,
   12,
   10,
   10,
   12,
   60,
   2/5⟩
theorem bad_timing_level_verdict : bad_timing_level.faults = [.bestNotProved] := by decide +kernel

def bad_timing_rival : TimingCert :=
  ⟨1/2,
   1/4,
   99/100,
   1/100,
   1/4,
   12,
   19,
   19,
   23,
   90,
   3189/10000⟩
theorem bad_timing_rival_verdict : bad_timing_rival.faults = [.bestNotProved, .rivalTooGood] := by decide +kernel

def bad_timing_too_early : TimingCert :=
  ⟨4/5,
   2/5,
   49/50,
   1/50,
   1/4,
   12,
   10,
   10,
   10,
   60,
   1553/5000⟩
theorem bad_timing_too_early_verdict : bad_timing_too_early.faults = [.lateTimings] := by decide +kernel

end BioThreshold.Suite
