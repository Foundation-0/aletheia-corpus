import BioThreshold.Checker
/- Written by verify_bio_threshold.py. The kernel recomputes every verdict. -/
namespace BioThreshold.Suite

/-! ### Genuine certificates -/

def master_kept : MasterCert :=
  ⟨99/100,
   100,
   4,
   1,
   11603234127322950493061602657251738618971207663892369140595737269931704475072474818719654351002695040066156910065284327471823569680179941585710535449170757427389035006098270837114978219916760849490001/75000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   true⟩
theorem master_kept_verdict : master_kept.faults = [] := by decide +kernel
theorem master_kept_claim : master_kept.Claim := master_kept.sound master_kept_verdict

def master_lost : MasterCert :=
  ⟨49/50,
   100,
   4,
   1,
   -3086561446403645986758104840084280694003657442518447153102277727522145577525245916075205795030211983235644917249151228608645606552105469603949748577553394488454181293333/19721522630525295135293214132069655741830160877725575119256973266601562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   false⟩
theorem master_lost_verdict : master_lost.faults = [] := by decide +kernel
theorem master_lost_claim : master_lost.Claim := master_lost.sound master_lost_verdict

def master_edge : MasterCert :=
  ⟨1/2,
   2,
   4,
   1,
   0,
   false⟩
theorem master_edge_verdict : master_edge.faults = [] := by decide +kernel
theorem master_edge_claim : master_edge.Claim := master_edge.sound master_edge_verdict

def length_hundredth : LengthCert :=
  ⟨99/100,
   10,
   229⟩
theorem length_hundredth_verdict : length_hundredth.faults = [] := by decide +kernel
theorem length_hundredth_claim : length_hundredth.Claim := length_hundredth.sound length_hundredth_verdict

def length_thousandth : LengthCert :=
  ⟨999/1000,
   10,
   2301⟩
theorem length_thousandth_verdict : length_thousandth.faults = [] := by decide +kernel
theorem length_thousandth_claim : length_thousandth.Claim := length_thousandth.sound length_thousandth_verdict

def length_twentieth : LengthCert :=
  ⟨19/20,
   10,
   44⟩
theorem length_twentieth_verdict : length_twentieth.faults = [] := by decide +kernel
theorem length_twentieth_claim : length_twentieth.Claim := length_twentieth.sound length_twentieth_verdict

def collapse_forty : CollapseCert :=
  ⟨40,
   19/20,
   47/50,
   10,
   1,
   [721439/1000000000000, 3140357/500000000000, 22973421/250000000000, 282159989/250000000000, 390547439/40000000000, 55778719453/1000000000000],
   104498158921003212947678500351152475269301479357067/3298534883328000000000000000000000000000000000000000,
   40000⟩
theorem collapse_forty_verdict : collapse_forty.faults = [] := by decide +kernel
theorem collapse_forty_claim : collapse_forty.Claim := collapse_forty.sound collapse_forty_verdict

def collapse_twenty : CollapseCert :=
  ⟨20,
   9/10,
   22/25,
   10,
   1,
   [62867037/1000000000000, 415762179/1000000000000, 343034661/125000000000, 1519583519/100000000000, 15291927607/250000000000, 170035010539/1000000000000],
   2157665459056928801/90000000000000000000,
   380⟩
theorem collapse_twenty_verdict : collapse_twenty.faults = [] := by decide +kernel
theorem collapse_twenty_claim : collapse_twenty.Claim := collapse_twenty.sound collapse_twenty_verdict

/-! ### Tampered certificates -/

def bad_master_fidelity : MasterCert :=
  ⟨1,
   2,
   4,
   1,
   1,
   true⟩
theorem bad_master_fidelity_verdict : bad_master_fidelity.faults = [.fidelityRange] := by decide +kernel

def bad_master_fitness : MasterCert :=
  ⟨1/2,
   2,
   4,
   -1,
   2/5,
   true⟩
theorem bad_master_fitness_verdict : bad_master_fitness.faults = [.fitnessOrder] := by decide +kernel

def bad_master_level : MasterCert :=
  ⟨99/100,
   100,
   4,
   1,
   1/2,
   true⟩
theorem bad_master_level_verdict : bad_master_level.faults = [.levelMismatch] := by decide +kernel

def bad_master_verdict : MasterCert :=
  ⟨49/50,
   100,
   4,
   1,
   -3086561446403645986758104840084280694003657442518447153102277727522145577525245916075205795030211983235644917249151228608645606552105469603949748577553394488454181293333/19721522630525295135293214132069655741830160877725575119256973266601562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   true⟩
theorem bad_master_verdict_verdict : bad_master_verdict.faults = [.verdictMismatch] := by decide +kernel

def bad_length_fidelity : LengthCert :=
  ⟨1,
   10,
   229⟩
theorem bad_length_fidelity_verdict : bad_length_fidelity.faults = [.fidelityRange, .ceilingTooLow] := by decide +kernel

def bad_length_fitness : LengthCert :=
  ⟨99/100,
   1,
   0⟩
theorem bad_length_fitness_verdict : bad_length_fitness.faults = [.fitnessOrder, .ceilingTooHigh] := by decide +kernel

def bad_length_long : LengthCert :=
  ⟨99/100,
   10,
   230⟩
theorem bad_length_long_verdict : bad_length_long.faults = [.ceilingTooHigh] := by decide +kernel

def bad_length_short : LengthCert :=
  ⟨999/1000,
   10,
   2300⟩
theorem bad_length_short_verdict : bad_length_short.faults = [.ceilingTooLow] := by decide +kernel

def bad_collapse_fidelity : CollapseCert :=
  ⟨20,
   22/25,
   22/25,
   10,
   1,
   [62867037/1000000000000, 415762179/1000000000000, 343034661/125000000000, 1519583519/100000000000, 15291927607/250000000000, 170035010539/1000000000000],
   -136043468724349462471394191/5456968210637569427490234375,
   380⟩
theorem bad_collapse_fidelity_verdict : bad_collapse_fidelity.faults = [.fidelityRange, .notAbove, .foldTooLarge] := by decide +kernel

def bad_collapse_fitness : CollapseCert :=
  ⟨20,
   9/10,
   22/25,
   10,
   0,
   [62867037/1000000000000, 415762179/1000000000000, 343034661/125000000000, 1519583519/100000000000, 15291927607/250000000000, 170035010539/1000000000000],
   12157665459056928801/100000000000000000000,
   380⟩
theorem bad_collapse_fitness_verdict : bad_collapse_fitness.faults = [.fitnessOrder, .notBeyond, .envelopeFails] := by decide +kernel

def bad_collapse_too_mild : CollapseCert :=
  ⟨20,
   9/10,
   17/19,
   10,
   1,
   [62867037/1000000000000, 415762179/1000000000000, 343034661/125000000000, 1519583519/100000000000, 15291927607/250000000000, 170035010539/1000000000000],
   2157665459056928801/90000000000000000000,
   380⟩
theorem bad_collapse_too_mild_verdict : bad_collapse_too_mild.faults = [.notBeyond, .envelopeFails] := by decide +kernel

def bad_collapse_level : CollapseCert :=
  ⟨20,
   9/10,
   22/25,
   10,
   1,
   [62867037/1000000000000, 415762179/1000000000000, 343034661/125000000000, 1519583519/100000000000, 15291927607/250000000000, 170035010539/1000000000000],
   1/40,
   380⟩
theorem bad_collapse_level_verdict : bad_collapse_level.faults = [.levelMismatch] := by decide +kernel

def bad_collapse_profile : CollapseCert :=
  ⟨20,
   9/10,
   22/25,
   10,
   1,
   [62867037/1000000000000, 415762179/1000000000000, 343034661/125000000000, 1519583519/100000000000, 15291927607/250000000000, 0],
   2157665459056928801/90000000000000000000,
   380⟩
theorem bad_collapse_profile_verdict : bad_collapse_profile.faults = [.profileNotPositive, .envelopeFails] := by decide +kernel

def bad_collapse_envelope : CollapseCert :=
  ⟨40,
   19/20,
   47/50,
   10,
   1,
   [1/2000000, 3140357/500000000000, 22973421/250000000000, 282159989/250000000000, 390547439/40000000000, 55778719453/1000000000000],
   104498158921003212947678500351152475269301479357067/3298534883328000000000000000000000000000000000000000,
   40000⟩
theorem bad_collapse_envelope_verdict : bad_collapse_envelope.faults = [.envelopeFails] := by decide +kernel

def bad_collapse_fold : CollapseCert :=
  ⟨40,
   19/20,
   47/50,
   10,
   1,
   [721439/1000000000000, 3140357/500000000000, 22973421/250000000000, 282159989/250000000000, 390547439/40000000000, 55778719453/1000000000000],
   104498158921003212947678500351152475269301479357067/3298534883328000000000000000000000000000000000000000,
   50000⟩
theorem bad_collapse_fold_verdict : bad_collapse_fold.faults = [.foldTooLarge] := by decide +kernel

end BioThreshold.Suite
