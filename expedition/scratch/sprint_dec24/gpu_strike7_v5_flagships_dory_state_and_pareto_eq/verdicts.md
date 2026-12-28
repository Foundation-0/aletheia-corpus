**Gate 1A FAIL for 65/65.** Dory’s initial validation winner increased KL. On fresh text the expanded follow-up lowered KL from 0.08163 to 0.07806 but lost six Top-1 matches and ran at 18.939 versus 19.689 tok/s. The release-layout follow-up reached KL 0.06278 and 88.13% Top-1. At 19.500 tok/s it cleared the v4 speed floor by a narrow margin. NF4 ran at 24.883 tok/s. The matched follow-up retains the original protected weights.

**8B comparison mixed.** Nemotron v5 selected α = 0.75. KL fell to 0.03243 versus 0.04042 for v3 and 0.03846 for NF4. It matched the teacher on 926 of 1,024 first choices, one behind NF4. The native bidirectional decision task is outside this comparison.

**Gate 2 FAIL.** Dory fixed-4 matched 384/384 at 19.417 tok/s. Skip-all-p4 and p3-state-transfer both matched 170. Mlp-skip-state-keep matched 67 at 17.541 tok/s. Ring freezing alone caused 6/64 next-step flips. The short readout caused 16/64 exit flips even with repaired pass-four state. Transfer reduced next-step KL to 0.03244 from 0.10522 with frozen dynamic state.

TRACKING_VERDICT

All three matched seeds use 18,935,808 parameters, 40,960 programs, 163,840 supervised positions and a shared update. The state-tracking result applies to a local sequence model. The standard model’s PPL increased by only 0.029% to 0.054% at eight passes. Both deep arms retained perfect accuracy. A broad depth-stability advantage remains unproven.
