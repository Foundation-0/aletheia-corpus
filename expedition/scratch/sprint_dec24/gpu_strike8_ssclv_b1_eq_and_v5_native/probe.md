## Native decisions

**FAIL for a joint improvement in choices and probabilities.** No numerical cutoff was specified for this probe. The comparison asks whether v5 both agrees with more teacher decisions and lowers KL against each control.

V5 matched 122 of 128 decisions. V3 and NF4 each matched 123. The teacher solved 122 pairs. V5 solved 118 against 119 for both controls. These one-question gaps do not establish a reliable difference in choice accuracy.

V5 had the lowest mean squared error, mean absolute error and KL. It also had the highest rank and linear correlations with the teacher. Its KL was 0.023902 against 0.026568 for NF4 and 0.035674 for v3.

All 34 layers used bidirectional attention. Two prompts shared their initial token. Changing the subsequent input changed the first hidden vector in every model. This check uses the actual decision template and mask. Its 128 synthetic arithmetic choices cover four rules, a narrow sample of decision tasks.
