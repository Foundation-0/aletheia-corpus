# Evaluation plan

The primary method is soca_viterbi with the mean tail risk. For each track compare the ratio of mean positive forgetting to sequential LoRA in the direction sequential divided by primary (at least 3), paired wins on final mean loss over EWC and random orientation (at least 4/5 on A and 3/3 on B, separately), and mean last-task gain divided by sequential gain (at least 0.6 with positive denominator).

Ties lose. Report sequential and uniform loss wins separately.

Select one EWC strength per track by lowest mean final validation loss over all tasks and seeds. The candidates are 0.05, 0.5, 5 and 50 for A, and 5, 50, 500 and 5000 for B, with the multiplier of 500 in the penalty unchanged. The first minimum wins. Keep every candidate. Each has the full per-arm budget. Validation and test sequences are disjoint.

Run one secondary repair alongside the primary. Replace the mean discarded eigenvalue with the largest discarded eigenvalue in both rank costs. The mean can miss a single high variance direction. Keep the filter, optimiser, seeds and training examples fixed. Compare rank changes, positive forgetting and final mean loss with the primary. Do not substitute this result into the gates.
