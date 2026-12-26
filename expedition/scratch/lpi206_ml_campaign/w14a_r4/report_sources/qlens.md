**0–7 and 8–15 contribute overlapping gains.** Deleting 0–7 alone corrects six. Deleting 8–15 alone gives the same total as full deletion but fixes 7−2 (index 51) in place of 5−1 (41). The 5−1 margins are −0.0156 with early-only deletion, −0.1070 with 8–15 only and +0.0543 with full deletion. Keeping either early band intact while deleting the rest also misses 5−1. For 7−2, 8–15 alone yields +0.0541 and full deletion yields −0.1520. Neither late band alone changes accuracy. No individual tested band reproduces the whole winning set.

The h20 increment rises from 0.02811 to 0.06641, with a change already evident at y20. Q’s ADD h20 U also increases slightly despite worse accuracy, a counterexample to ranking causal benefit by U alone.

### Logit lens at every layer

Each cell reads native / deletion. Apply the model’s own final RMSNorm and tied head to the last-position h state of each layer, then take true minus the highest other vocabulary logit. The JSON also stores each competitor, log probability and true-minus-1 gap in `models.Q.q.lens`, indexed by layer, condition [native, deletion], then SUB panel order. The final lens scores agree with the deployed exit up to FP32 batch effects.
