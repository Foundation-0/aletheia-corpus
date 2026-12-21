# SOP-27 Why-Peel: Tidepool v2.6b (LPI-239 / W27)

## Subject A: the W26 apparent 7.45x slowdown

1. What: W26 measured v2.6 at 3,413 sites/s vs v2.5 at 25,450 sites/s in the
   equal-time pilot. Idle re-profiling measures v2.6b_full at 22878
   sites/s vs v2.5_ref at 27570 sites/s on the frozen binary.
2. Why: the W26 pilot shared the host with a concurrent quantizing job, so its
   wall-clock slices were starved. The algorithmic overhead of v2.6 over v2.5 is
   the per-step B rebuild (refresh_ns in the profile breakdown) plus the bypass
   forward/backward terms, on the order of 15 to 20 percent, not 7.45x.
3. Why uncertain: a single host, a single seed, and short 64-step windows cannot
   exclude residual frequency or cache effects; the guard lock serializes heavy
   loaders but does not pin CPU frequency.
4. What next: hold the 220s stage3b run under the same single guard invocation
   and re-record sites/s per slice so any contention reappears in the receipt.

T1 observation: 3,413 vs 23,154+ sites/s for the same code on contended vs idle host.
T2 mechanism: host CPU contention during W26, plus a real but small v2.6 overhead
   (B rebuild each step, bypass gradient terms).
T3 alternatives ruled out: algorithmic 7.45x regression (disproved by idle
   re-profile of the same source), OBD pruning (pruned_total = 0 in every
   profile), checkpoint saves inside the timed region (saves sit outside the
   slice timer in src/v26_pilot.hpp), thread-count mismatch (all runs use 4).
T4 decision: investigate the repeated pilot slowdown; judge v2.6b on profiles and
   the matched-update ablation below.

## Subject B: matched-update causal effect of B in ker(W^T)

1. What: at exactly 400 identical updates on the identical seed and stream,
   v2.6b_full minus v2.6b_no_orth gives delta G2 mixture -0.0738 BPB,
   delta G2 deterministic -0.0967 BPB, delta G4 W4 -0.0726 BPB,
   delta R_ret 0.1298.
2. Why: the bypass adds observed-left-context features through a matrix B whose
   columns lie in the null space of the deployed readout W. The cross-entropy
   gradient can therefore use context information without moving the certified
   readout image, and the concatenated map [W B] retains a larger fraction of
   the readout gradient (Eq. 10 R_ret rises when the bypass is active).
3. Why uncertain: one seed and a 400-update horizon; the R_ret maps differ as
   deployed (80 vs 64 columns), so R_ret compares deployed-map retention, not
   an identical-map counterfactual; the full arm also draws a random C init
   that the no_orth arm does not (by design of the ablation).
4. What next: confirm the direction and magnitude at 220s/arm on multiple
   seeds before claiming a permanent BPB or retention gain.

T1 observation: matched-update deltas above, plus ||W^T B||_F below 1e-6 in both arms.
T2 mechanism: null-space context features widen the deployed readout image and
   give the optimizer extra certified-safe degrees of freedom.
T3 alternatives ruled out: update-count confound (both arms exactly 400 updates),
   data-stream confound (identical seed and stream), lr/beta confound (identical),
   host contention (not ruled out by a guard lock).
T4 decision: HOLD; the bypass effect is causal at matched updates for this
   seed and horizon, and promotion to 220s is justified only if the gates hold.
