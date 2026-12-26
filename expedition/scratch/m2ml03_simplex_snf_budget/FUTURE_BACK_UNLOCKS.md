# What would turn the arithmetic into a systems result?

These are proposed tests. The CPU evidence is limited to the stated generators.

1. **Measured distortion at equal storage.** Start from the desired comparison
   of held-out likelihood at the same serialised bytes. Work backwards to the
   actual packer, including metadata, scale storage, alignment and non-additive
   tile costs. Fit the per-layer curves on separate calibration data. Retain
   the additive model only if it predicts every candidate size exactly. Reject
   a quality claim if the integer plan loses to the best size-matched control
   or its paired interval includes no improvement.
2. **Service-level admission.** A latency claim needs arrival times, growth,
   release and migration events. Replay identical traces against safe prefix
   admission, maximum-count packing and an online slack policy. A single
   overflow kills the deterministic claim under the announced growth envelopes.
   Unpredictable growth requires a separately calibrated tail-risk objective.
   Measure first-token latency and rejection by prompt-length stratum before
   favouring the plan with higher occupied bytes.
3. **Which output bits are actually needed?** Extract integer maps from a
   fixed-scale path and name the exact output rows used downstream. Compare
   readout-specific widths with whole-input floors and with shuffled charges.
   Require a strict storage saving and exhaustive agreement on small tiles.
   A single alias separated by a required low bit refutes the reduced width.
4. **Forward range.** Materialise each partial sum's integer scale and interval.
   Stress all-sign extremes and carry chains. Stop at the first nonlinear shift
   or unmodelled saturation. Real rounding needs a distinct error analysis.
   An inverse congruence certificate cannot stand in for that analysis.
5. **More than one budget.** Shared links and separate prefill and decode
   pools introduce intersecting inequalities. Start with two constraints and
   brute-force the clipped cells. Preserve the per-row containment argument,
   recompute the intersection volume and reject multiplying marginal counts
   as soon as one shared decision correlates the budgets.
