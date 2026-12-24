# SOP-27 Why-Peel

1. What: mixture BPB difference v2.6 minus no bypass is -0.0200268389270350; throughput is 3413.333267 versus 3549.866600 sites/s.
2. Why: the arms differ in bypass activation and training trajectories. Both retain geometric updates; neither reached an OBD prune.
3. Why uncertain: equal time produced different update counts and streams; no component profiling or controlled counterfactual isolates the throughput cause.
4. What next: matched update and data ablations plus profiling before choosing a v2.6b change.

T1 observation: measured BPB and throughput differences. T2 mechanism: bypass adds an orthogonal output map; geometric gate updates the table every step. T3 alternatives: training exposure, other auxiliary computation, and host contention remain possible. T4 decision: FIX_HOTLOOP_V26B_FIRST; do not claim an exact cause or speedup before profiling. OBD cannot explain these pilot snapshots because prune count is zero. AR comparison also needs matched timing conditions.
