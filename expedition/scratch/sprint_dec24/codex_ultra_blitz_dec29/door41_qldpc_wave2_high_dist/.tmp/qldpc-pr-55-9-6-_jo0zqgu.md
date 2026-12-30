## Code submission

- Parameters: [[n, k, d]] = [[55,9,6]]
- Tracks: local-2d-bilayer / weight-6 (computed by the verifier from H and the layout)
- Distance confidence: X: upper_bound, Z: upper_bound
- Local search depth: RIS 2,000 trials per side; accelerator 2,000,000 trials per side at pair depth 8; gate stages before the RIS battery: none applies

Family tag: other (a self-declared filter, never used for ranking).

### Checklist
- [x] One JSON file under `codes/`, conforming to `schema/code.schema.json`
- [x] Distance witness(es) included for each reported side
- [x] `python verify/qldpc_verify.py [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door41_qldpc_wave2_high_dist/receipts/55-9-6/candidate/55-9-6.json` passes locally
- [x] Construction and references filled in under `provenance`
- [x] Checked against the current board by exact fingerprint and WL signature, local-Hadamard images included: no equivalent entry

### What frontier does this advance?
(Computed by `qldpc submit` against the current board; review and edit.)
- **2D-local bilayer / weight ≤ 6**: on the Pareto frontier — dominates [[60,8,6]], [[59,9,5]], [[60,9,5]], [[72,6,6]], [[102,8,6]], [[108,8,6]], [[88,6,6]], [[128,8,6]], [[62,3,5]]
- **2D-local bilayer / weight ≤ 8**: on the Pareto frontier — dominates [[60,8,6]], [[59,9,5]], [[60,9,5]], [[72,6,6]], [[102,8,6]], [[108,8,6]], [[88,6,6]], [[128,8,6]], [[84,4,6]], [[60,4,5]], [[62,3,5]], [[288,9,6]]
- **2D-local bilayer / any weight**: on the Pareto frontier — dominates [[60,8,6]], [[59,9,5]], [[60,9,5]], [[72,6,6]], [[102,8,6]], [[108,8,6]], [[88,6,6]], [[128,8,6]], [[84,4,6]], [[60,4,5]], [[62,3,5]], [[288,9,6]]
- **unrestricted / weight ≤ 6**: on the Pareto frontier — dominates [[60,8,6]], [[59,9,5]], [[60,9,5]], [[72,6,6]], [[102,8,6]], [[108,8,6]], [[88,6,6]], [[128,8,6]], [[62,3,5]]
- **unrestricted / weight ≤ 8**: on the Pareto frontier — dominates [[60,8,6]], [[59,9,5]], [[60,9,5]], [[72,6,6]], [[102,8,6]], [[108,8,6]], [[88,6,6]], [[128,8,6]], [[84,4,6]], [[60,4,5]], [[62,3,5]], [[288,9,6]]
- **unrestricted / any weight**: on the Pareto frontier — dominates [[60,8,6]], [[59,9,5]], [[60,9,5]], [[72,6,6]], [[102,8,6]], [[108,8,6]], [[88,6,6]], [[128,8,6]], [[84,4,6]], [[60,4,5]], [[62,3,5]], [[288,9,6]]
- Search depth beside dominated peers: this claim 2,000,000 samples; peers (samples survived): 102-8-6 (d=6) 20,000,000, 62-3-5 (d=5) 200,000, 59-9-5 (d=5) 1,000; 5 peer(s) record no depth and are left out.
Score kd^2/n = 5.891, max check weight 6, locality class local-2d-bilayer.

Construction: Puncture codes/56-10-6.json in order at X site 38. Keep first independent rows after each deletion. Promote the logical operators listed in the note.

Research note: `notes/55-9-6.md`

