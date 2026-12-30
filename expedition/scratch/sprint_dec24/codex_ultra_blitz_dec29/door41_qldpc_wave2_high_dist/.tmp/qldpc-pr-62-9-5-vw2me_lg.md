## Code submission

- Parameters: [[n, k, d]] = [[62,9,5]]
- Tracks: local-2d-bilayer / weight-6 (computed by the verifier from H and the layout)
- Distance confidence: X: upper_bound, Z: upper_bound
- Local search depth: RIS 2,000 trials per side; accelerator 2,000,000 trials per side at pair depth 8; gate stages before the RIS battery: none applies

Family tag: other (a self-declared filter, never used for ranking).

### Checklist
- [x] One JSON file under `codes/`, conforming to `schema/code.schema.json`
- [x] Distance witness(es) included for each reported side
- [x] `python verify/qldpc_verify.py [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door41_qldpc_wave2_high_dist/receipts/62-9-5/candidate/62-9-5.json` passes locally
- [x] Construction and references filled in under `provenance`
- [x] Checked against the current board by exact fingerprint and WL signature, local-Hadamard images included: no equivalent entry

### What frontier does this advance?
(Computed by `qldpc submit` against the current board; review and edit.)
- **2D-local bilayer / weight ≤ 6**: on the Pareto frontier — dominates [[65,9,5]], [[64,9,4]], [[67,6,5]], [[68,6,5]], [[69,6,5]], [[70,6,5]], [[100,8,5]], [[62,3,5]]
- **2D-local bilayer / weight ≤ 8**: on the Pareto frontier — dominates [[65,9,5]], [[64,9,4]], [[67,6,5]], [[68,6,5]], [[69,6,5]], [[70,6,5]], [[100,8,5]], [[62,3,5]]
- **2D-local bilayer / any weight**: on the Pareto frontier — dominates [[65,9,5]], [[64,9,4]], [[67,6,5]], [[68,6,5]], [[69,6,5]], [[70,6,5]], [[100,8,5]], [[62,3,5]]
- **unrestricted / weight ≤ 6**: on the Pareto frontier — dominates [[65,9,5]], [[64,9,4]], [[67,6,5]], [[68,6,5]], [[69,6,5]], [[70,6,5]], [[100,8,5]], [[62,3,5]]
- **unrestricted / weight ≤ 8**: on the Pareto frontier — dominates [[65,9,5]], [[64,9,4]], [[67,6,5]], [[68,6,5]], [[69,6,5]], [[70,6,5]], [[100,8,5]], [[62,3,5]]
- **unrestricted / any weight**: on the Pareto frontier — dominates [[65,9,5]], [[64,9,4]], [[67,6,5]], [[68,6,5]], [[69,6,5]], [[70,6,5]], [[100,8,5]], [[62,3,5]]
- Search depth beside dominated peers: this claim 2,000,000 samples; peers (samples survived): 62-3-5 (d=5) 200,000, 64-9-4 (d=4) 200,000, 67-6-5 (d=5) 2,000; 2 peer(s) record no depth and are left out.
Score kd^2/n = 3.629, max check weight 5, locality class local-2d-bilayer.

Construction: Puncture codes/64-10-5.json in order at X site 0, then X site 0. Keep first independent rows after each deletion. Promote the logical operators listed in the note.

Research note: `notes/62-9-5.md`

