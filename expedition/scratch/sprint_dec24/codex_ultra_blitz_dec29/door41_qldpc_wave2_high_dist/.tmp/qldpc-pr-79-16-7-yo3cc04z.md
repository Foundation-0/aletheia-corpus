## Code submission

- Parameters: [[n, k, d]] = [[79,16,7]]
- Tracks: local-2d-bilayer / weight-8 (computed by the verifier from H and the layout)
- Distance confidence: X: upper_bound, Z: upper_bound
- Local search depth: RIS 2,000 trials per side; accelerator 2,000,000 trials per side at pair depth 8; gate stages before the RIS battery: stabilizer-word x 47

Family tag: other (a self-declared filter, never used for ranking).

### Checklist
- [x] One JSON file under `codes/`, conforming to `schema/code.schema.json`
- [x] Distance witness(es) included for each reported side
- [x] `python verify/qldpc_verify.py [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door41_qldpc_wave2_high_dist/receipts/79-16-7/candidate/79-16-7.json` passes locally
- [x] Construction and references filled in under `provenance`
- [x] Checked against the current board by exact fingerprint and WL signature, local-Hadamard images included: no equivalent entry

### What frontier does this advance?
(Computed by `qldpc submit` against the current board; review and edit.)
- **2D-local bilayer / weight ≤ 8**: on the Pareto frontier — dominates [[90,16,7]], [[88,16,6]], [[89,16,6]], [[82,14,6]], [[83,14,6]], [[84,14,6]], [[112,4,7]], [[84,4,6]], [[288,9,6]], [[338,10,6]], [[450,12,6]]
- **2D-local bilayer / any weight**: on the Pareto frontier — dominates [[90,16,7]], [[88,16,6]], [[89,16,6]], [[82,14,6]], [[83,14,6]], [[84,14,6]], [[80,16,4]], [[112,4,7]], [[84,4,6]], [[288,9,6]], [[338,10,6]], [[450,12,6]]
- **unrestricted / weight ≤ 8**: on the Pareto frontier — dominates [[90,16,7]], [[88,16,6]], [[89,16,6]], [[82,14,6]], [[83,14,6]], [[84,14,6]], [[112,4,7]], [[84,4,6]], [[288,9,6]], [[338,10,6]], [[450,12,6]]
- **unrestricted / any weight**: on the Pareto frontier — dominates [[90,16,7]], [[88,16,6]], [[89,16,6]], [[82,14,6]], [[83,14,6]], [[84,14,6]], [[80,16,4]], [[112,4,7]], [[84,4,6]], [[288,9,6]], [[338,10,6]], [[450,12,6]]
- Search depth beside dominated peers: this claim 2,000,000 samples; peers (samples survived): 112-4-7 (d=7) 2,000,000, 84-4-6 (d=6) 2,000,000, 82-14-6 (d=6) 200,000; 4 peer(s) record no depth and are left out.
Score kd^2/n = 9.924, max check weight 7, locality class local-2d-bilayer.

Construction: Puncture codes/80-20-7.json in order at X site 0. Keep first independent rows after each deletion. Promote the logical operators listed in the note.

Research note: `notes/79-16-7.md`

