## Code submission

- Parameters: [[n, k, d]] = [[89,18,6]]
- Tracks: local-2d-bilayer / weight-6 (computed by the verifier from H and the layout)
- Distance confidence: X: upper_bound, Z: upper_bound
- Local search depth: RIS 2,000 trials per side; accelerator 2,000,000 trials per side at pair depth 8; gate stages before the RIS battery: none applies

Family tag: other (a self-declared filter, never used for ranking).

### Checklist
- [x] One JSON file under `codes/`, conforming to `schema/code.schema.json`
- [x] Distance witness(es) included for each reported side
- [x] `python verify/qldpc_verify.py [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door41_qldpc_wave2_high_dist/receipts/89-18-6/candidate/89-18-6.json` passes locally
- [x] Construction and references filled in under `provenance`
- [x] Checked against the current board by exact fingerprint and WL signature, local-Hadamard images included: no equivalent entry

### What frontier does this advance?
(Computed by `qldpc submit` against the current board; review and edit.)
- **2D-local bilayer / weight ≤ 6**: on the Pareto frontier — dominates [[96,17,6]], [[96,16,6]], [[98,14,6]], [[112,16,6]], [[126,18,6]], [[128,16,6]], [[96,18,4]], [[102,8,6]], [[108,8,6]], [[128,8,6]], [[146,18,4]], [[328,17,5]], [[290,15,5]], [[252,13,5]], [[353,18,5]], [[277,14,5]]
- **2D-local bilayer / weight ≤ 8**: on the Pareto frontier — dominates [[89,17,6]], [[90,17,6]], [[89,16,6]], [[96,17,6]], [[96,16,6]], [[116,18,6]], [[98,14,6]], [[112,16,6]], [[126,18,6]], [[128,16,6]], [[96,18,4]], [[102,8,6]], [[108,8,6]], [[128,8,6]], [[146,18,4]], [[328,17,5]], [[290,15,5]], [[252,13,5]], [[353,18,5]], [[277,14,5]], [[288,9,6]], [[338,10,6]], [[450,12,6]]
- **2D-local bilayer / any weight**: on the Pareto frontier — dominates [[89,17,6]], [[90,17,6]], [[89,16,6]], [[96,17,6]], [[96,16,6]], [[116,18,6]], [[98,14,6]], [[112,16,6]], [[126,18,6]], [[128,16,6]], [[96,18,4]], [[102,8,6]], [[108,8,6]], [[128,8,6]], [[146,18,4]], [[328,17,5]], [[290,15,5]], [[252,13,5]], [[353,18,5]], [[277,14,5]], [[288,9,6]], [[338,10,6]], [[450,12,6]]
- **unrestricted / weight ≤ 6**: on the Pareto frontier — dominates [[96,17,6]], [[96,16,6]], [[98,14,6]], [[112,16,6]], [[126,18,6]], [[128,16,6]], [[96,18,4]], [[102,8,6]], [[108,8,6]], [[128,8,6]], [[146,18,4]], [[328,17,5]], [[290,15,5]], [[252,13,5]], [[353,18,5]], [[277,14,5]]
- **unrestricted / weight ≤ 8**: on the Pareto frontier — dominates [[89,17,6]], [[90,17,6]], [[89,16,6]], [[96,17,6]], [[96,16,6]], [[116,18,6]], [[98,14,6]], [[112,16,6]], [[126,18,6]], [[128,16,6]], [[96,18,4]], [[102,8,6]], [[108,8,6]], [[128,8,6]], [[146,18,4]], [[328,17,5]], [[290,15,5]], [[252,13,5]], [[353,18,5]], [[277,14,5]], [[288,9,6]], [[338,10,6]], [[450,12,6]]
- **unrestricted / any weight**: on the Pareto frontier — dominates [[89,17,6]], [[90,17,6]], [[89,16,6]], [[96,17,6]], [[96,16,6]], [[116,18,6]], [[98,14,6]], [[112,16,6]], [[126,18,6]], [[128,16,6]], [[96,18,4]], [[102,8,6]], [[108,8,6]], [[128,8,6]], [[146,18,4]], [[328,17,5]], [[290,15,5]], [[252,13,5]], [[353,18,5]], [[277,14,5]], [[288,9,6]], [[338,10,6]], [[450,12,6]]
- Search depth beside dominated peers: this claim 2,000,000 samples; peers (samples survived): 102-8-6 (d=6) 20,000,000, 96-17-6 (d=6) 2,000; 14 peer(s) record no depth and are left out.
Score kd^2/n = 7.281, max check weight 6, locality class local-2d-bilayer.

Construction: Puncture codes/90-20-6-b.json in order at X site 0. Keep first independent rows after each deletion. Promote the logical operators listed in the note.

Research note: `notes/89-18-6.md`

