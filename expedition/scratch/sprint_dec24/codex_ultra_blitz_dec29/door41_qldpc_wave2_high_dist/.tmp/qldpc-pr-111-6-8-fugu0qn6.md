## Code submission

- Parameters: [[n, k, d]] = [[111,6,8]]
- Tracks: local-2d-bilayer / weight-6 (computed by the verifier from H and the layout)
- Distance confidence: X: upper_bound, Z: upper_bound
- Local search depth: RIS 2,000 trials per side; accelerator 2,000,000 trials per side at pair depth 8; gate stages before the RIS battery: sisyphus x 985,500 steps

Family tag: other (a self-declared filter, never used for ranking).

### Checklist
- [x] One JSON file under `codes/`, conforming to `schema/code.schema.json`
- [x] Distance witness(es) included for each reported side
- [x] `python verify/qldpc_verify.py [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door41_qldpc_wave2_high_dist/receipts/111-6-8/candidate/111-6-8.json` passes locally
- [x] Construction and references filled in under `provenance`
- [x] Checked against the current board by exact fingerprint and WL signature, local-Hadamard images included: no equivalent entry

### What frontier does this advance?
(Computed by `qldpc submit` against the current board; review and edit.)
- **2D-local bilayer / weight ≤ 6**: on the Pareto frontier — dominates [[112,6,8]], [[128,6,8]], [[112,6,7]], [[151,6,8]], [[121,3,7]], [[122,3,7]]
- **2D-local bilayer / weight ≤ 8**: on the Pareto frontier — dominates [[112,6,8]], [[128,6,8]], [[112,6,7]], [[151,6,8]], [[144,4,8]], [[112,4,7]], [[121,3,7]], [[122,3,7]]
- **2D-local bilayer / any weight**: on the Pareto frontier — dominates [[112,6,8]], [[128,6,8]], [[112,6,7]], [[151,6,8]], [[144,4,8]], [[112,4,7]], [[121,3,7]], [[122,3,7]]
- **unrestricted / weight ≤ 6**: on the Pareto frontier — dominates [[112,6,8]], [[128,6,8]], [[112,6,7]], [[151,6,8]], [[121,3,7]], [[122,3,7]]
- **unrestricted / weight ≤ 8**: on the Pareto frontier — dominates [[112,6,8]], [[128,6,8]], [[112,6,7]], [[151,6,8]], [[144,4,8]], [[112,4,7]], [[121,3,7]], [[122,3,7]]
- **unrestricted / any weight**: on the Pareto frontier — dominates [[112,6,8]], [[128,6,8]], [[112,6,7]], [[151,6,8]], [[144,4,8]], [[112,4,7]], [[121,3,7]], [[122,3,7]]
- Search depth beside dominated peers: this claim 2,000,000 samples; peers (samples survived): 121-3-7 (d=7) 2,000,000, 122-3-7 (d=7) 200,000, 112-6-8 (d=8) 2,000; 3 peer(s) record no depth and are left out.
Score kd^2/n = 3.459, max check weight 5, locality class local-2d-bilayer.

Construction: Contract sites 0 and 56 of codes/112-6-8.json by a binary column operation and deletion. The note gives the precise maps on X and Z.

Research note: `notes/111-6-8.md`

