## Code submission

- Parameters: [[n, k, d]] = [[34,2,7]]
- Tracks: local-2d-single / weight-6 (computed by the verifier from H and the layout)
- Distance confidence: X: upper_bound, Z: upper_bound
- Local search depth: RIS 2,000 trials per side; accelerator 2,000,000 trials per side at pair depth 8; gate stages before the RIS battery: stabilizer-word x 104

Family tag: generalized-bicycle (a self-declared filter, never used for ranking).

### Checklist
- [x] One JSON file under `codes/`, conforming to `schema/code.schema.json`
- [x] Distance witness(es) included for each reported side
- [x] `python verify/qldpc_verify.py [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door41_qldpc_wave2_high_dist/receipts/34-2-7-b/candidate/34-2-7-b.json` passes locally
- [x] Construction and references filled in under `provenance`
- [x] `research/audits/permutation_audit.py` separates it from board entry 34-2-7, which shares its Weisfeiler-Leman signature: the hypergraphs of all row-space vectors of weight at most 6 are not isomorphic in any orientation (the lists are complete and span the row spaces, so no permutation exists)

### What frontier does this advance?
(Computed by `qldpc submit` against the current board; review and edit.)
- **2D-local single / weight ≤ 6**: on the Pareto frontier — dominates [[37,1,7]]
- **2D-local single / weight ≤ 8**: on the Pareto frontier — dominates [[37,1,7]]
- **2D-local single / any weight**: on the Pareto frontier — dominates [[37,1,7]]
- **2D-local bilayer / weight ≤ 6**: on the Pareto frontier — dominates [[37,1,7]]
- **2D-local bilayer / weight ≤ 8**: on the Pareto frontier — dominates [[37,1,7]]
- **2D-local bilayer / any weight**: on the Pareto frontier — dominates [[37,1,7]]
- **unrestricted / weight ≤ 6**: on the Pareto frontier — dominates [[37,1,7]]
- **unrestricted / weight ≤ 8**: on the Pareto frontier — dominates [[37,1,7]]
- **unrestricted / any weight**: on the Pareto frontier — dominates [[37,1,7]]
- Search depth beside dominated peers: this claim 2,000,000 samples; no peer records a depth (1 peer(s) left out), so nothing was compared.
Score kd^2/n = 2.882, max check weight 6, locality class local-2d-single.

Construction: Generalized bicycle on the cyclic group of order 17 with shifts {0,1} and {0,1,4,11}. Omit X translate 16 and Z translate 0.

Research note: `notes/34-2-7-b.md`

