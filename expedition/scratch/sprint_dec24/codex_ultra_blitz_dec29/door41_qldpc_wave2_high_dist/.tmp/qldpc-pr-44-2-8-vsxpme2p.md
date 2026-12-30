## Code submission

- Parameters: [[n, k, d]] = [[44,2,8]]
- Tracks: local-2d-single / weight-6 (computed by the verifier from H and the layout)
- Distance confidence: X: upper_bound, Z: upper_bound
- Local search depth: RIS 2,000 trials per side; accelerator 2,000,000 trials per side at pair depth 8; gate stages before the RIS battery: stabilizer-word x 2, orbit-fold x 7

Family tag: generalized-bicycle (a self-declared filter, never used for ranking).

### Checklist
- [x] One JSON file under `codes/`, conforming to `schema/code.schema.json`
- [x] Distance witness(es) included for each reported side
- [x] `python verify/qldpc_verify.py codes/44-2-8.json` passes locally
- [x] Construction and references filled in under `provenance`
- [x] Checked against the current board by exact fingerprint and WL signature, local-Hadamard images included: no equivalent entry

### What frontier does this advance?
(Computed by `qldpc submit` against the current board; review and edit.)
- **2D-local single / weight ≤ 6**: on the Pareto frontier
- **2D-local single / weight ≤ 8**: on the Pareto frontier
- **2D-local single / any weight**: on the Pareto frontier
- **2D-local bilayer / weight ≤ 6**: not on the frontier (dominated by a cell entry) — dominates [[56,2,8]]
- **2D-local bilayer / weight ≤ 8**: not on the frontier (dominated by a cell entry) — dominates [[56,2,8]]
- **2D-local bilayer / any weight**: not on the frontier (dominated by a cell entry) — dominates [[56,2,8]]
- **unrestricted / weight ≤ 6**: not on the frontier (dominated by a cell entry) — dominates [[56,2,8]]
- **unrestricted / weight ≤ 8**: not on the frontier (dominated by a cell entry) — dominates [[56,2,8]]
- **unrestricted / any weight**: not on the frontier (dominated by a cell entry) — dominates [[56,2,8]]
Score kd^2/n = 2.909, max check weight 6, locality class local-2d-single.

Construction: Generalized bicycle on the cyclic group of order 22 with shifts {0,1} and {0,4,8,15}. Keep translates 0 through 20 on each side.

Research note: `notes/44-2-8.md`

