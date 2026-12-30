## Code submission

- Parameters: [[n, k, d]] = [[9,5,2]]
- Tracks: local-2d-single / weight-6 (computed by the verifier from H and the layout)
- Distance confidence: X: upper_bound, Z: upper_bound
- Local search depth: RIS 20,000 trials per side; accelerator 2,000,000 trials per side at pair depth 8; gate stages before the RIS battery: orbit-fold x 19
- Circuit tier: d_circ <= 2 (X 2, Z 2) at rounds 2, witness-backed, memory circuits under `circuits/9-5-2-b/`

Family tag: other (a self-declared filter, never used for ranking).

### Checklist
- [x] One JSON file under `codes/`, conforming to `schema/code.schema.json`
- [x] Distance witness(es) included for each reported side
- [x] `python verify/qldpc_verify.py codes/9-5-2-b.json` passes locally
- [x] `python verify/circuit_verify.py codes/9-5-2-b.json` passes locally
- [x] Construction and references filled in under `provenance`
- [x] Checked against the current board by exact fingerprint and WL signature, local-Hadamard images included: no equivalent entry

### What frontier does this advance?
(Computed by `qldpc submit` against the current board; review and edit.)
- **2D-local single / weight ≤ 6**: on the Pareto frontier — dominates [[9,5,2]], [[10,5,2]], [[11,5,2]], [[11,5,2]], [[9,4,2]], [[12,5,2]], [[12,5,2]], [[12,5,2]], [[10,4,2]], [[11,4,2]], [[9,3,2]], [[12,4,2]], [[12,4,2]]
- **2D-local single / weight ≤ 8**: on the Pareto frontier — dominates [[9,5,2]], [[10,5,2]], [[11,5,2]], [[11,5,2]], [[9,4,2]], [[12,5,2]], [[12,5,2]], [[12,5,2]], [[10,4,2]], [[11,4,2]], [[9,3,2]], [[12,4,2]], [[12,4,2]]
- **2D-local single / any weight**: on the Pareto frontier — dominates [[9,5,2]], [[10,5,2]], [[11,5,2]], [[11,5,2]], [[9,4,2]], [[12,5,2]], [[12,5,2]], [[12,5,2]], [[10,4,2]], [[11,4,2]], [[9,3,2]], [[12,4,2]], [[12,4,2]]
- **2D-local bilayer / weight ≤ 6**: on the Pareto frontier — dominates [[9,5,2]], [[10,5,2]], [[11,5,2]], [[11,5,2]], [[9,4,2]], [[12,5,2]], [[12,5,2]], [[12,5,2]], [[10,4,2]], [[11,4,2]], [[9,3,2]], [[12,4,2]], [[12,4,2]]
- **2D-local bilayer / weight ≤ 8**: on the Pareto frontier — dominates [[9,5,2]], [[10,5,2]], [[11,5,2]], [[11,5,2]], [[9,4,2]], [[12,5,2]], [[12,5,2]], [[12,5,2]], [[10,4,2]], [[11,4,2]], [[9,3,2]], [[12,4,2]], [[12,4,2]]
- **2D-local bilayer / any weight**: on the Pareto frontier — dominates [[9,5,2]], [[10,5,2]], [[11,5,2]], [[11,5,2]], [[9,4,2]], [[12,5,2]], [[12,5,2]], [[12,5,2]], [[10,4,2]], [[11,4,2]], [[9,3,2]], [[12,4,2]], [[12,4,2]]
- **unrestricted / weight ≤ 6**: on the Pareto frontier — dominates [[9,5,2]], [[10,5,2]], [[11,5,2]], [[11,5,2]], [[9,4,2]], [[12,5,2]], [[12,5,2]], [[12,5,2]], [[10,4,2]], [[11,4,2]], [[9,3,2]], [[12,4,2]], [[12,4,2]]
- **unrestricted / weight ≤ 8**: on the Pareto frontier — dominates [[9,5,2]], [[10,5,2]], [[11,5,2]], [[11,5,2]], [[9,4,2]], [[12,5,2]], [[12,5,2]], [[12,5,2]], [[10,4,2]], [[11,4,2]], [[9,3,2]], [[12,4,2]], [[12,4,2]]
- **unrestricted / any weight**: on the Pareto frontier — dominates [[9,5,2]], [[10,5,2]], [[11,5,2]], [[11,5,2]], [[9,4,2]], [[12,5,2]], [[12,5,2]], [[12,5,2]], [[10,4,2]], [[11,4,2]], [[9,3,2]], [[12,4,2]], [[12,4,2]]
- Search depth beside dominated peers: this claim 2,000,000 samples; peers (samples survived): 10-4-2 (d=2) 1,000, 11-4-2 (d=2) 1,000; 11 peer(s) record no depth and are left out.
Score kd^2/n = 2.222, max check weight 5, locality class local-2d-single.

Construction: Four checks through a common site with odd groups of peripheral qubits for every pair of opposite checks.

Research note: `notes/9-5-2-b.md`

