## Code submission

- Parameters: [[n, k, d]] = [[21,9,3]]
- Tracks: local-2d-single / weight-6 (computed by the verifier from H and the layout)
- Distance confidence: X: upper_bound, Z: upper_bound
- Local search depth: RIS 20,000 trials per side; accelerator 2,000,000 trials per side at pair depth 8; gate stages before the RIS battery: orbit-fold x 9
- Circuit tier: d_circ <= 3 (X 3, Z 3) at rounds 3, witness-backed, memory circuits under `circuits/21-9-3-b/`

Family tag: other (a self-declared filter, never used for ranking).

### Checklist
- [x] One JSON file under `codes/`, conforming to `schema/code.schema.json`
- [x] Distance witness(es) included for each reported side
- [x] `python verify/qldpc_verify.py codes/21-9-3-b.json` passes locally
- [x] `python verify/circuit_verify.py codes/21-9-3-b.json` passes locally
- [x] Construction and references filled in under `provenance`
- [x] Checked against the current board by exact fingerprint and WL signature, local-Hadamard images included: no equivalent entry

### What frontier does this advance?
(Computed by `qldpc submit` against the current board; review and edit.)
- **2D-local single / weight ≤ 6**: on the Pareto frontier — dominates [[25,9,3]], [[24,8,3]], [[24,8,3]], [[37,7,3]], [[21,6,2]], [[33,8,2]]
- **2D-local single / weight ≤ 8**: on the Pareto frontier — dominates [[25,9,3]], [[24,8,3]], [[24,8,3]], [[37,7,3]], [[21,6,2]], [[33,8,2]]
- **2D-local single / any weight**: on the Pareto frontier — dominates [[25,9,3]], [[24,8,3]], [[24,8,3]], [[37,7,3]], [[21,6,2]], [[34,9,2]], [[33,8,2]]
- **2D-local bilayer / weight ≤ 6**: on the Pareto frontier — dominates [[25,9,3]], [[24,8,3]], [[24,8,3]], [[24,8,3]], [[42,8,3]], [[37,7,3]], [[21,6,2]], [[33,8,2]], [[33,7,1]]
- **2D-local bilayer / weight ≤ 8**: on the Pareto frontier — dominates [[25,9,3]], [[23,8,3]], [[24,8,3]], [[24,8,3]], [[24,8,3]], [[24,8,3]], [[21,4,3]], [[42,8,3]], [[37,7,3]], [[21,6,2]], [[33,8,2]], [[33,7,1]]
- **2D-local bilayer / any weight**: on the Pareto frontier — dominates [[25,9,3]], [[23,8,3]], [[24,8,3]], [[24,8,3]], [[24,8,3]], [[24,8,3]], [[21,4,3]], [[42,8,3]], [[37,7,3]], [[21,6,2]], [[34,9,2]], [[33,8,2]], [[33,7,1]]
- **unrestricted / weight ≤ 6**: on the Pareto frontier — dominates [[25,9,3]], [[24,8,3]], [[24,8,3]], [[24,8,3]], [[42,8,3]], [[37,7,3]], [[21,6,2]], [[33,8,2]], [[33,7,1]]
- **unrestricted / weight ≤ 8**: on the Pareto frontier — dominates [[25,9,3]], [[23,8,3]], [[24,8,3]], [[24,8,3]], [[24,8,3]], [[24,8,3]], [[21,4,3]], [[42,8,3]], [[37,7,3]], [[21,6,2]], [[33,8,2]], [[33,7,1]]
- **unrestricted / any weight**: on the Pareto frontier — dominates [[25,9,3]], [[23,8,3]], [[24,8,3]], [[24,8,3]], [[24,8,3]], [[24,8,3]], [[21,4,3]], [[42,8,3]], [[37,7,3]], [[21,6,2]], [[34,9,2]], [[33,8,2]], [[33,7,1]]
- Search depth beside dominated peers: this claim 2,000,000 samples; peers (samples survived): 24-8-3-c (d=3) 1,000; 5 peer(s) record no depth and are left out.
Score kd^2/n = 3.857, max check weight 6, locality class local-2d-single.

Construction: Vertex stars of the complete graph K7 and cyclic translates of the six-edge walk 1,3,2,6,4,5,1 modulo seven.

Research note: `notes/21-9-3-b.md`

