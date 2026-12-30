## Code submission

- Parameters: [[n, k, d]] = [[21,7,3]]
- Tracks: local-2d-single / weight-6 (computed by the verifier from H and the layout)
- Distance confidence: X: upper_bound, Z: upper_bound
- Local search depth: RIS 20,000 trials per side; accelerator 2,000,000 trials per side at pair depth 8; gate stages before the RIS battery: none applies
- Circuit tier: d_circ <= 3 (X 3, Z 3) at rounds 3, witness-backed, memory circuits under `circuits/21-7-3/`

Family tag: other (a self-declared filter, never used for ranking).

### Checklist
- [x] One JSON file under `codes/`, conforming to `schema/code.schema.json`
- [x] Distance witness(es) included for each reported side
- [x] `python verify/qldpc_verify.py codes/21-7-3.json` passes locally
- [x] `python verify/circuit_verify.py codes/21-7-3.json` passes locally
- [x] Construction and references filled in under `provenance`
- [x] Checked against the current board by exact fingerprint and WL signature, local-Hadamard images included: no equivalent entry

### What frontier does this advance?
(Computed by `qldpc submit` against the current board; review and edit.)
- **2D-local single / weight ≤ 6**: on the Pareto frontier — dominates [[24,6,3]], [[37,7,3]], [[21,6,2]], [[25,7,2]], [[26,7,2]], [[27,7,2]], [[33,6,2]]
- **2D-local single / weight ≤ 8**: on the Pareto frontier — dominates [[24,6,3]], [[37,7,3]], [[21,6,2]], [[25,7,2]], [[26,7,2]], [[27,7,2]], [[33,6,2]]
- **2D-local single / any weight**: on the Pareto frontier — dominates [[24,6,3]], [[37,7,3]], [[21,6,2]], [[25,7,2]], [[26,7,2]], [[27,7,2]], [[33,6,2]]
- **2D-local bilayer / weight ≤ 6**: on the Pareto frontier — dominates [[24,6,3]], [[37,7,3]], [[21,6,2]], [[25,7,2]], [[26,7,2]], [[27,7,2]], [[28,7,2]], [[28,6,2]], [[33,6,2]], [[33,7,1]]
- **2D-local bilayer / weight ≤ 8**: on the Pareto frontier — dominates [[24,6,3]], [[21,4,3]], [[37,7,3]], [[21,6,2]], [[25,7,2]], [[26,7,2]], [[27,7,2]], [[28,7,2]], [[28,6,2]], [[33,6,2]], [[33,7,1]]
- **2D-local bilayer / any weight**: on the Pareto frontier — dominates [[24,6,3]], [[21,4,3]], [[37,7,3]], [[21,6,2]], [[25,7,2]], [[26,7,2]], [[27,7,2]], [[28,7,2]], [[28,6,2]], [[33,6,2]], [[33,7,1]]
- **unrestricted / weight ≤ 6**: on the Pareto frontier — dominates [[22,6,3]], [[24,6,3]], [[37,7,3]], [[21,6,2]], [[25,7,2]], [[26,7,2]], [[27,7,2]], [[28,7,2]], [[28,6,2]], [[33,6,2]], [[33,7,1]]
- **unrestricted / weight ≤ 8**: on the Pareto frontier — dominates [[22,6,3]], [[24,6,3]], [[21,4,3]], [[37,7,3]], [[21,6,2]], [[25,7,2]], [[26,7,2]], [[27,7,2]], [[28,7,2]], [[28,6,2]], [[33,6,2]], [[33,7,1]]
- **unrestricted / any weight**: on the Pareto frontier — dominates [[22,6,3]], [[24,6,3]], [[21,4,3]], [[37,7,3]], [[21,6,2]], [[25,7,2]], [[26,7,2]], [[27,7,2]], [[28,7,2]], [[28,6,2]], [[33,6,2]], [[33,7,1]]
- Search depth beside dominated peers: this claim 2,000,000 samples; peers (samples survived): 24-6-3-b (d=3) 50,000; 6 peer(s) record no depth and are left out.
Score kd^2/n = 3.0, max check weight 5, locality class local-2d-single.

Construction: Stars of the 7 non-hub vertices in a cycle square with a hub, paired with 7 five-edge cycles.

Research note: `notes/21-7-3.md`

